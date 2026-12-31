#!/usr/bin/env bash
set -euo pipefail

DST="$1"
ROOT="$PWD"
PY="${PYTHON_BIN:-python3}"

"${PY}" -IB audit/guard.py kernels "${ROOT}"

rm -rf "${DST}/lean"
cp -R "${ROOT}/lean" "${DST}/lean"
chmod -R u+w "${DST}/lean"
cd "${DST}/lean"

# Pass 1: Lake strict build (-DwarningAsError=true -DautoImplicit=false from lakefile.toml)
lake --wfail build

# Pass 2: Official external kernel checker (fresh environment)
lake env leanchecker --fresh KauruData
lake env leanchecker --fresh Kauru

# Compiled-environment all-constant axiom audit across BOTH KauruData and Kauru
cat << 'LEANEOF' > AuditEnv.lean
import Kauru
import Lean

open Lean

def kindStr : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

#eval show CoreM Unit from do
  let env ← getEnv
  let privateEnv := env.setExporting false
  for modName in #[`KauruData, `Kauru] do
    let some modIdx := env.getModuleIdx? modName | throwError s!"module {modName} not found"
    let names := env.header.moduleData[modIdx]!.constNames
    for n in names do
      if let some ci := privateEnv.find? n then
        let axs ← Lean.collectAxioms n
        let axList := axs.toList.map (·.toString)
        let isPriv := isPrivateName n
        let k := kindStr ci
        let axJson := "[" ++ String.intercalate "," (axList.map (fun s => "\"" ++ s ++ "\"")) ++ "]"
        IO.println s!"\{\"module\":\"{modName}\",\"name\":\"{n}\",\"kind\":\"{k}\",\"private\":{isPriv},\"axioms\":{axJson}}"
LEANEOF

lake env lean AuditEnv.lean > env_audit.jsonl

THMS="$("${PY}" -IB "${ROOT}/audit/guard.py" list-export-roots "${ROOT}" "${DST}/lean")"
lake env leanexport Kauru -- ${THMS} > core.ndjson

"${PY}" -IB "${ROOT}/audit/guard.py" export "${ROOT}" "${DST}/lean"

# Pass 3: Independent Rust kernel (nanoda_bin)
nanoda_bin nanoda.json > nano.log
tail -n 3 nano.log

# Pass 4: Independent Rust kernel (con-ron --verified)
con-ron --verified --jobs="${LEAN_NUM_THREADS:-2}" core.ndjson
