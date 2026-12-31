import KauruData

namespace Kauru

open KauruData

theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact Nat.beq_refl a

theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

theorem bool_eq_of_beq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-! ## 1. Exact Rational Arithmetic (constructive, zero Classical.choice) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def Q.zero : Q := ⟨0, 1, by decide⟩
def Q.ofScaled9 (n : Nat) : Q := ⟨(n : Int), SCALE, by decide⟩
def Q.T_opt : Q := ⟨13980156859, 10000000, by decide⟩

def Q.le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Q.lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def Q.eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def Q.mulInt (a : Q) (k : Int) : Q := ⟨a.num * k, a.den, a.den_pos⟩

def Q.sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem Q.le_or_lt (a b : Q) : Q.le a b ∨ Q.lt b a := by
  unfold Q.le Q.lt
  by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem Q.not_le_of_lt {a b : Q} (h : Q.lt a b) : ¬ Q.le b a := by
  unfold Q.lt at h
  unfold Q.le
  omega

theorem Q.ofScaled9_T_opt_eqv : Q.eqv (Q.ofScaled9 THRESH_INT) Q.T_opt := by
  unfold Q.eqv Q.ofScaled9 Q.T_opt SCALE THRESH_INT
  decide

theorem Q.pair_row_forces_le (d : Nat) (t : Q)
    (h : Q.le (Q.sub (Q.mulInt (Q.ofScaled9 d) (1 + 1)) t) (Q.ofScaled9 d)) :
    Q.le (Q.ofScaled9 d) t := by
  unfold Q.le Q.sub Q.mulInt Q.ofScaled9 SCALE at h
  unfold Q.le Q.ofScaled9 SCALE
  dsimp at h ⊢
  have hr : (d : Int) * (1000000000 * (t.den : Int)) = ((d : Int) * (t.den : Int)) * 1000000000 := by
    rw [Int.mul_comm 1000000000 (t.den : Int), ← Int.mul_assoc]
  have h2 : (d : Int) * 2 * (t.den : Int) = (d : Int) * (t.den : Int) + (d : Int) * (t.den : Int) := by
    have : (d : Int) * 2 = (d : Int) + (d : Int) := by omega
    rw [this, Int.add_mul]
  rw [hr, h2] at h
  omega


theorem Q.pair_row_of_le_one (d : Nat) (k : Int) (t : Q)
    (hk : k ≤ 1) (ht : Q.le Q.zero t) :
    Q.le (Q.sub (Q.mulInt (Q.ofScaled9 d) k) t) (Q.ofScaled9 d) := by
  unfold Q.le Q.zero at ht
  unfold Q.le Q.sub Q.mulInt Q.ofScaled9 SCALE
  dsimp at ht ⊢
  rw [Int.zero_mul, Int.mul_one] at ht
  have h1 : (d : Int) * k ≤ (d : Int) := by
    have := Int.mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg d)
    rwa [Int.mul_one] at this
  have h2 : (d : Int) * k * (t.den : Int) ≤ (d : Int) * (t.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg t.den)
  have hdiff : (d : Int) * k * (t.den : Int) - t.num * 1000000000 ≤ (d : Int) * (t.den : Int) := by omega
  have hr : (d : Int) * (1000000000 * (t.den : Int)) = ((d : Int) * (t.den : Int)) * 1000000000 := by
    rw [Int.mul_comm 1000000000 (t.den : Int), ← Int.mul_assoc]
  rw [hr]
  omega

theorem Q.pair_row_of_two (d : Nat) (t : Q)
    (hdt : Q.le (Q.ofScaled9 d) t) :
    Q.le (Q.sub (Q.mulInt (Q.ofScaled9 d) (1 + 1)) t) (Q.ofScaled9 d) := by
  unfold Q.le Q.ofScaled9 SCALE at hdt
  unfold Q.le Q.sub Q.mulInt Q.ofScaled9 SCALE
  dsimp at hdt ⊢
  have h2 : (d : Int) * 2 * (t.den : Int) = (d : Int) * (t.den : Int) + (d : Int) * (t.den : Int) := by
    have : (d : Int) * 2 = (d : Int) + (d : Int) := by omega
    rw [this, Int.add_mul]
  rw [h2]
  have hr : (d : Int) * (1000000000 * (t.den : Int)) = ((d : Int) * (t.den : Int)) * 1000000000 := by
    rw [Int.mul_comm 1000000000 (t.den : Int), ← Int.mul_assoc]
  rw [hr]
  omega

theorem Q.lt_T_opt_implies_weight_lt (d : Nat) (t : Q)
    (hdt : Q.le (Q.ofScaled9 d) t) (ht : Q.lt t Q.T_opt) :
    d < THRESH_INT := by
  unfold Q.le Q.ofScaled9 SCALE at hdt
  unfold Q.lt Q.T_opt at ht
  unfold THRESH_INT
  dsimp at hdt ht ⊢

  have hden : (0 : Int) < (t.den : Int) := Int.natCast_pos.mpr t.den_pos
  have h1 : ((d : Int) * (t.den : Int)) * 10000000 ≤ (t.num * 1000000000) * 10000000 :=
    Int.mul_le_mul_of_nonneg_right hdt (by decide)
  have h2 : (t.num * 10000000) * 1000000000 < (13980156859 * (t.den : Int)) * 1000000000 :=
    Int.mul_lt_mul_of_pos_right ht (by decide)
  have hmid : (t.num * 1000000000) * 10000000 = (t.num * 10000000) * 1000000000 := by omega
  have h3 : ((d : Int) * (t.den : Int)) * 10000000 < (13980156859 * (t.den : Int)) * 1000000000 := by omega
  have hl : ((d : Int) * (t.den : Int)) * 10000000 = ((d : Int) * 10000000) * (t.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (t.den : Int) 10000000, ← Int.mul_assoc]
  have hr : (13980156859 * (t.den : Int)) * 1000000000 = ((1398015685900 : Int) * 10000000) * (t.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (t.den : Int) 1000000000, ← Int.mul_assoc]
    have hc : (13980156859 : Int) * 1000000000 = (1398015685900 : Int) * 10000000 := by decide
    rw [hc]
  rw [hl, hr] at h3
  have h4 : (d : Int) * 10000000 < (1398015685900 : Int) * 10000000 :=
    Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hden)
  omega

/-! ## 2. Finite Sums over `Fin n` and Logarithmic-Depth Range Checkers -/

def sumFin (n : Nat) (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    have hl : sumFin 0 (fun i => sumFin n (fun j => f i j)) = 0 := rfl
    have hr : sumFin n (fun j => sumFin 0 (fun i => f i j)) = sumFin n (fun _ => (0 : Int)) :=
      sumFin_congr (fun _ => rfl)
    rw [hl, hr, sumFin_const, Int.mul_zero]
  | succ k ih =>
    have hl : sumFin (k + 1) (fun i => sumFin n (fun j => f i j)) =
        sumFin k (fun i => sumFin n (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
        sumFin n (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) := rfl
    have hr : sumFin n (fun j => sumFin (k + 1) (fun i => f i j)) =
        sumFin n (fun j => sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) + f ⟨k, Nat.lt_succ_self k⟩ j) :=
      sumFin_congr (fun _ => rfl)
    rw [hl, hr, ih, sumFin_add]

theorem sumFin_eq_upper_imp_all_eq {n : Nat} {f : Fin n → Int} {u : Int}
    (hle : ∀ i, f i ≤ u) (heq : sumFin n f = (n : Int) * u) :
    ∀ i, f i = u := by
  induction n with
  | zero => intro i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ k ih =>
    simp only [sumFin] at heq
    have hsum_le : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ (k : Int) * u := by
      rw [← sumFin_const k u]
      exact sumFin_le_sumFin (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast_le : f ⟨k, Nat.lt_succ_self k⟩ ≤ u := hle ⟨k, Nat.lt_succ_self k⟩
    have hku : ((k + 1 : Nat) : Int) * u = (k : Int) * u + u := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    have hsum_eq : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = (k : Int) * u := by omega
    have hlast_eq : f ⟨k, Nat.lt_succ_self k⟩ = u := by omega
    intro i
    by_cases hi : i.val < k
    · exact ih (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hsum_eq ⟨i.val, hi⟩
    · have hival : i.val = k := by have := i.isLt; omega
      have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hival
      rw [hik]
      exact hlast_eq

theorem sumFin_single_eq_one {n : Nat} (j : Fin n) :
    sumFin n (fun i => if i = j then (1 : Int) else 0) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j.val j.isLt)
  | succ k ih =>
    simp only [sumFin]
    by_cases hj : j.val < k
    · have hneq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hneq, ite_false]
      have hcongr : sumFin k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j then (1 : Int) else 0) =
          sumFin k (fun i => if i = ⟨j.val, hj⟩ then (1 : Int) else 0) := by
        apply sumFin_congr
        intro i
        by_cases hij : i.val = j.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j := Fin.ext hij
          have h2 : i = ⟨j.val, hj⟩ := Fin.ext hij
          simp only [ite_true, h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := fun h => hij (congrArg Fin.val h)
          have h2 : i ≠ ⟨j.val, hj⟩ := fun h => hij (congrArg Fin.val h)
          simp only [h1, h2, ite_false]
      rw [hcongr, ih ⟨j.val, hj⟩]
      omega
    · have hjk_val : j.val = k := by have := j.isLt; omega
      have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk_val
      subst hjk
      simp only [ite_true]
      have hc : sumFin k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then (1 : Int) else 0) =
          sumFin k (fun _ => (0 : Int)) := by
        apply sumFin_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ite_false]
      rw [hc, sumFin_const, Int.mul_zero]
      omega

theorem sumFin_elem_le {n : Nat} {f : Fin n → Int} (hnn : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ sumFin n f := by
  have hge : sumFin n (fun i => if i = j then f j else 0) ≤ sumFin n f := by
    apply sumFin_le_sumFin
    intro i
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; exact Int.le_refl _
    · simp only [hij, ite_false]; exact hnn i
  have hmul : sumFin n (fun i => if i = j then f j else 0) =
      sumFin n (fun i => (if i = j then (1 : Int) else 0) * f j) := by
    apply sumFin_congr
    intro i
    by_cases hij : i = j <;> simp [hij]
  have hpull : ∀ (m : Nat) (p : Fin m → Int) (c : Int),
      sumFin m (fun i => p i * c) = sumFin m p * c := by
    intro m p c
    induction m with
    | zero => simp [sumFin]
    | succ m' ihm => simp only [sumFin]; rw [ihm, Int.add_mul]
  rw [hmul, hpull, sumFin_single_eq_one, Int.one_mul] at hge
  exact hge

theorem sumFin_binary_unique_one {n : Nat} {f : Fin n → Int}
    (hbin : ∀ i, f i = 0 ∨ f i = 1) (hsum : sumFin n f = 1)
    {a b : Fin n} (ha : f a = 1) (hb : f b = 1) : a = b := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a.val a.isLt)
  | succ k ih =>
    simp only [sumFin] at hsum
    have hnn : ∀ i : Fin k, 0 ≤ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
      intro i; cases hbin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ with
      | inl h0 => omega
      | inr h1 => omega
    have hpre_nn : 0 ≤ sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := sumFin_nonneg hnn
    by_cases hak : a.val < k
    · have ha_le := sumFin_elem_le hnn ⟨a.val, hak⟩
      have ha_eq : f ⟨a.val, Nat.lt_succ_of_lt hak⟩ = 1 := ha
      rw [ha_eq] at ha_le
      have hlast0 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        cases hbin ⟨k, Nat.lt_succ_self k⟩ with
        | inl h0 => exact h0
        | inr h1 => omega
      by_cases hbk : b.val < k
      · have hpre1 : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 1 := by omega
        have heq_sub : (⟨a.val, hak⟩ : Fin k) = ⟨b.val, hbk⟩ :=
          ih (fun i => hbin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hpre1 ha hb
        have hval : a.val = b.val := congrArg (fun z : Fin k => z.val) heq_sub
        exact Fin.ext hval
      · have hbk_val : b.val = k := by have := b.isLt; omega
        have hbk_eq : b = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hbk_val
        rw [hbk_eq] at hb
        omega
    · have hak_val : a.val = k := by have := a.isLt; omega
      have hak_eq : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hak_val
      rw [hak_eq] at ha
      by_cases hbk : b.val < k
      · have hb_le := sumFin_elem_le hnn ⟨b.val, hbk⟩
        have hb_eq : f ⟨b.val, Nat.lt_succ_of_lt hbk⟩ = 1 := hb
        rw [hb_eq] at hb_le
        omega
      · have hbk_val : b.val = k := by have := b.isLt; omega
        exact Fin.ext (by omega)

theorem sumFin_mod7_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i % 7 = 0) :
    sumFin n f % 7 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_mod7_single_except {n : Nat} {f : Fin n → Int} (j : Fin n)
    (h : ∀ i, i ≠ j → f i % 7 = 0) :
    sumFin n f % 7 = f j % 7 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j.val j.isLt)
  | succ k ih =>
    simp only [sumFin]
    by_cases hj : j.val < k
    · have hneq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hlast := h ⟨k, Nat.lt_succ_self k⟩ hneq
      have hpre := ih ⟨j.val, hj⟩ (fun i hi =>
        h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => by
          have hv : i.val = j.val := congrArg Fin.val heq
          exact hi (Fin.ext hv)))
      have hj_eq : (⟨(⟨j.val, hj⟩ : Fin k).val, Nat.lt_succ_of_lt hj⟩ : Fin (k + 1)) = j := Fin.ext rfl
      rw [hj_eq] at hpre
      omega
    · have hjk_val : j.val = k := by have := j.isLt; omega
      have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk_val
      subst hjk
      have hpre : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) % 7 = 0 := by
        apply sumFin_mod7_zero
        intro i
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      omega

theorem sumFin_exists_pos_of_pos {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i, 0 ≤ f i) (hpos : 0 < sumFin n f) : ∃ i, 0 < f i := by
  induction n with
  | zero =>
    simp only [sumFin] at hpos
    omega
  | succ k ih =>
    simp only [sumFin] at hpos
    by_cases hlast : 0 < f ⟨k, Nat.lt_succ_self k⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    · have hlk := hnn ⟨k, Nat.lt_succ_self k⟩
      have hpre_pos : 0 < sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by omega
      have ⟨i, hi⟩ := ih (fun j => hnn ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hpre_pos
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

/-! ### Logarithmic-depth range checkers and summers (avoid deep recursion in kernel `decide`) -/

def checkInterval : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, hi, p => match Nat.blt lo hi with | true => p lo | false => true
  | d + 1, lo, hi, p =>
    match Nat.ble hi lo with
    | true => true
    | false =>
      let mid := (lo + hi) / 2
      checkInterval d lo mid p && checkInterval d mid hi p

theorem checkInterval_sound (d : Nat) :
    ∀ (lo hi : Nat) (p : Nat → Bool),
    hi - lo ≤ 2 ^ d →
    checkInterval d lo hi p = true →
    ∀ k, lo ≤ k → k < hi → p k = true := by
  induction d with
  | zero =>
    intro lo hi p hlen hchk k hlo hhi
    simp only [checkInterval] at hchk
    have hlt : Nat.blt lo hi = true := Nat.blt_eq.mpr (by omega)
    simp only [hlt] at hchk
    have hk : k = lo := by omega
    rw [hk]
    exact hchk
  | succ d' ih =>
    intro lo hi p hlen hchk k hlo hhi
    simp only [checkInterval] at hchk
    have hnotle : Nat.ble hi lo = false := by
      cases h : Nat.ble hi lo
      · rfl
      · have := Nat.ble_eq.mp h; omega
    simp only [hnotle] at hchk
    have hboth := Bool.and_eq_true_iff.mp hchk
    have hpow : 2 ^ (d' + 1) = 2 ^ d' * 2 := Nat.pow_succ 2 d'
    by_cases hk : k < (lo + hi) / 2
    · exact ih lo ((lo + hi) / 2) p (by omega) hboth.1 k hlo hk
    · exact ih ((lo + hi) / 2) hi p (by omega) hboth.2 k (by omega) hhi

def sumInterval : Nat → Nat → Nat → (Nat → Int) → Int
  | 0, lo, hi, f => match Nat.blt lo hi with | true => f lo | false => 0
  | d + 1, lo, hi, f =>
    match Nat.ble hi lo with
    | true => 0
    | false =>
      let mid := (lo + hi) / 2
      sumInterval d lo mid f + sumInterval d mid hi f

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumFin_eq_sumRange (n : Nat) (f : Fin n → Int) (g : Nat → Int)
    (hfg : ∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g k) :
    sumFin n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, sumRange]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun j hj => hfg j (Nat.lt_succ_of_lt hj))]
    rw [hfg k (Nat.lt_succ_self k)]

theorem sumInterval_eq_sumRange_sub (d : Nat) :
    ∀ (lo hi : Nat) (f : Nat → Int),
    lo ≤ hi →
    hi - lo ≤ 2 ^ d →
    sumInterval d lo hi f + sumRange lo f = sumRange hi f := by
  induction d with
  | zero =>
    intro lo hi f hle hlen
    simp only [sumInterval]
    by_cases hlt : lo < hi
    · have hb : Nat.blt lo hi = true := Nat.blt_eq.mpr hlt
      simp only [hb]
      have hhi : hi = lo + 1 := by omega
      subst hhi
      simp only [sumRange]
      omega
    · have hb : Nat.blt lo hi = false := by
        cases h : Nat.blt lo hi
        · rfl
        · exact False.elim (hlt (Nat.blt_eq.mp h))
      simp only [hb]
      have heq : hi = lo := by omega
      subst heq
      omega
  | succ d' ih =>
    intro lo hi f hle hlen
    simp only [sumInterval]
    by_cases hge : hi ≤ lo
    · have hb : Nat.ble hi lo = true := Nat.ble_eq.mpr hge
      simp only [hb]
      have heq : hi = lo := by omega
      subst heq
      omega
    · have hb : Nat.ble hi lo = false := by
        cases h : Nat.ble hi lo
        · rfl
        · exact False.elim (hge (Nat.ble_eq.mp h))
      simp only [hb]
      have hpow : 2 ^ (d' + 1) = 2 ^ d' * 2 := Nat.pow_succ 2 d'
      have hleft := ih lo ((lo + hi) / 2) f (by omega) (by omega)
      have hright := ih ((lo + hi) / 2) hi f (by omega) (by omega)
      omega

theorem sumFin_eq_sumInterval8 (n : Nat) (hn : n ≤ 256) (f : Fin n → Int) (g : Nat → Int)
    (hfg : ∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g k) :
    sumFin n f = sumInterval 8 0 n g := by
  rw [sumFin_eq_sumRange n f g hfg]
  have h := sumInterval_eq_sumRange_sub 8 0 n g (Nat.zero_le n) (by change n - 0 ≤ 256; omega)
  simp only [sumRange] at h
  omega

/-! ## 3. Full 175-Vertex, 25-Cluster MILP Model of `neos-3634244-kauru` -/

def weightQ (u v : Fin 175) : Q := Q.ofScaled9 (weightInt u v)

structure ValidFeasible (x : Fin 175 → Fin 25 → Int) (t : Q) : Prop where
  t_nonneg : Q.le Q.zero t
  binary : ∀ (v : Fin 175) (c : Fin 25), x v c = 0 ∨ x v c = 1
  assign : ∀ (v : Fin 175), sumFin 25 (fun c => x v c) = 1
  cap : ∀ (c : Fin 25), sumFin 175 (fun v => x v c) ≤ 7
  pair_bound : ∀ (u v : Fin 175) (c : Fin 25), u.val < v.val →
    Q.le (Q.sub (Q.mulInt (weightQ u v) (x u c + x v c)) t) (weightQ u v)

theorem weightInt_symm (u v : Fin 175) : weightInt u v = weightInt v u := by
  unfold weightInt weightIntNat
  by_cases h1 : u.val < v.val
  · have h2 : ¬ v.val < u.val := by omega
    have b1 : Nat.blt u.val v.val = true := Nat.blt_eq.mpr h1
    have b2 : Nat.blt v.val u.val = false := by
      cases h : Nat.blt v.val u.val
      · rfl
      · exact False.elim (h2 (Nat.blt_eq.mp h))
    simp only [b1, b2]
  · by_cases h2 : v.val < u.val
    · have b1 : Nat.blt u.val v.val = false := by
        cases h : Nat.blt u.val v.val
        · rfl
        · exact False.elim (h1 (Nat.blt_eq.mp h))
      have b2 : Nat.blt v.val u.val = true := Nat.blt_eq.mpr h2
      simp only [b1, b2]
    · have b1 : Nat.blt u.val v.val = false := by
        cases h : Nat.blt u.val v.val
        · rfl
        · exact False.elim (h1 (Nat.blt_eq.mp h))
      have b2 : Nat.blt v.val u.val = false := by
        cases h : Nat.blt v.val u.val
        · rfl
        · exact False.elim (h2 (Nat.blt_eq.mp h))
      simp only [b1, b2]

theorem cluster_size_eq_7 {x : Fin 175 → Fin 25 → Int} {t : Q}
    (h : ValidFeasible x t) : ∀ c : Fin 25, sumFin 175 (fun v => x v c) = 7 := by
  have htot : sumFin 25 (fun c => sumFin 175 (fun v => x v c)) = (25 : Int) * 7 := by
    rw [sumFin_swap 25 175 (fun c v => x v c)]
    have hc : sumFin 175 (fun v => sumFin 25 (fun c => x v c)) = sumFin 175 (fun _ => (1 : Int)) :=
      sumFin_congr h.assign
    rw [hc, sumFin_const]
    decide
  exact sumFin_eq_upper_imp_all_eq h.cap htot

theorem co_clustered_weight_le {x : Fin 175 → Fin 25 → Int} {t : Q}
    (h : ValidFeasible x t) {u v : Fin 175} {c : Fin 25}
    (hne : u ≠ v) (hu : x u c = 1) (hv : x v c = 1) :
    Q.le (weightQ u v) t := by
  have hval_ne : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
  by_cases hlt : u.val < v.val
  · have hp := h.pair_bound u v c hlt
    rw [hu, hv] at hp
    exact Q.pair_row_forces_le (weightInt u v) t hp
  · have hgt : v.val < u.val := by omega
    have hp := h.pair_bound v u c hgt
    rw [hv, hu] at hp
    have hle := Q.pair_row_forces_le (weightInt v u) t hp
    unfold weightQ at hle ⊢
    rw [weightInt_symm u v]
    exact hle

theorem co_clustered_weightInt_lt {x : Fin 175 → Fin 25 → Int} {t : Q}
    (h : ValidFeasible x t) (ht : Q.lt t Q.T_opt) {u v : Fin 175} {c : Fin 25}
    (hne : u ≠ v) (hu : x u c = 1) (hv : x v c = 1) :
    weightInt u v < THRESH_INT :=
  Q.lt_T_opt_implies_weight_lt (weightInt u v) t (co_clustered_weight_le h hne hu hv) ht

/-! ## 4. Kernel-Verified 48/127 Component Split (6,096 A-B Pairs) & Active Subgraph -/

def activeVert : Fin 14 → Fin 175
  | ⟨0, _⟩ => ⟨11, by decide⟩
  | ⟨1, _⟩ => ⟨16, by decide⟩
  | ⟨2, _⟩ => ⟨18, by decide⟩
  | ⟨3, _⟩ => ⟨20, by decide⟩
  | ⟨4, _⟩ => ⟨24, by decide⟩
  | ⟨5, _⟩ => ⟨36, by decide⟩
  | ⟨6, _⟩ => ⟨37, by decide⟩
  | ⟨7, _⟩ => ⟨40, by decide⟩
  | ⟨8, _⟩ => ⟨42, by decide⟩
  | ⟨9, _⟩ => ⟨56, by decide⟩
  | ⟨10, _⟩ => ⟨60, by decide⟩
  | ⟨11, _⟩ => ⟨61, by decide⟩
  | ⟨12, _⟩ => ⟨62, by decide⟩
  | ⟨13, _⟩ => ⟨63, by decide⟩

def activeVertNat (i : Fin 14) : Nat := (activeVert i).val

def isActiveNat (v : Nat) : Bool :=
  v == 11 || v == 16 || v == 18 || v == 20 || v == 24 || v == 36 || v == 37 ||
  v == 40 || v == 42 || v == 56 || v == 60 || v == 61 || v == 62 || v == 63

def isActive (v : Fin 175) : Bool := isActiveNat v.val

def activeIdx (v : Fin 175) : Fin 14 :=
  if v.val == 11 then ⟨0, by decide⟩
  else if v.val == 16 then ⟨1, by decide⟩
  else if v.val == 18 then ⟨2, by decide⟩
  else if v.val == 20 then ⟨3, by decide⟩
  else if v.val == 24 then ⟨4, by decide⟩
  else if v.val == 36 then ⟨5, by decide⟩
  else if v.val == 37 then ⟨6, by decide⟩
  else if v.val == 40 then ⟨7, by decide⟩
  else if v.val == 42 then ⟨8, by decide⟩
  else if v.val == 56 then ⟨9, by decide⟩
  else if v.val == 60 then ⟨10, by decide⟩
  else if v.val == 61 then ⟨11, by decide⟩
  else if v.val == 62 then ⟨12, by decide⟩
  else ⟨13, by decide⟩

def activeInA (i : Fin 14) : Bool :=
  i.val == 0 || i.val == 9 || i.val == 10 || i.val == 11 || i.val == 12 || i.val == 13

def actAdjMask : Nat → Nat
  | 0 => 16368
  | 1 => 9724
  | 2 => 16378
  | 3 => 16374
  | 4 => 495
  | 5 => 11743
  | 6 => 11711
  | 7 => 383
  | 8 => 2303
  | 9 => 15373
  | 10 => 14959
  | 11 => 14189
  | 12 => 11789
  | 13 => 7791
  | _ => 0

def pow2Nat : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | _ => 1

def actAdjBool (i j : Nat) : Bool :=
  (actAdjMask i / pow2Nat j) % 2 == 1


theorem compA_size_eq_48 : sumFin 175 (fun v => if inA v = true then (1 : Int) else 0) = 48 := by
  rw [sumFin_eq_sumInterval8 175 (by decide) _ (fun k => if inANat k = true then 1 else 0) (fun _ _ => rfl)]
  decide

theorem compB_size_eq_127 : sumFin 175 (fun v => if inA v = true then (0 : Int) else 1) = 127 := by
  rw [sumFin_eq_sumInterval8 175 (by decide) _ (fun k => if inANat k = true then 0 else 1) (fun _ _ => rfl)]
  decide

def checkCrossPairAB (a b : Nat) : Bool :=
  if !inANat b then
    if Nat.blt (weightIntNat a b) THRESH_INT then isActiveNat a && isActiveNat b else true
  else true

def checkAllCrossPairs : Bool :=
  checkInterval 8 0 175 (fun a =>
    if inANat a then checkInterval 8 0 175 (fun b => checkCrossPairAB a b) else true)

theorem all_cross_pairs_checked : checkAllCrossPairs = true := by
  decide

def sumNatInterval : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, lo, hi, f => match Nat.blt lo hi with | true => f lo | false => 0
  | d + 1, lo, hi, f =>
    match Nat.ble hi lo with
    | true => 0
    | false =>
      let mid := (lo + hi) / 2
      sumNatInterval d lo mid f + sumNatInterval d mid hi f

def countCrossEdgesBelowT : Nat :=
  sumNatInterval 8 0 175 (fun a =>
    if inANat a then
      sumNatInterval 8 0 175 (fun b =>
        if !inANat b && Nat.blt (weightIntNat a b) THRESH_INT then 1 else 0)
    else 0)

theorem cross_edge_count_eq_24 : countCrossEdgesBelowT = 24 := by
  decide

theorem cross_lt_forces_active (u v : Fin 175)
    (hdiff : inA u ≠ inA v) (hlt : weightInt u v < THRESH_INT) :
    isActive u = true ∧ isActive v = true := by
  cases huA : inA u
  · have hvA : inA v = true := by cases h1 : inA v <;> simp_all
    have hv := checkInterval_sound 8 0 175 _ (by decide) all_cross_pairs_checked v.val (Nat.zero_le _) v.isLt
    have hvA' : inANat v.val = true := hvA
    simp only [hvA', ite_true] at hv
    have hchk := checkInterval_sound 8 0 175 _ (by decide) hv u.val (Nat.zero_le _) u.isLt
    unfold checkCrossPairAB at hchk
    have huA' : inANat u.val = false := huA
    have hlt' : Nat.blt (weightIntNat v.val u.val) THRESH_INT = true := by
      apply Nat.blt_eq.mpr
      change weightInt v u < THRESH_INT
      rw [weightInt_symm v u]; exact hlt
    simp only [huA', Bool.not_false, hlt', ite_true] at hchk
    have hp := Bool.and_eq_true_iff.mp hchk
    exact ⟨hp.2, hp.1⟩
  · have hvB : inA v = false := by cases h1 : inA v <;> simp_all
    have hu := checkInterval_sound 8 0 175 _ (by decide) all_cross_pairs_checked u.val (Nat.zero_le _) u.isLt
    have huA' : inANat u.val = true := huA
    simp only [huA', ite_true] at hu
    have hchk := checkInterval_sound 8 0 175 _ (by decide) hu v.val (Nat.zero_le _) v.isLt
    unfold checkCrossPairAB at hchk
    have hvB' : inANat v.val = false := hvB
    have hlt' : Nat.blt (weightIntNat u.val v.val) THRESH_INT = true :=
      Nat.blt_eq.mpr hlt
    simp only [hvB', Bool.not_false, hlt', ite_true] at hchk
    exact Bool.and_eq_true_iff.mp hchk

theorem activeVert_activeIdx_eq :
    checkInterval 8 0 175 (fun k =>
      if hk : k < 175 then
        !isActive ⟨k, hk⟩ || ((activeVert (activeIdx ⟨k, hk⟩)).val == k)
      else true) = true := by
  decide

theorem activeVert_activeIdx {v : Fin 175} (ha : isActive v = true) :
    activeVert (activeIdx v) = v := by
  have h := checkInterval_sound 8 0 175 _ (by decide) activeVert_activeIdx_eq v.val (Nat.zero_le _) v.isLt
  simp only [v.isLt, dite_true, ha, Bool.not_true, Bool.false_or] at h
  exact Fin.ext (nat_eq_of_beq h)

theorem activeInA_eq_inA :
    checkInterval 4 0 14 (fun k =>
      if hk : k < 14 then activeInA ⟨k, hk⟩ == inA (activeVert ⟨k, hk⟩) else true) = true := by
  decide

theorem activeInA_spec (i : Fin 14) : activeInA i = inA (activeVert i) := by
  have h := checkInterval_sound 4 0 14 _ (by decide) activeInA_eq_inA i.val (Nat.zero_le _) i.isLt
  simp only [i.isLt, dite_true] at h
  exact bool_eq_of_beq h

theorem activeVert_inj {i j : Fin 14} (h : activeVert i = activeVert j) : i = j := by
  have hchk : checkInterval 4 0 14 (fun a =>
      checkInterval 4 0 14 (fun b =>
        if ha : a < 14 then if hb : b < 14 then
          if activeVertNat ⟨a, ha⟩ == activeVertNat ⟨b, hb⟩ then a == b else true
        else true else true)) = true := by decide
  have h1 := checkInterval_sound 4 0 14 _ (by decide) hchk i.val (Nat.zero_le _) i.isLt
  have h2 := checkInterval_sound 4 0 14 _ (by decide) h1 j.val (Nat.zero_le _) j.isLt
  simp only [i.isLt, j.isLt, dite_true] at h2
  have heq : (activeVertNat i == activeVertNat j) = true :=
    nat_beq_true (congrArg Fin.val h)
  simp only [heq, ite_true] at h2
  exact Fin.ext (nat_eq_of_beq h2)

theorem activeVert_isActive (i : Fin 14) : isActive (activeVert i) = true := by
  have hchk : checkInterval 4 0 14 (fun a =>
      if ha : a < 14 then isActive (activeVert ⟨a, ha⟩) else true) = true := by decide
  have h1 := checkInterval_sound 4 0 14 _ (by decide) hchk i.val (Nat.zero_le _) i.isLt
  simp only [i.isLt, dite_true] at h1
  exact h1

theorem active_adj_matches_weight :
    checkInterval 4 0 14 (fun a =>
      checkInterval 4 0 14 (fun b =>
        if ha : a < 14 then if hb : b < 14 then
          if a == b then true
          else (actAdjBool a b == decide (weightInt (activeVert ⟨a, ha⟩) (activeVert ⟨b, hb⟩) < THRESH_INT))
        else true else true)) = true := by
  decide

theorem active_adj_spec {i j : Fin 14} (hne : i ≠ j)
    (hlt : weightInt (activeVert i) (activeVert j) < THRESH_INT) :
    actAdjBool i.val j.val = true := by
  have h1 := checkInterval_sound 4 0 14 _ (by decide) active_adj_matches_weight i.val (Nat.zero_le _) i.isLt
  have h2 := checkInterval_sound 4 0 14 _ (by decide) h1 j.val (Nat.zero_le _) j.isLt
  simp only [i.isLt, j.isLt, dite_true] at h2
  have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  have hbeq : (i.val == j.val) = false := nat_beq_false hne_val
  simp only [hbeq, Bool.false_eq_true, ite_false] at h2
  rw [bool_eq_of_beq h2]
  exact decide_eq_true hlt

/-! ## 5. Exhaustive 7-Clique Enumeration Over `Fin 14` (All 3,432 7-Subsets) -/

def isCliqueWith (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => actAdjBool x y && isCliqueWith x ys

def isCliqueList : List Nat → Bool
  | [] => true
  | x :: xs => isCliqueWith x xs && isCliqueList xs

def countAList : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == 0 || x == 9 || x == 10 || x == 11 || x == 12 || x == 13 then 1 else 0) + countAList xs

def contains10 : List Nat → Bool
  | [] => false
  | x :: xs => (x == 10) || contains10 xs

def checkCrossing7Subset (chosen : List Nat) : Bool :=
  let ca := countAList chosen
  if ca == 0 || ca == 7 then true
  else if !isCliqueList chosen then true
  else contains10 chosen && (ca == 2 || ca == 3 || ca == 5)

def checkAll7Subsets : Nat → Nat → Nat → List Nat → Bool
  | _, _, 0, chosen => checkCrossing7Subset chosen
  | _, 0, _ + 1, _ => true
  | idx, slots + 1, rem + 1, chosen =>
    if slots + 1 < rem + 1 then true
    else
      checkAll7Subsets (idx + 1) slots rem (idx :: chosen) &&
      checkAll7Subsets (idx + 1) slots (rem + 1) chosen

theorem all_3432_7subsets_checked : checkAll7Subsets 0 14 7 [] = true := by
  decide

def countCrossing7Cliques : Nat → Nat → Nat → List Nat → Nat
  | _, _, 0, chosen =>
    let ca := countAList chosen
    if ca != 0 && ca != 7 && isCliqueList chosen then 1 else 0
  | _, 0, _ + 1, _ => 0
  | idx, slots + 1, rem + 1, chosen =>
    if slots + 1 < rem + 1 then 0
    else
      countCrossing7Cliques (idx + 1) slots rem (idx :: chosen) +
      countCrossing7Cliques (idx + 1) slots (rem + 1) chosen

theorem crossing_7clique_count_eq_3 : countCrossing7Cliques 0 14 7 [] = 3 := by
  decide

def prefixList (f : Fin 14 → Bool) : (k : Nat) → k ≤ 14 → List Nat
  | 0, _ => []
  | k + 1, hk =>
    let rest := prefixList f k (Nat.le_of_succ_le hk)
    if f ⟨k, hk⟩ then k :: rest else rest

def suffixCount (f : Fin 14 → Bool) : (idx slots : Nat) → idx + slots = 14 → Nat
  | _, 0, _ => 0
  | idx, slots + 1, h =>
    (if f ⟨idx, by omega⟩ then 1 else 0) + suffixCount f (idx + 1) slots (by omega)

theorem suffixCount_le_slots (f : Fin 14 → Bool) (idx slots : Nat) (h : idx + slots = 14) :
    suffixCount f idx slots h ≤ slots := by
  induction slots generalizing idx with
  | zero => simp [suffixCount]
  | succ s ih =>
    simp only [suffixCount]
    have h1 := ih (idx + 1) (by omega)
    cases f ⟨idx, by omega⟩ <;> simp <;> omega

theorem prefixList_const_of_suffixCount_zero (f : Fin 14 → Bool) (idx slots : Nat)
    (h : idx + slots = 14) (hz : suffixCount f idx slots h = 0) :
    prefixList f 14 (Nat.le_refl 14) = prefixList f idx (by omega) := by
  induction slots generalizing idx with
  | zero =>
    have h14 : idx = 14 := by omega
    subst h14
    rfl
  | succ s ih =>
    simp only [suffixCount] at hz
    have hfi : f ⟨idx, by omega⟩ = false := by
      cases hf : f ⟨idx, by omega⟩
      · rfl
      · rw [hf] at hz; simp at hz
    have hz' : suffixCount f (idx + 1) s (by omega) = 0 := by
      rw [hfi] at hz; simp at hz; exact hz
    have hnext := ih (idx + 1) (by omega) hz'
    rw [hnext]
    simp only [prefixList, hfi, Bool.false_eq_true, ite_false]

theorem checkAll7Subsets_sound (f : Fin 14 → Bool) (idx slots : Nat) (h : idx + slots = 14)
    (hchk : checkAll7Subsets idx slots (suffixCount f idx slots h) (prefixList f idx (by omega)) = true) :
    checkCrossing7Subset (prefixList f 14 (Nat.le_refl 14)) = true := by
  induction slots generalizing idx with
  | zero =>
    have h14 : idx = 14 := by omega
    subst h14
    simp only [suffixCount, checkAll7Subsets] at hchk
    exact hchk
  | succ s ih =>
    have hle := suffixCount_le_slots f idx (s + 1) h
    cases hrem : suffixCount f idx (s + 1) h with
    | zero =>
      have hp := prefixList_const_of_suffixCount_zero f idx (s + 1) h hrem
      rw [hrem] at hchk
      simp only [checkAll7Subsets] at hchk
      rw [hp]
      exact hchk
    | succ rem' =>
      rw [hrem] at hchk
      simp only [checkAll7Subsets] at hchk
      have hnotlt : ¬ (s + 1 < rem' + 1) := by omega
      simp only [hnotlt, ite_false] at hchk
      have hboth := Bool.and_eq_true_iff.mp hchk
      simp only [suffixCount] at hrem
      cases hfi : f ⟨idx, by omega⟩
      · rw [hfi] at hrem
        simp at hrem
        have hright := hboth.2
        have hpref : prefixList f (idx + 1) (by omega) = prefixList f idx (by omega) := by
          simp only [prefixList, hfi, Bool.false_eq_true, ite_false]
        rw [← hrem, ← hpref] at hright
        exact ih (idx + 1) (by omega) hright
      · rw [hfi] at hrem
        simp at hrem
        have hsc : suffixCount f (idx + 1) s (by omega) = rem' := by omega
        have hleft := hboth.1
        have hpref : prefixList f (idx + 1) (by omega) = idx :: prefixList f idx (by omega) := by
          simp only [prefixList, hfi, ite_true]
        rw [← hsc, ← hpref] at hleft
        exact ih (idx + 1) (by omega) hleft

theorem mem_prefixList_iff (f : Fin 14 → Bool) (k : Nat) (hk : k ≤ 14) (i : Nat) :
    i ∈ prefixList f k hk ↔ ∃ (hi : i < k), f ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = true := by
  induction k with
  | zero => simp [prefixList]
  | succ k' ih =>
    simp only [prefixList]
    cases hfk : f ⟨k', hk⟩
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro hm
        have ⟨hi, hfi⟩ := (ih (Nat.le_of_succ_le hk)).mp hm
        exact ⟨Nat.lt_succ_of_lt hi, hfi⟩
      · intro ⟨hi, hfi⟩
        by_cases hik : i = k'
        · subst hik; rw [hfk] at hfi; cases hfi
        · exact (ih (Nat.le_of_succ_le hk)).mpr ⟨by omega, hfi⟩
    · simp only [ite_true]
      constructor
      · intro hm
        cases hm with
        | head => exact ⟨Nat.lt_succ_self i, hfk⟩
        | tail _ hm' =>
          have ⟨hi, hfi⟩ := (ih (Nat.le_of_succ_le hk)).mp hm'
          exact ⟨Nat.lt_succ_of_lt hi, hfi⟩
      · intro ⟨hi, hfi⟩
        by_cases hik : i = k'
        · subst hik; exact List.Mem.head _
        · exact List.Mem.tail _ ((ih (Nat.le_of_succ_le hk)).mpr ⟨by omega, hfi⟩)

theorem isCliqueList_prefixList (f : Fin 14 → Bool) (k : Nat) (hk : k ≤ 14)
    (hcl : ∀ (i j : Fin 14), i ≠ j → f i = true → f j = true → actAdjBool i.val j.val = true) :
    isCliqueList (prefixList f k hk) = true := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [prefixList]
    cases hfk : f ⟨k', hk⟩
    · simp only [Bool.false_eq_true, ite_false]
      exact ih (Nat.le_of_succ_le hk)
    · simp only [ite_true, isCliqueList]
      have htail := ih (Nat.le_of_succ_le hk)
      have hwith : ∀ (L : List Nat),
          (∀ y, y ∈ L → ∃ hy : y < k', f ⟨y, Nat.lt_of_lt_of_le hy (Nat.le_of_succ_le hk)⟩ = true) →
          isCliqueWith k' L = true := by
        intro L hL
        induction L with
        | nil => rfl
        | cons y ys ihl =>
          simp only [isCliqueWith]
          have ⟨hy, hfy⟩ := hL y (List.Mem.head _)
          have hne : (⟨k', hk⟩ : Fin 14) ≠ ⟨y, Nat.lt_of_lt_of_le hy (Nat.le_of_succ_le hk)⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hadj := hcl ⟨k', hk⟩ ⟨y, Nat.lt_of_lt_of_le hy (Nat.le_of_succ_le hk)⟩ hne hfk hfy
          have hys := ihl (fun z hz => hL z (List.Mem.tail _ hz))
          exact Bool.and_eq_true_iff.mpr ⟨hadj, hys⟩
      exact Bool.and_eq_true_iff.mpr ⟨hwith _ (fun y hy => (mem_prefixList_iff f k' (Nat.le_of_succ_le hk) y).mp hy), htail⟩

theorem contains10_implies_f10 (f : Fin 14 → Bool)
    (h : contains10 (prefixList f 14 (Nat.le_refl 14)) = true) :
    f ⟨10, by decide⟩ = true := by
  have hmem : ∀ (L : List Nat), contains10 L = true → 10 ∈ L := by
    intro L hL
    induction L with
    | nil => cases hL
    | cons x xs ih =>
      simp only [contains10] at hL
      cases Bool.or_eq_true_iff.mp hL with
      | inl hx =>
        have : x = 10 := nat_eq_of_beq hx
        subst this
        exact List.Mem.head _
      | inr hxs => exact List.Mem.tail _ (ih hxs)
  have ⟨_, h10⟩ := (mem_prefixList_iff f 14 (Nat.le_refl 14) 10).mp (hmem _ h)
  exact h10

theorem countAList_eq_sumFin (f : Fin 14 → Bool) (k : Nat) (hk : k ≤ 14) :
    (countAList (prefixList f k hk) : Int) =
    sumFin k (fun i => if (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && activeInA ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = true then 1 else 0) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [prefixList, sumFin]
    have ih' := ih (Nat.le_of_succ_le hk)
    cases hfk : f ⟨k', hk⟩
    · simp only [Bool.false_eq_true, Bool.false_and, ite_false]
      omega
    · simp only [ite_true, Bool.true_and, countAList]
      rw [Int.natCast_add, ih']
      change ((if (activeInA ⟨k', hk⟩) = true then 1 else 0 : Nat) : Int) + _ = _
      cases activeInA ⟨k', hk⟩ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem suffixCount_add_sumFin (f : Fin 14 → Bool) (idx slots : Nat) (h : idx + slots = 14) :
    (suffixCount f idx slots h : Int) +
    sumFin idx (fun i => if f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = true then 1 else 0) =
    sumFin 14 (fun i => if f i = true then 1 else 0) := by
  induction slots generalizing idx with
  | zero =>
    have h14 : idx = 14 := by omega
    subst h14
    simp only [suffixCount]
    have hc : sumFin 14 (fun i => if f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl 14)⟩ = true then 1 else 0) =
        sumFin 14 (fun i => if f i = true then 1 else 0) :=
      sumFin_congr (fun _ => rfl)
    rw [hc]; omega
  | succ s ih =>
    have hnext := ih (idx + 1) (by omega)
    have hsum_step : sumFin (idx + 1) (fun i => if f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = true then (1 : Int) else 0) =
        sumFin idx (fun i => if f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = true then 1 else 0) +
        (if f ⟨idx, by omega⟩ = true then 1 else 0) := rfl
    rw [hsum_step] at hnext
    simp only [suffixCount]
    cases hfi : f ⟨idx, by omega⟩ <;> simp only [hfi, Bool.false_eq_true, ite_true, ite_false] at hnext ⊢ <;> omega

theorem active_7clique_obstruction (f : Fin 14 → Bool)
    (hsize : sumFin 14 (fun i => if f i = true then (1 : Int) else 0) = 7)
    (hA : ∃ i : Fin 14, f i = true ∧ activeInA i = true)
    (hB : ∃ j : Fin 14, f j = true ∧ activeInA j = false)
    (hcl : ∀ (i j : Fin 14), i ≠ j → f i = true → f j = true →
      weightInt (activeVert i) (activeVert j) < THRESH_INT) :
    f ⟨10, by decide⟩ = true ∧
    (let ca := sumFin 14 (fun i => if (f i && activeInA i) = true then (1 : Int) else 0)
     ca = 2 ∨ ca = 3 ∨ ca = 5) := by
  have hsc0 : suffixCount f 0 14 rfl = 7 := by
    have h0 := suffixCount_add_sumFin f 0 14 rfl
    have hz : sumFin 0 (fun i => if f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.zero_le 14)⟩ = true then (1 : Int) else 0) = 0 := rfl
    rw [hz, hsize] at h0
    omega
  have hchk0 : checkAll7Subsets 0 14 (suffixCount f 0 14 rfl) (prefixList f 0 (by decide)) = true := by
    rw [hsc0]
    exact all_3432_7subsets_checked
  have hres := checkAll7Subsets_sound f 0 14 rfl hchk0
  unfold checkCrossing7Subset at hres
  have hca_eq : (countAList (prefixList f 14 (Nat.le_refl 14)) : Int) =
      sumFin 14 (fun i => if (f i && activeInA i) = true then (1 : Int) else 0) := by
    exact countAList_eq_sumFin f 14 (Nat.le_refl 14)
  have hca_pos : 0 < countAList (prefixList f 14 (Nat.le_refl 14)) := by
    rcases hA with ⟨i, hfi, hiA⟩
    have hge := sumFin_elem_le (f := fun k : Fin 14 => if (f k && activeInA k) = true then (1 : Int) else 0)
      (fun k => by cases f k <;> cases activeInA k <;> decide) i
    simp only [hfi, hiA, Bool.true_and, ite_true] at hge
    omega
  have hca_lt7 : countAList (prefixList f 14 (Nat.le_refl 14)) < 7 := by
    rcases hB with ⟨j, hfj, hjB⟩
    have hcompl : sumFin 14 (fun k => if (f k && activeInA k) = true then (1 : Int) else 0) +
        sumFin 14 (fun k => if (f k && !activeInA k) = true then (1 : Int) else 0) =
        sumFin 14 (fun k => if f k = true then (1 : Int) else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro k
      cases f k <;> cases activeInA k <;> decide
    have hgeB := sumFin_elem_le (f := fun k : Fin 14 => if (f k && !activeInA k) = true then (1 : Int) else 0)
      (fun k => by cases f k <;> cases activeInA k <;> decide) j
    simp only [hfj, hjB, Bool.not_false, Bool.true_and, ite_true] at hgeB
    omega
  have hnot07 : (countAList (prefixList f 14 (Nat.le_refl 14)) == 0 ||
      countAList (prefixList f 14 (Nat.le_refl 14)) == 7) = false := by
    have hne0 : (countAList (prefixList f 14 (Nat.le_refl 14)) == 0) = false := nat_beq_false (by omega)
    have hne7 : (countAList (prefixList f 14 (Nat.le_refl 14)) == 7) = false := nat_beq_false (by omega)
    simp [hne0, hne7]
  have hcl_true : isCliqueList (prefixList f 14 (Nat.le_refl 14)) = true :=
    isCliqueList_prefixList f 14 (Nat.le_refl 14) (fun i j hne hfi hfj => active_adj_spec hne (hcl i j hne hfi hfj))
  dsimp at hres
  simp only [hnot07, hcl_true, Bool.not_true, Bool.false_eq_true, ite_false] at hres
  have hboth := Bool.and_eq_true_iff.mp hres
  refine ⟨contains10_implies_f10 f hboth.1, ?_⟩
  cases Bool.or_eq_true_iff.mp hboth.2 with
  | inl h23 =>
    cases Bool.or_eq_true_iff.mp h23 with
    | inl h2 => left; have := nat_eq_of_beq h2; omega
    | inr h3 => right; left; have := nat_eq_of_beq h3; omega
  | inr h5 => right; right; have := nat_eq_of_beq h5; omega

/-! ## 6. Main Global Lower Bound Theorem (`OPT ≥ 13980156859 / 10000000`) -/

theorem sumFin175_active_eq_sumFin14 (g : Fin 175 → Int)
    (hsupp : ∀ v : Fin 175, isActive v = false → g v = 0) :
    sumFin 175 g = sumFin 14 (fun i => g (activeVert i)) := by
  have h1 : ∀ (k : Nat) (hk : k ≤ 175),
      sumFin k (fun v => g ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩) =
      sumFin 14 (fun i => if activeVertNat i < k then g (activeVert i) else 0) := by
    intro k hk
    induction k with
    | zero =>
      have hl : sumFin 0 (fun v => g ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.zero_le 175)⟩) = 0 := rfl
      have hz : sumFin 14 (fun i => if activeVertNat i < 0 then g (activeVert i) else 0) =
          sumFin 14 (fun _ => (0 : Int)) := by
        apply sumFin_congr; intro i; simp
      rw [hl, hz, sumFin_const, Int.mul_zero]
    | succ k' ih =>
      have hl : sumFin (k' + 1) (fun v => g ⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩) =
          sumFin k' (fun v => g ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_of_succ_le hk)⟩) +
          g ⟨k', hk⟩ := rfl
      rw [hl, ih (Nat.le_of_succ_le hk)]
      have hsplit : sumFin 14 (fun i => if activeVertNat i < k' + 1 then g (activeVert i) else 0) =
          sumFin 14 (fun i => if activeVertNat i < k' then g (activeVert i) else 0) +
          sumFin 14 (fun i => if activeVertNat i = k' then g (activeVert i) else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro i
        by_cases hlt : activeVertNat i < k'
        · have h1' : activeVertNat i < k' + 1 := by omega
          have h2' : activeVertNat i ≠ k' := by omega
          simp only [h1', hlt, h2', ite_true, ite_false]; omega
        · by_cases heq : activeVertNat i = k'
          · simp only [heq, Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false]; omega
          · have h1' : ¬ activeVertNat i < k' + 1 := by omega
            simp only [h1', hlt, heq, ite_false]; omega
      rw [hsplit]
      congr 1
      cases hact : isActive ⟨k', hk⟩
      · rw [hsupp ⟨k', hk⟩ hact]
        have hnone : ∀ i : Fin 14, activeVertNat i ≠ k' := by
          intro i heq
          have hi_act := activeVert_isActive i
          have hveq : activeVert i = ⟨k', hk⟩ := Fin.ext heq
          rw [hveq, hact] at hi_act
          cases hi_act
        have hz : sumFin 14 (fun i => if activeVertNat i = k' then g (activeVert i) else 0) =
            sumFin 14 (fun _ => (0 : Int)) := by
          apply sumFin_congr; intro i; simp only [hnone i, ite_false]
        rw [hz, sumFin_const, Int.mul_zero]
      · let j : Fin 14 := activeIdx ⟨k', hk⟩
        have hjv : activeVert j = ⟨k', hk⟩ := activeVert_activeIdx hact
        have huniq : ∀ i : Fin 14, activeVertNat i = k' ↔ i = j := by
          intro i
          constructor
          · intro heq
            exact activeVert_inj (by rw [hjv]; exact Fin.ext heq)
          · intro hij; subst hij; exact congrArg Fin.val hjv
        have hc : sumFin 14 (fun i => if activeVertNat i = k' then g (activeVert i) else 0) =
            sumFin 14 (fun i => if i = j then g ⟨k', hk⟩ else 0) := by
          apply sumFin_congr
          intro i
          by_cases hij : i = j
          · subst hij
            have hm := (huniq j).mpr rfl
            simp only [hm, ite_true, hjv]
          · have hm : activeVertNat i ≠ k' := fun h => hij ((huniq i).mp h)
            simp only [hm, hij, ite_false]
        rw [hc]
        have hmul : sumFin 14 (fun i => if i = j then g ⟨k', hk⟩ else 0) =
            sumFin 14 (fun i => (if i = j then (1 : Int) else 0) * g ⟨k', hk⟩) := by
          apply sumFin_congr; intro i; by_cases hij : i = j <;> simp [hij]
        have hpull : ∀ (m : Nat) (p : Fin m → Int) (c : Int),
            sumFin m (fun i => p i * c) = sumFin m p * c := by
          intro m p c
          induction m with
          | zero => simp [sumFin]
          | succ m' ihm => simp only [sumFin]; rw [ihm, Int.add_mul]
        rw [hmul, hpull, sumFin_single_eq_one, Int.one_mul]
  have h175 := h1 175 (Nat.le_refl 175)
  have hcongrL : sumFin 175 (fun v => g ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_refl 175)⟩) = sumFin 175 g :=
    sumFin_congr (fun _ => rfl)
  rw [← hcongrL, h175]
  apply sumFin_congr
  intro i
  have hlt : activeVertNat i < 175 := (activeVert i).isLt
  simp only [hlt, ite_true]

theorem kauru_no_solution_below_T_opt (x : Fin 175 → Fin 25 → Int) (t : Q)
    (h : ValidFeasible x t) (ht : Q.lt t Q.T_opt) : False := by
  let aCount : Fin 25 → Int := fun c => sumFin 175 (fun v => if inA v = true then x v c else 0)
  let bCount : Fin 25 → Int := fun c => sumFin 175 (fun v => if inA v = true then 0 else x v c)
  have hsum_ab : ∀ c : Fin 25, aCount c + bCount c = 7 := by
    intro c
    dsimp [aCount, bCount]
    rw [← sumFin_add]
    have hc : sumFin 175 (fun v => (if inA v = true then x v c else 0) + (if inA v = true then 0 else x v c)) =
        sumFin 175 (fun v => x v c) := by
      apply sumFin_congr; intro v; cases inA v <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.zero_add, Int.add_zero]
    rw [hc]
    exact cluster_size_eq_7 h c
  have hnn_x : ∀ v c, 0 ≤ x v c := by
    intro v c; cases h.binary v c with | inl h0 => omega | inr h1 => omega
  have hnn_a : ∀ c, 0 ≤ aCount c := fun c =>
    sumFin_nonneg (fun v => by
      cases inA v
      · simp only [Bool.false_eq_true, ite_false]; exact Int.le_refl 0
      · simp only [ite_true]; exact hnn_x v c)
  have hnn_b : ∀ c, 0 ≤ bCount c := fun c =>
    sumFin_nonneg (fun v => by
      cases inA v
      · simp only [Bool.false_eq_true, ite_false]; exact hnn_x v c
      · simp only [ite_true]; exact Int.le_refl 0)
  have htotA : sumFin 25 aCount = 48 := by
    dsimp [aCount]
    rw [sumFin_swap 25 175 (fun c v => if inA v = true then x v c else 0)]
    have hc : sumFin 175 (fun v => sumFin 25 (fun c => if inA v = true then x v c else 0)) =
        sumFin 175 (fun v => if inA v = true then (1 : Int) else 0) := by
      apply sumFin_congr
      intro v
      cases hv : inA v
      · simp only [Bool.false_eq_true, ite_false]; rw [sumFin_const, Int.mul_zero]
      · simp only [ite_true]; exact h.assign v
    rw [hc]
    exact compA_size_eq_48
  have hcross_props : ∀ c : Fin 25, 0 < aCount c → 0 < bCount c →
      x ⟨60, by decide⟩ c = 1 ∧ (aCount c = 2 ∨ aCount c = 3 ∨ aCount c = 5) := by
    intro c ha_pos hb_pos
    have ⟨va, hva_pos⟩ := sumFin_exists_pos_of_pos
      (fun v => by
        cases inA v
        · simp only [Bool.false_eq_true, ite_false]; exact Int.le_refl 0
        · simp only [ite_true]; exact hnn_x v c) ha_pos
    have ⟨vb, hvb_pos⟩ := sumFin_exists_pos_of_pos
      (fun v => by
        cases inA v
        · simp only [Bool.false_eq_true, ite_false]; exact hnn_x v c
        · simp only [ite_true]; exact Int.le_refl 0) hb_pos
    have hva_inA : inA va = true := by
      cases h1 : inA va
      · rw [h1] at hva_pos; simp only [Bool.false_eq_true, ite_false] at hva_pos; omega
      · rfl
    have hva_x : x va c = 1 := by
      rw [hva_inA] at hva_pos; simp only [ite_true] at hva_pos
      cases h.binary va c with | inl h0 => omega | inr h1 => exact h1
    have hvb_inB : inA vb = false := by
      cases h1 : inA vb
      · rfl
      · rw [h1] at hvb_pos; simp only [ite_true] at hvb_pos; omega
    have hvb_x : x vb c = 1 := by
      rw [hvb_inB] at hvb_pos; simp only [Bool.false_eq_true, ite_false] at hvb_pos
      cases h.binary vb c with | inl h0 => omega | inr h1 => exact h1
    have hall_act : ∀ v : Fin 175, x v c = 1 → isActive v = true := by
      intro v hxv
      cases hvA : inA v
      · have hne : va ≠ v := by intro heq; subst heq; rw [hva_inA] at hvA; cases hvA
        have hlt := co_clustered_weightInt_lt h ht hne hva_x hxv
        exact (cross_lt_forces_active va v (by rw [hva_inA, hvA]; decide) hlt).2
      · have hne : v ≠ vb := by intro heq; subst heq; rw [hvb_inB] at hvA; cases hvA
        have hlt := co_clustered_weightInt_lt h ht hne hxv hvb_x
        exact (cross_lt_forces_active v vb (by rw [hvA, hvb_inB]; decide) hlt).1
    have hsupp_x : ∀ v : Fin 175, isActive v = false → x v c = 0 := by
      intro v hv
      cases h.binary v c with
      | inl h0 => exact h0
      | inr h1 => have := hall_act v h1; rw [hv] at this; cases this
    let f : Fin 14 → Bool := fun i => decide (x (activeVert i) c = 1)
    have hf_eq : ∀ i : Fin 14, (if f i = true then (1 : Int) else 0) = x (activeVert i) c := by
      intro i
      dsimp [f]
      cases h.binary (activeVert i) c with
      | inl h0 => simp only [h0]; rfl
      | inr h1 => simp only [h1]; rfl
    have hf_size : sumFin 14 (fun i => if f i = true then (1 : Int) else 0) = 7 := by
      rw [sumFin_congr hf_eq, ← sumFin175_active_eq_sumFin14 (fun v => x v c) hsupp_x]
      exact cluster_size_eq_7 h c
    have hf_A : ∃ i : Fin 14, f i = true ∧ activeInA i = true := by
      refine ⟨activeIdx va, ?_, ?_⟩
      · dsimp [f]; rw [activeVert_activeIdx (hall_act va hva_x), hva_x]; rfl
      · rw [activeInA_spec, activeVert_activeIdx (hall_act va hva_x)]; exact hva_inA
    have hf_B : ∃ j : Fin 14, f j = true ∧ activeInA j = false := by
      refine ⟨activeIdx vb, ?_, ?_⟩
      · dsimp [f]; rw [activeVert_activeIdx (hall_act vb hvb_x), hvb_x]; rfl
      · rw [activeInA_spec, activeVert_activeIdx (hall_act vb hvb_x)]; exact hvb_inB
    have hf_cl : ∀ (i j : Fin 14), i ≠ j → f i = true → f j = true →
        weightInt (activeVert i) (activeVert j) < THRESH_INT := by
      intro i j hne hfi hfj
      have hxi : x (activeVert i) c = 1 := of_decide_eq_true hfi
      have hxj : x (activeVert j) c = 1 := of_decide_eq_true hfj
      have hvne : activeVert i ≠ activeVert j := fun heq => hne (activeVert_inj heq)
      exact co_clustered_weightInt_lt h ht hvne hxi hxj
    have ⟨hf10, hca_disj⟩ := active_7clique_obstruction f hf_size hf_A hf_B hf_cl
    have hx60 : x ⟨60, by decide⟩ c = 1 := of_decide_eq_true hf10
    have ha_eq : aCount c = sumFin 14 (fun i => if (f i && activeInA i) = true then (1 : Int) else 0) := by
      dsimp [aCount]
      rw [sumFin175_active_eq_sumFin14 (fun v => if inA v = true then x v c else 0)
        (fun v hv => by rw [hsupp_x v hv]; cases inA v <;> rfl)]
      apply sumFin_congr
      intro i
      rw [← activeInA_spec i]
      cases activeInA i
      · simp only [Bool.false_eq_true, Bool.and_false, ite_false]
      · simp only [ite_true, Bool.and_true]; exact (hf_eq i).symm
    rw [← ha_eq] at hca_disj
    exact ⟨hx60, hca_disj⟩
  have h60_sum := h.assign ⟨60, by decide⟩
  have ⟨c60, hc60_pos⟩ := sumFin_exists_pos_of_pos (fun c => hnn_x ⟨60, by decide⟩ c) (by omega)
  have hc60_one : x ⟨60, by decide⟩ c60 = 1 := by
    cases h.binary ⟨60, by decide⟩ c60 with | inl h0 => omega | inr h1 => exact h1
  have hother_mod7 : ∀ c : Fin 25, c ≠ c60 → aCount c % 7 = 0 := by
    intro c hne
    have ha0 := hnn_a c
    have hb0 := hnn_b c
    have hab := hsum_ab c
    by_cases ha0eq : aCount c = 0
    · rw [ha0eq]; decide
    · by_cases hb0eq : bCount c = 0
      · have ha7 : aCount c = 7 := by omega
        rw [ha7]; decide
      · have ⟨hx60, _⟩ := hcross_props c (by omega) (by omega)
        have heq := sumFin_binary_unique_one (h.binary ⟨60, by decide⟩) h60_sum hx60 hc60_one
        exact False.elim (hne heq)
  have hmod_eq := sumFin_mod7_single_except c60 hother_mod7
  rw [htotA] at hmod_eq
  have ha0 := hnn_a c60
  have hb0 := hnn_b c60
  have hab := hsum_ab c60
  by_cases ha0eq : aCount c60 = 0
  · omega
  · by_cases hb0eq : bCount c60 = 0
    · omega
    · have ⟨_, hca_cases⟩ := hcross_props c60 (by omega) (by omega)
      rcases hca_cases with h2 | h3 | h5 <;> omega

theorem kauru_global_lower_bound (x : Fin 175 → Fin 25 → Int) (t : Q)
    (h : ValidFeasible x t) : Q.le Q.T_opt t := by
  cases Q.le_or_lt Q.T_opt t with
  | inl hle => exact hle
  | inr hlt => exact False.elim (kauru_no_solution_below_T_opt x t h hlt)

/-! ## 7. Upper Bound Witness (Official Sol 1) & Exact Optimality -/

def sol1X (v : Fin 175) (c : Fin 25) : Int :=
  if c = sol1Cluster v then 1 else 0

def checkSol1Cap : Bool :=
  checkInterval 5 0 25 (fun c =>
    decide (sumInterval 8 0 175 (fun v => if c == sol1ClusterNat v then 1 else 0) ≤ 7))

theorem sol1_cap_checked : checkSol1Cap = true := by
  decide

def checkSol1Pair (u v : Nat) : Bool :=
  if sol1ClusterNat u == sol1ClusterNat v then Nat.ble (weightIntNat u v) THRESH_INT else true

def checkSol1Pairs : Bool :=
  checkInterval 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSol1Pair u v))

theorem sol1_pairs_checked : checkSol1Pairs = true := by
  decide

theorem Q.le_T_opt_of_le_thresh (d : Nat) (h : d ≤ THRESH_INT) :
    Q.le (Q.ofScaled9 d) Q.T_opt := by
  unfold THRESH_INT at h
  unfold Q.le Q.ofScaled9 Q.T_opt SCALE
  dsimp
  have h1 : (d : Int) ≤ (1398015685900 : Int) := Int.ofNat_le.mpr h
  have h2 : (d : Int) * 10000000 ≤ (1398015685900 : Int) * 10000000 :=
    Int.mul_le_mul_of_nonneg_right h1 (by decide)
  have h3 : (1398015685900 : Int) * 10000000 = (13980156859 : Int) * 1000000000 := by decide
  rw [h3] at h2
  exact h2

theorem sub_175_le_256 (a : Nat) : 175 - (a + 1) ≤ 256 := by
  omega

theorem kauru_upper_bound_witness : ValidFeasible sol1X Q.T_opt where
  t_nonneg := by unfold Q.le Q.zero Q.T_opt; decide
  binary := by
    intro v c
    unfold sol1X
    by_cases h : c = sol1Cluster v
    · right; simp only [h, ite_true]
    · left; simp only [h, ite_false]
  assign := by
    intro v
    exact sumFin_single_eq_one (sol1Cluster v)
  cap := by
    intro c
    have hchk := checkInterval_sound 5 0 25 _ (by decide) sol1_cap_checked c.val (Nat.zero_le _) c.isLt
    have hle : sumInterval 8 0 175 (fun v => if c.val == sol1ClusterNat v then (1 : Int) else 0) ≤ 7 :=
      of_decide_eq_true hchk
    have heq : sumFin 175 (fun v => sol1X v c) =
        sumInterval 8 0 175 (fun v => if c.val == sol1ClusterNat v then (1 : Int) else 0) := by
      apply sumFin_eq_sumInterval8 175 (by decide)
      intro k hk
      unfold sol1X sol1Cluster sol1ClusterNat
      by_cases h : c.val = sol1ClusterTree.get k % 25
      · have hc : c = ⟨sol1ClusterTree.get k % 25, Nat.mod_lt _ (by decide)⟩ := Fin.ext h
        rw [hc]; simp only [ite_true, nat_beq_true rfl]
      · have hc : c ≠ ⟨sol1ClusterTree.get k % 25, Nat.mod_lt _ (by decide)⟩ := fun he => h (congrArg Fin.val he)
        have hb : (c.val == sol1ClusterTree.get k % 25) = false := nat_beq_false h
        simp only [hc, hb, Bool.false_eq_true, ite_false]
    rw [heq]
    exact hle
  pair_bound := by
    intro u v c huv
    have htn : Q.le Q.zero Q.T_opt := by unfold Q.le Q.zero Q.T_opt; decide
    by_cases hu : c = sol1Cluster u
    · have hxu : sol1X u c = 1 := by unfold sol1X; simp only [hu, ite_true]
      by_cases hv : c = sol1Cluster v
      · have hxv : sol1X v c = 1 := by unfold sol1X; simp only [hv, ite_true]
        rw [hxu, hxv]
        have hsame : sol1ClusterNat u.val = sol1ClusterNat v.val := congrArg Fin.val (hu.symm.trans hv)
        have h1 : checkInterval 8 (u.val + 1) 175 (fun v => checkSol1Pair u.val v) = true :=
          checkInterval_sound 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSol1Pair u v))
            (by decide) sol1_pairs_checked u.val (Nat.zero_le _) u.isLt
        have hchk : checkSol1Pair u.val v.val = true :=
          checkInterval_sound 8 (u.val + 1) 175 (fun v => checkSol1Pair u.val v)
            (sub_175_le_256 u.val) h1 v.val huv v.isLt
        unfold checkSol1Pair at hchk
        have hsameb : (sol1ClusterNat u.val == sol1ClusterNat v.val) = true := nat_beq_true hsame
        simp only [hsameb, ite_true] at hchk
        have hwle : weightInt u v ≤ THRESH_INT := Nat.ble_eq.mp hchk
        exact Q.pair_row_of_two (weightInt u v) Q.T_opt (Q.le_T_opt_of_le_thresh (weightInt u v) hwle)
      · have hxv : sol1X v c = 0 := by unfold sol1X; simp only [hv, ite_false]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (1 + 0) Q.T_opt (by decide) htn
    · have hxu : sol1X u c = 0 := by unfold sol1X; simp only [hu, ite_false]
      by_cases hv : c = sol1Cluster v
      · have hxv : sol1X v c = 1 := by unfold sol1X; simp only [hv, ite_true]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (0 + 1) Q.T_opt (by decide) htn
      · have hxv : sol1X v c = 0 := by unfold sol1X; simp only [hv, ite_false]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (0 + 0) Q.T_opt (by decide) htn

theorem kauru_tight_pair_witness :
    sol1X ⟨11, by decide⟩ ⟨10, by decide⟩ = 1 ∧
    sol1X ⟨18, by decide⟩ ⟨10, by decide⟩ = 1 ∧
    Q.eqv (weightQ ⟨11, by decide⟩ ⟨18, by decide⟩) Q.T_opt := by
  unfold sol1X weightQ Q.eqv Q.ofScaled9 Q.T_opt SCALE
  decide

theorem kauru_exact_optimality :
    (∀ (x : Fin 175 → Fin 25 → Int) (t : Q), ValidFeasible x t → Q.le Q.T_opt t) ∧
    ValidFeasible sol1X Q.T_opt :=
  ⟨kauru_global_lower_bound, kauru_upper_bound_witness⟩

theorem kauru_strict_below_infeasible :
    ¬ ∃ (x : Fin 175 → Fin 25 → Int), ValidFeasible x ⟨1398015685899, 1000000000, by decide⟩ := by
  intro ⟨x, hx⟩
  have hlt : Q.lt ⟨1398015685899, 1000000000, by decide⟩ Q.T_opt := by
    unfold Q.lt Q.T_opt; decide
  exact kauru_no_solution_below_T_opt x ⟨1398015685899, 1000000000, by decide⟩ hx hlt

/-! ## 8. Inhabitation & Negative Controls (`hyps_inhabited`, `junkModel_*`) -/

theorem hyps_inhabited : ∃ (x : Fin 175 → Fin 25 → Int) (t : Q), ValidFeasible x t :=
  ⟨sol1X, Q.T_opt, kauru_upper_bound_witness⟩

theorem junkModel_nonbinary_rejected :
    ¬ ValidFeasible (fun v c => if v.val = 0 && c.val = 0 then 2 else sol1X v c) Q.T_opt := by
  intro h
  have hb := h.binary ⟨0, by decide⟩ ⟨0, by decide⟩
  simp at hb

def junkOvercapX (v : Fin 175) (c : Fin 25) : Int :=
  if v.val = 0 then (if c.val = 10 then 1 else 0) else sol1X v c

theorem junkModel_overcapacity_rejected :
    ¬ ValidFeasible junkOvercapX Q.T_opt := by
  intro h
  have hc := h.cap ⟨10, by decide⟩
  have h8 : sumFin 175 (fun v => junkOvercapX v ⟨10, by decide⟩) = 8 := by
    rw [sumFin_eq_sumInterval8 175 (by decide) _
      (fun k => if k == 0 then 1 else if 10 == sol1ClusterNat k then 1 else 0)
      (fun k hk => by
        unfold junkOvercapX sol1X sol1Cluster sol1ClusterNat
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · have hb0 : (k == 0) = false := nat_beq_false hk0
          simp only [hk0, hb0, Bool.false_eq_true, ite_false]
          by_cases h10 : 10 = sol1ClusterTree.get k % 25
          · have hfc : (⟨10, by decide⟩ : Fin 25) = ⟨sol1ClusterTree.get k % 25, Nat.mod_lt _ (by decide)⟩ := Fin.ext h10
            have hb10 : (10 == sol1ClusterTree.get k % 25) = true := nat_beq_true h10
            simp only [hfc, hb10, ite_true]
          · have hfc : (⟨10, by decide⟩ : Fin 25) ≠ ⟨sol1ClusterTree.get k % 25, Nat.mod_lt _ (by decide)⟩ :=
              fun he => h10 (congrArg Fin.val he)
            have hb10 : (10 == sol1ClusterTree.get k % 25) = false := nat_beq_false h10
            simp only [hfc, hb10, Bool.false_eq_true, ite_false])]
    decide
  omega

theorem junkModel_below_opt_rejected :
    ¬ ValidFeasible sol1X ⟨1398015685899, 1000000000, by decide⟩ := by
  intro h
  have hp := h.pair_bound ⟨11, by decide⟩ ⟨18, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hfalse : ¬ Q.le
      (Q.sub (Q.mulInt (weightQ ⟨11, by decide⟩ ⟨18, by decide⟩)
        (sol1X ⟨11, by decide⟩ ⟨10, by decide⟩ + sol1X ⟨18, by decide⟩ ⟨10, by decide⟩))
        ⟨1398015685899, 1000000000, by decide⟩)
      (weightQ ⟨11, by decide⟩ ⟨18, by decide⟩) := by
    unfold Q.le Q.sub Q.mulInt weightQ Q.ofScaled9 SCALE sol1X
    decide
  exact hfalse hp

theorem junkModel_neg_t_rejected :
    ¬ ValidFeasible sol1X ⟨-1, 1, by decide⟩ := by
  intro h
  have ht := h.t_nonneg
  have hfalse : ¬ Q.le Q.zero ⟨-1, 1, by decide⟩ := by
    unfold Q.le Q.zero; decide
  exact hfalse ht

/-! ## 9. Sharp Forced Crossing-Cluster Theorem (`OPT(K forbidden) = OPT(11,18 separated) = U`) -/

def U_INT : Nat := 1426308115400
def Q.U_forced : Q := ⟨14263081154, 10000000, by decide⟩

theorem Q.U_forced_eqv_reduced : Q.eqv Q.U_forced ⟨7131540577, 5000000, by decide⟩ := by
  unfold Q.eqv Q.U_forced; decide

theorem Q.ofScaled9_U_forced_eqv : Q.eqv (Q.ofScaled9 U_INT) Q.U_forced := by
  unfold Q.eqv Q.ofScaled9 Q.U_forced SCALE U_INT; decide

theorem Q.lt_U_forced_implies_weight_lt (d : Nat) (t : Q)
    (hdt : Q.le (Q.ofScaled9 d) t) (ht : Q.lt t Q.U_forced) :
    d < U_INT := by
  unfold Q.le Q.ofScaled9 SCALE at hdt
  unfold Q.lt Q.U_forced at ht
  unfold U_INT
  dsimp at hdt ht ⊢
  have hden : (0 : Int) < (t.den : Int) := Int.natCast_pos.mpr t.den_pos
  have h1 : ((d : Int) * (t.den : Int)) * 10000000 ≤ (t.num * 1000000000) * 10000000 :=
    Int.mul_le_mul_of_nonneg_right hdt (by decide)
  have h2 : (t.num * 10000000) * 1000000000 < (14263081154 * (t.den : Int)) * 1000000000 :=
    Int.mul_lt_mul_of_pos_right ht (by decide)
  have hmid : (t.num * 1000000000) * 10000000 = (t.num * 10000000) * 1000000000 := by omega
  have h3 : ((d : Int) * (t.den : Int)) * 10000000 < (14263081154 * (t.den : Int)) * 1000000000 := by omega
  have hl : ((d : Int) * (t.den : Int)) * 10000000 = ((d : Int) * 10000000) * (t.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (t.den : Int) 10000000, ← Int.mul_assoc]
  have hr : (14263081154 * (t.den : Int)) * 1000000000 = ((1426308115400 : Int) * 10000000) * (t.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (t.den : Int) 1000000000, ← Int.mul_assoc]
    have hc : (14263081154 : Int) * 1000000000 = (1426308115400 : Int) * 10000000 := by decide
    rw [hc]
  rw [hl, hr] at h3
  have h4 : (d : Int) * 10000000 < (1426308115400 : Int) * 10000000 :=
    Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hden)
  omega

theorem Q.le_U_forced_of_le_u (d : Nat) (h : d ≤ U_INT) :
    Q.le (Q.ofScaled9 d) Q.U_forced := by
  unfold U_INT at h
  unfold Q.le Q.ofScaled9 Q.U_forced SCALE
  dsimp
  have h1 : (d : Int) ≤ (1426308115400 : Int) := Int.ofNat_le.mpr h
  have h2 : (d : Int) * 10000000 ≤ (1426308115400 : Int) * 10000000 :=
    Int.mul_le_mul_of_nonneg_right h1 (by decide)
  have h3 : (1426308115400 : Int) * 10000000 = (14263081154 : Int) * 1000000000 := by decide
  rw [h3] at h2
  exact h2

theorem co_clustered_weightInt_lt_U {x : Fin 175 → Fin 25 → Int} {t : Q}
    (h : ValidFeasible x t) (ht : Q.lt t Q.U_forced) {u v : Fin 175} {c : Fin 25}
    (hne : u ≠ v) (hu : x u c = 1) (hv : x v c = 1) :
    weightInt u v < U_INT :=
  Q.lt_U_forced_implies_weight_lt (weightInt u v) t (co_clustered_weight_le h hne hu hv) ht

def isActiveANat (v : Nat) : Bool :=
  v == 11 || v == 56 || v == 60 || v == 61 || v == 62 || v == 63

def isActiveA (v : Fin 175) : Bool := isActiveANat v.val

def isForcedKNat (v : Nat) : Bool := isActiveANat v || v == 18

def isForcedK (v : Fin 175) : Bool := isForcedKNat v.val

def checkCrossPairBelowU (a b : Nat) : Bool :=
  if !inANat b then
    if Nat.blt (weightIntNat a b) U_INT then isActiveANat a else true
  else true

def checkAllCrossPairsBelowU : Bool :=
  checkInterval 8 0 175 (fun a =>
    if inANat a then checkInterval 8 0 175 (fun b => checkCrossPairBelowU a b) else true)

theorem all_cross_pairs_below_U_checked : checkAllCrossPairsBelowU = true := by
  decide

def checkV62CrossBelowU : Bool :=
  checkInterval 8 0 175 (fun b =>
    if !inANat b && Nat.blt (weightIntNat 62 b) U_INT then (b == 18 || b == 20) else true)

theorem v62_cross_below_U_checked : checkV62CrossBelowU = true := by
  decide

def isV11BNeighborNat (b : Nat) : Bool :=
  b == 18 || b == 24 || b == 36 || b == 37 || b == 40 || b == 42

def checkV11CrossBelowU : Bool :=
  checkInterval 8 0 175 (fun b =>
    if !inANat b && Nat.blt (weightIntNat 11 b) U_INT then isV11BNeighborNat b else true)

theorem v11_cross_below_U_checked : checkV11CrossBelowU = true := by
  decide

theorem activeA_size_eq_6 :
    sumFin 175 (fun v => if isActiveA v = true then (1 : Int) else 0) = 6 := by
  rw [sumFin_eq_sumInterval8 175 (by decide) _ (fun k => if isActiveANat k = true then 1 else 0) (fun _ _ => rfl)]
  decide

theorem v11_b_neighbors_no18_size_eq_5 :
    sumFin 175 (fun v => if (isV11BNeighborNat v.val && !(v.val == 18)) = true then (1 : Int) else 0) = 5 := by
  rw [sumFin_eq_sumInterval8 175 (by decide) _
    (fun k => if (isV11BNeighborNat k && !(k == 18)) = true then 1 else 0) (fun _ _ => rfl)]
  decide

theorem v62_b_neighbors_size_eq_2 :
    sumFin 175 (fun v => if (v.val == 18 || v.val == 20) = true then (1 : Int) else 0) = 2 := by
  rw [sumFin_eq_sumInterval8 175 (by decide) _
    (fun k => if (k == 18 || k == 20) = true then 1 else 0) (fun _ _ => rfl)]
  decide

theorem activeA_subset_A (v : Fin 175) (ha : isActiveA v = true) : inA v = true := by
  have hchk : checkInterval 8 0 175 (fun k => if isActiveANat k then inANat k else true) = true := by decide
  have h1 := checkInterval_sound 8 0 175 _ (by decide) hchk v.val (Nat.zero_le _) v.isLt
  have ha' : isActiveANat v.val = true := ha
  simp only [ha', ite_true] at h1
  exact h1

theorem cross_lt_U_forces_activeA (a b : Fin 175)
    (ha : inA a = true) (hb : inA b = false) (hlt : weightInt a b < U_INT) :
    isActiveA a = true := by
  have h1 := checkInterval_sound 8 0 175 _ (by decide) all_cross_pairs_below_U_checked a.val (Nat.zero_le _) a.isLt
  have ha' : inANat a.val = true := ha
  simp only [ha', ite_true] at h1
  have h2 := checkInterval_sound 8 0 175 _ (by decide) h1 b.val (Nat.zero_le _) b.isLt
  unfold checkCrossPairBelowU at h2
  have hb' : inANat b.val = false := hb
  have hlt' : Nat.blt (weightIntNat a.val b.val) U_INT = true := Nat.blt_eq.mpr hlt
  simp only [hb', Bool.not_false, hlt', ite_true] at h2
  exact h2

theorem v62_cross_lt_U_forces_18_or_20 (b : Fin 175)
    (hb : inA b = false) (hlt : weightInt ⟨62, by decide⟩ b < U_INT) :
    b.val = 18 ∨ b.val = 20 := by
  have h1 := checkInterval_sound 8 0 175 _ (by decide) v62_cross_below_U_checked b.val (Nat.zero_le _) b.isLt
  have hb' : inANat b.val = false := hb
  have hlt' : Nat.blt (weightIntNat 62 b.val) U_INT = true := Nat.blt_eq.mpr hlt
  simp only [hb', Bool.not_false, hlt', Bool.and_self, ite_true] at h1
  cases Bool.or_eq_true_iff.mp h1 with
  | inl h18 => exact Or.inl (nat_eq_of_beq h18)
  | inr h20 => exact Or.inr (nat_eq_of_beq h20)

theorem v11_cross_lt_U_forces_neighbor (b : Fin 175)
    (hb : inA b = false) (hlt : weightInt ⟨11, by decide⟩ b < U_INT) :
    isV11BNeighborNat b.val = true := by
  have h1 := checkInterval_sound 8 0 175 _ (by decide) v11_cross_below_U_checked b.val (Nat.zero_le _) b.isLt
  have hb' : inANat b.val = false := hb
  have hlt' : Nat.blt (weightIntNat 11 b.val) U_INT = true := Nat.blt_eq.mpr hlt
  simp only [hb', Bool.not_false, hlt', Bool.and_self, ite_true] at h1
  exact h1

theorem sumFin_le_of_eq_imp_all_eq {n : Nat} {f g : Fin n → Int}
    (hle : ∀ i, f i ≤ g i) (heq : sumFin n f = sumFin n g) :
    ∀ i, f i = g i := by
  induction n with
  | zero => intro i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ k ih =>
    simp only [sumFin] at heq
    have hpre_le : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
        sumFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFin_le_sumFin (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast_le := hle ⟨k, Nat.lt_succ_self k⟩
    have hpre_eq : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        sumFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by omega
    have hlast_eq : f ⟨k, Nat.lt_succ_self k⟩ = g ⟨k, Nat.lt_succ_self k⟩ := by omega
    intro i
    by_cases hi : i.val < k
    · exact ih (fun j => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hpre_eq ⟨i.val, hi⟩
    · have hival : i.val = k := by have := i.isLt; omega
      have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hival
      rw [hik]; exact hlast_eq

theorem sumFin_two_elem_le {n : Nat} {f : Fin n → Int} (hnn : ∀ i, 0 ≤ f i)
    {a b : Fin n} (hne : a ≠ b) : f a + f b ≤ sumFin n f := by
  have hge : sumFin n (fun i => (if i = a then f a else 0) + (if i = b then f b else 0)) ≤ sumFin n f := by
    apply sumFin_le_sumFin
    intro i
    by_cases hia : i = a
    · subst hia
      have hib : i ≠ b := hne
      simp only [ite_true, hib, ite_false]; omega
    · by_cases hib : i = b
      · subst hib; simp only [hia, ite_false, ite_true]; omega
      · simp only [hia, hib, ite_false]; have := hnn i; omega
  rw [sumFin_add] at hge
  have hsingle : ∀ (j : Fin n) (val : Int), sumFin n (fun i => if i = j then val else 0) = val := by
    intro j val
    have hm : sumFin n (fun i => if i = j then val else 0) =
        sumFin n (fun i => (if i = j then (1 : Int) else 0) * val) := by
      apply sumFin_congr; intro i; by_cases hij : i = j <;> simp [hij]
    have hpull : ∀ (m : Nat) (p : Fin m → Int) (c : Int),
        sumFin m (fun i => p i * c) = sumFin m p * c := by
      intro m p c
      induction m with
      | zero => simp [sumFin]
      | succ m' ihm => simp only [sumFin]; rw [ihm, Int.add_mul]
    rw [hm, hpull, sumFin_single_eq_one, Int.one_mul]
  rw [hsingle a (f a), hsingle b (f b)] at hge
  exact hge

theorem kauru_forced_cluster_below_U (x : Fin 175 → Fin 25 → Int) (t : Q)
    (h : ValidFeasible x t) (ht : Q.lt t Q.U_forced) :
    ∃ c : Fin 25, ∀ v : Fin 175, x v c = (if isForcedK v = true then 1 else 0) := by
  let aCount : Fin 25 → Int := fun c => sumFin 175 (fun v => if inA v = true then x v c else 0)
  let bCount : Fin 25 → Int := fun c => sumFin 175 (fun v => if inA v = true then 0 else x v c)
  have hsum_ab : ∀ c : Fin 25, aCount c + bCount c = 7 := by
    intro c
    dsimp [aCount, bCount]
    rw [← sumFin_add]
    have hc : sumFin 175 (fun v => (if inA v = true then x v c else 0) + (if inA v = true then 0 else x v c)) =
        sumFin 175 (fun v => x v c) := by
      apply sumFin_congr; intro v
      cases inA v <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.zero_add, Int.add_zero]
    rw [hc]
    exact cluster_size_eq_7 h c
  have hnn_x : ∀ v c, 0 ≤ x v c := by
    intro v c; cases h.binary v c with | inl h0 => omega | inr h1 => omega
  have hnn_a : ∀ c, 0 ≤ aCount c := fun c =>
    sumFin_nonneg (fun v => by
      cases inA v
      · simp only [Bool.false_eq_true, ite_false]; exact Int.le_refl 0
      · simp only [ite_true]; exact hnn_x v c)
  have hnn_b : ∀ c, 0 ≤ bCount c := fun c =>
    sumFin_nonneg (fun v => by
      cases inA v
      · simp only [Bool.false_eq_true, ite_false]; exact hnn_x v c
      · simp only [ite_true]; exact Int.le_refl 0)
  have htotA : sumFin 25 aCount = 48 := by
    dsimp [aCount]
    rw [sumFin_swap 25 175 (fun c v => if inA v = true then x v c else 0)]
    have hc : sumFin 175 (fun v => sumFin 25 (fun c => if inA v = true then x v c else 0)) =
        sumFin 175 (fun v => if inA v = true then (1 : Int) else 0) := by
      apply sumFin_congr; intro v
      cases hv : inA v
      · simp only [Bool.false_eq_true, ite_false]; rw [sumFin_const, Int.mul_zero]
      · simp only [ite_true]; exact h.assign v
    rw [hc]; exact compA_size_eq_48
  have hcross_in_actA : ∀ (c : Fin 25), 0 < bCount c →
      ∀ (a : Fin 175), inA a = true → x a c = 1 → isActiveA a = true := by
    intro c hb_pos a ha hxa
    have ⟨vb, hvb_pos⟩ := sumFin_exists_pos_of_pos
      (fun v => by
        cases inA v
        · simp only [Bool.false_eq_true, ite_false]; exact hnn_x v c
        · simp only [ite_true]; exact Int.le_refl 0) hb_pos
    have hvb_inB : inA vb = false := by
      cases h1 : inA vb
      · rfl
      · rw [h1] at hvb_pos; simp only [ite_true] at hvb_pos; omega
    have hvb_x : x vb c = 1 := by
      rw [hvb_inB] at hvb_pos; simp only [Bool.false_eq_true, ite_false] at hvb_pos
      cases h.binary vb c with | inl h0 => omega | inr h1 => exact h1
    have hne : a ≠ vb := by intro heq; subst heq; rw [ha] at hvb_inB; cases hvb_inB
    have hlt := co_clustered_weightInt_lt_U h ht hne hxa hvb_x
    exact cross_lt_U_forces_activeA a vb ha hvb_inB hlt
  let mixedA : Fin 25 → Int := fun c => if 0 < bCount c then aCount c else 0
  let pureA : Fin 25 → Int := fun c => if 0 < bCount c then 0 else aCount c
  have hsplit_tot : sumFin 25 mixedA + sumFin 25 pureA = 48 := by
    rw [← sumFin_add]
    have hc : sumFin 25 (fun c => mixedA c + pureA c) = sumFin 25 aCount := by
      apply sumFin_congr; intro c; dsimp [mixedA, pureA]
      by_cases hbc : 0 < bCount c <;> simp only [hbc, ite_true, ite_false, Int.add_zero, Int.zero_add]
    rw [hc]; exact htotA
  have hpure_mod7 : sumFin 25 pureA % 7 = 0 := by
    apply sumFin_mod7_zero
    intro c
    dsimp [pureA]
    by_cases hbc : 0 < bCount c
    · simp only [hbc, ite_true]; decide
    · simp only [hbc, ite_false]
      have hb0 := hnn_b c
      have hab := hsum_ab c
      have ha7 : aCount c = 7 := by omega
      rw [ha7]; decide
  let inMixedCluster (v : Fin 175) : Int :=
    sumFin 25 (fun c => if 0 < bCount c then (if inA v = true then x v c else 0) else 0)
  have hmixed_swap : sumFin 25 mixedA = sumFin 175 inMixedCluster := by
    have h1 : sumFin 25 mixedA =
        sumFin 25 (fun c => sumFin 175 (fun v => if 0 < bCount c then (if inA v = true then x v c else 0) else 0)) := by
      apply sumFin_congr; intro c; dsimp [mixedA, aCount]
      by_cases hbc : 0 < bCount c
      · simp only [hbc, ite_true]
      · simp only [hbc, ite_false]; rw [sumFin_const, Int.mul_zero]
    rw [h1, sumFin_swap]
  have hmixed_le_actA : ∀ v : Fin 175, inMixedCluster v ≤ (if isActiveA v = true then (1 : Int) else 0) := by
    intro v
    dsimp [inMixedCluster]
    cases hvact : isActiveA v
    · simp only [Bool.false_eq_true, ite_false]
      have hz : sumFin 25 (fun c => if 0 < bCount c then (if inA v = true then x v c else 0) else 0) =
          sumFin 25 (fun _ => (0 : Int)) := by
        apply sumFin_congr; intro c
        by_cases hbc : 0 < bCount c
        · simp only [hbc, ite_true]
          cases hvA : inA v
          · simp only [Bool.false_eq_true, ite_false]
          · simp only [ite_true]
            cases h.binary v c with
            | inl h0 => exact h0
            | inr h1 =>
              have := hcross_in_actA c hbc v hvA h1
              rw [hvact] at this; cases this
        · simp only [hbc, ite_false]
      rw [hz, sumFin_const, Int.mul_zero]; exact Int.le_refl 0
    · simp only [ite_true]
      have hle1 : sumFin 25 (fun c => if 0 < bCount c then (if inA v = true then x v c else 0) else 0) ≤
          sumFin 25 (fun c => x v c) := by
        apply sumFin_le_sumFin; intro c
        by_cases hbc : 0 < bCount c
        · simp only [hbc, ite_true]
          cases inA v
          · simp only [Bool.false_eq_true, ite_false]; exact hnn_x v c
          · simp only [ite_true]; exact Int.le_refl _
        · simp only [hbc, ite_false]; exact hnn_x v c
      rw [h.assign v] at hle1; exact hle1
  have hmixed_nn : 0 ≤ sumFin 25 mixedA :=
    sumFin_nonneg (fun c => by
      dsimp [mixedA]; by_cases hbc : 0 < bCount c
      · simp only [hbc, ite_true]; exact hnn_a c
      · simp only [hbc, ite_false]; exact Int.le_refl 0)
  have hmixed_le6 : sumFin 25 mixedA ≤ 6 := by
    rw [hmixed_swap, ← activeA_size_eq_6]
    exact sumFin_le_sumFin hmixed_le_actA
  have hmixed_eq6 : sumFin 25 mixedA = 6 := by omega
  have hall_actA_mixed : ∀ v : Fin 175, isActiveA v = true → inMixedCluster v = 1 := by
    have hsum_eq : sumFin 175 inMixedCluster =
        sumFin 175 (fun v => if isActiveA v = true then (1 : Int) else 0) := by
      rw [← hmixed_swap, hmixed_eq6, activeA_size_eq_6]
    intro v hva
    have hveq := sumFin_le_of_eq_imp_all_eq hmixed_le_actA hsum_eq v
    rw [hva] at hveq; exact hveq
  have hactA_cluster_cross : ∀ (v : Fin 175) (c : Fin 25),
      isActiveA v = true → x v c = 1 → 0 < bCount c := by
    intro v c hva hxv
    have hm1 := hall_actA_mixed v hva
    dsimp [inMixedCluster] at hm1
    have hpos_m : 0 < sumFin 25 (fun k : Fin 25 => if 0 < bCount k then (if inA v = true then x v k else 0) else 0) := by
      omega
    have ⟨c', hc'_pos⟩ := sumFin_exists_pos_of_pos (n := 25)
      (f := fun k : Fin 25 => if 0 < bCount k then (if inA v = true then x v k else 0) else 0)
      (fun k => by
        by_cases hbk : 0 < bCount k
        · simp only [hbk, ite_true]
          cases inA v
          · simp only [Bool.false_eq_true, ite_false]; exact Int.le_refl 0
          · simp only [ite_true]; exact hnn_x v k
        · simp only [hbk, ite_false]; exact Int.le_refl 0) hpos_m
    by_cases hbc' : 0 < bCount c'
    · have hvA := activeA_subset_A v hva
      simp only [hbc', hvA, ite_true] at hc'_pos
      have hx' : x v c' = 1 := by
        cases h.binary v c' with | inl h0 => omega | inr h1 => exact h1
      have hceq := sumFin_binary_unique_one (h.binary v) (h.assign v) hxv hx'
      rw [hceq]; exact hbc'
    · simp only [hbc', ite_false] at hc'_pos; omega
  have h62_sum := h.assign ⟨62, by decide⟩
  have ⟨c62, hc62_pos⟩ := sumFin_exists_pos_of_pos (fun c => hnn_x ⟨62, by decide⟩ c) (by omega)
  have hc62_x : x ⟨62, by decide⟩ c62 = 1 := by
    cases h.binary ⟨62, by decide⟩ c62 with | inl h0 => omega | inr h1 => exact h1
  have hc62_bpos : 0 < bCount c62 := hactA_cluster_cross ⟨62, by decide⟩ c62 (by decide) hc62_x
  have hc62_B_sub : ∀ v : Fin 175, (if inA v = true then (0 : Int) else x v c62) ≤
      (if (v.val == 18 || v.val == 20) = true then (1 : Int) else 0) := by
    intro v
    cases hvA : inA v
    · simp only [Bool.false_eq_true, ite_false]
      cases h.binary v c62 with
      | inl h0 =>
        rw [h0]; cases (v.val == 18 || v.val == 20) <;> decide
      | inr h1 =>
        have hne : (⟨62, by decide⟩ : Fin 175) ≠ v := by
          intro heq; subst heq; have : inA ⟨62, by decide⟩ = true := by decide
          rw [this] at hvA; cases hvA
        have hlt := co_clustered_weightInt_lt_U h ht hne hc62_x h1
        have h1820 := v62_cross_lt_U_forces_18_or_20 v hvA hlt
        have hb : (v.val == 18 || v.val == 20) = true := by
          cases h1820 with
          | inl h18 => rw [nat_beq_true h18]; rfl
          | inr h20 => rw [nat_beq_true h20]; simp
        rw [h1, hb]; decide
    · simp only [ite_true]; cases (v.val == 18 || v.val == 20) <;> decide
  have hc62_ble2 : bCount c62 ≤ 2 := by
    dsimp [bCount]
    rw [← v62_b_neighbors_size_eq_2]
    exact sumFin_le_sumFin hc62_B_sub
  have hc62_bne2 : bCount c62 ≠ 2 := by
    intro hb2
    have hsum2 : sumFin 175 (fun v => if inA v = true then (0 : Int) else x v c62) =
        sumFin 175 (fun v => if (v.val == 18 || v.val == 20) = true then (1 : Int) else 0) := by
      rw [v62_b_neighbors_size_eq_2]; exact hb2
    have heq18 := sumFin_le_of_eq_imp_all_eq hc62_B_sub hsum2 ⟨18, by decide⟩
    have heq20 := sumFin_le_of_eq_imp_all_eq hc62_B_sub hsum2 ⟨20, by decide⟩
    have h18_inB : inA ⟨18, by decide⟩ = false := by decide
    have h20_inB : inA ⟨20, by decide⟩ = false := by decide
    simp only [h18_inB, Bool.false_eq_true, ite_false] at heq18
    simp only [h20_inB, Bool.false_eq_true, ite_false] at heq20
    have hx18_c62 : x ⟨18, by decide⟩ c62 = 1 := by exact heq18
    have hx20_c62 : x ⟨20, by decide⟩ c62 = 1 := by exact heq20
    have hx11_not_c62 : x ⟨11, by decide⟩ c62 = 0 := by
      cases h.binary ⟨11, by decide⟩ c62 with
      | inl h0 => exact h0
      | inr h1 =>
        have hlt := co_clustered_weightInt_lt_U h ht (by decide) h1 hx20_c62
        have hge : U_INT ≤ weightInt ⟨11, by decide⟩ ⟨20, by decide⟩ := by decide
        omega
    have h11_sum := h.assign ⟨11, by decide⟩
    have ⟨c11, hc11_pos⟩ := sumFin_exists_pos_of_pos (fun c => hnn_x ⟨11, by decide⟩ c) (by omega)
    have hc11_x : x ⟨11, by decide⟩ c11 = 1 := by
      cases h.binary ⟨11, by decide⟩ c11 with | inl h0 => omega | inr h1 => exact h1
    have hc11_ne_c62 : c11 ≠ c62 := by
      intro heq; subst heq; omega
    have hc11_bpos : 0 < bCount c11 := hactA_cluster_cross ⟨11, by decide⟩ c11 (by decide) hc11_x
    have htwo := sumFin_two_elem_le (f := mixedA)
      (fun c => by
        dsimp [mixedA]; by_cases hbc : 0 < bCount c
        · simp only [hbc, ite_true]; exact hnn_a c
        · simp only [hbc, ite_false]; exact Int.le_refl 0)
      hc11_ne_c62
    rw [hmixed_eq6] at htwo
    dsimp [mixedA] at htwo
    simp only [hc11_bpos, hc62_bpos, ite_true] at htwo
    have ha62 : aCount c62 = 5 := by have := hsum_ab c62; omega
    have ha11_le1 : aCount c11 ≤ 1 := by omega
    have hb11_ge6 : 6 ≤ bCount c11 := by have := hsum_ab c11; omega
    have hx18_not_c11 : x ⟨18, by decide⟩ c11 = 0 := by
      cases h.binary ⟨18, by decide⟩ c11 with
      | inl h0 => exact h0
      | inr h1 =>
        have heq := sumFin_binary_unique_one (h.binary ⟨18, by decide⟩) (h.assign ⟨18, by decide⟩) h1 hx18_c62
        exact False.elim (hc11_ne_c62 heq)
    have hc11_B_sub : ∀ v : Fin 175, (if inA v = true then (0 : Int) else x v c11) ≤
        (if (isV11BNeighborNat v.val && !(v.val == 18)) = true then (1 : Int) else 0) := by
      intro v
      cases hvA : inA v
      · simp only [Bool.false_eq_true, ite_false]
        cases h.binary v c11 with
        | inl h0 =>
          rw [h0]; cases (isV11BNeighborNat v.val && !(v.val == 18)) <;> decide
        | inr h1 =>
          have hne18 : v.val ≠ 18 := by
            intro h18
            have hv18 : v = ⟨18, by decide⟩ := Fin.ext h18
            rw [hv18] at h1; omega
          have hne11 : (⟨11, by decide⟩ : Fin 175) ≠ v := by
            intro heq; subst heq; have : inA ⟨11, by decide⟩ = true := by decide
            rw [this] at hvA; cases hvA
          have hlt := co_clustered_weightInt_lt_U h ht hne11 hc11_x h1
          have hnb := v11_cross_lt_U_forces_neighbor v hvA hlt
          have hb18 : (v.val == 18) = false := nat_beq_false hne18
          rw [h1, hnb, hb18]; decide
      · simp only [ite_true]; cases (isV11BNeighborNat v.val && !(v.val == 18)) <;> decide
    have hb11_le5 : bCount c11 ≤ 5 := by
      dsimp [bCount]
      rw [← v11_b_neighbors_no18_size_eq_5]
      exact sumFin_le_sumFin hc11_B_sub
    omega
  have hb62_eq1 : bCount c62 = 1 := by omega
  have ha62_eq6 : aCount c62 = 6 := by have := hsum_ab c62; omega
  have hc62_A_sub : ∀ v : Fin 175, (if inA v = true then x v c62 else 0) ≤
      (if isActiveA v = true then (1 : Int) else 0) := by
    intro v
    cases hvA : inA v
    · simp only [Bool.false_eq_true, ite_false]; cases isActiveA v <;> decide
    · simp only [ite_true]
      cases h.binary v c62 with
      | inl h0 => rw [h0]; cases isActiveA v <;> decide
      | inr h1 =>
        have hva := hcross_in_actA c62 hc62_bpos v hvA h1
        rw [h1, hva]; decide
  have hc62_A_eq : ∀ v : Fin 175, (if inA v = true then x v c62 else 0) =
      (if isActiveA v = true then (1 : Int) else 0) := by
    apply sumFin_le_of_eq_imp_all_eq hc62_A_sub
    rw [activeA_size_eq_6]; exact ha62_eq6
  have hx11_c62 : x ⟨11, by decide⟩ c62 = 1 := by
    have h11 := hc62_A_eq ⟨11, by decide⟩
    have h11A : inA ⟨11, by decide⟩ = true := by decide
    have h11act : isActiveA ⟨11, by decide⟩ = true := by decide
    simp only [h11A, h11act, ite_true] at h11; exact h11
  have hx20_not_c62 : x ⟨20, by decide⟩ c62 = 0 := by
    cases h.binary ⟨20, by decide⟩ c62 with
    | inl h0 => exact h0
    | inr h1 =>
      have hlt := co_clustered_weightInt_lt_U h ht (by decide) hx11_c62 h1
      have hge : U_INT ≤ weightInt ⟨11, by decide⟩ ⟨20, by decide⟩ := by decide
      omega
  have hc62_B_sub18 : ∀ v : Fin 175, (if inA v = true then (0 : Int) else x v c62) ≤
      (if v = ⟨18, by decide⟩ then (1 : Int) else 0) := by
    intro v
    cases hvA : inA v
    · simp only [Bool.false_eq_true, ite_false]
      cases h.binary v c62 with
      | inl h0 =>
        rw [h0]
        by_cases h18 : v = ⟨18, by decide⟩
        · simp only [h18, ite_true]; decide
        · simp only [h18, ite_false]; decide
      | inr h1 =>
        have hne : (⟨62, by decide⟩ : Fin 175) ≠ v := by
          intro heq; subst heq; have : inA ⟨62, by decide⟩ = true := by decide
          rw [this] at hvA; cases hvA
        have hlt := co_clustered_weightInt_lt_U h ht hne hc62_x h1
        cases v62_cross_lt_U_forces_18_or_20 v hvA hlt with
        | inl h18 =>
          have hv18 : v = ⟨18, by decide⟩ := Fin.ext h18
          rw [h1, hv18]; decide
        | inr h20 =>
          have hv20 : v = ⟨20, by decide⟩ := Fin.ext h20
          rw [hv20] at h1; omega
    · simp only [ite_true]
      by_cases h18 : v = ⟨18, by decide⟩
      · simp only [h18, ite_true]; decide
      · simp only [h18, ite_false]; decide
  have hc62_B_eq18 : ∀ v : Fin 175, (if inA v = true then (0 : Int) else x v c62) =
      (if v = ⟨18, by decide⟩ then (1 : Int) else 0) := by
    apply sumFin_le_of_eq_imp_all_eq hc62_B_sub18
    rw [sumFin_single_eq_one]; exact hb62_eq1
  refine ⟨c62, ?_⟩
  intro v
  have hA := hc62_A_eq v
  have hB := hc62_B_eq18 v
  cases hvA : inA v
  · simp only [hvA, Bool.false_eq_true, ite_false] at hA hB
    have hvNotAct : isActiveA v = false := by
      cases hact : isActiveA v
      · rfl
      · have := activeA_subset_A v hact; rw [hvA] at this; cases this
    unfold isForcedK isForcedKNat
    change x v c62 = (if (isActiveA v || (v.val == 18)) = true then 1 else 0)
    rw [hvNotAct, Bool.false_or, hB]
    by_cases h18 : v = ⟨18, by decide⟩
    · subst h18; rfl
    · have h18v : v.val ≠ 18 := fun he => h18 (Fin.ext he)
      simp only [h18, nat_beq_false h18v, Bool.false_eq_true, ite_false]
  · simp only [hvA, ite_true] at hA hB
    have hne18 : v.val ≠ 18 := by
      intro h18
      have hv18 : v = ⟨18, by decide⟩ := Fin.ext h18
      subst hv18
      have : inA ⟨18, by decide⟩ = false := by decide
      rw [this] at hvA; cases hvA
    unfold isForcedK isForcedKNat
    change x v c62 = (if (isActiveA v || (v.val == 18)) = true then 1 else 0)
    rw [nat_beq_false hne18, Bool.or_false, hA]

theorem kauru_forbidding_K_lower_bound (x : Fin 175 → Fin 25 → Int) (t : Q)
    (h : ValidFeasible x t)
    (hnoK : ¬ ∃ c : Fin 25, ∀ v : Fin 175, x v c = (if isForcedK v = true then 1 else 0)) :
    Q.le Q.U_forced t := by
  cases Q.le_or_lt Q.U_forced t with
  | inl hle => exact hle
  | inr hlt => exact False.elim (hnoK (kauru_forced_cluster_below_U x t h hlt))

theorem kauru_separating_11_18_lower_bound (x : Fin 175 → Fin 25 → Int) (t : Q)
    (h : ValidFeasible x t)
    (hsep : ∀ c : Fin 25, ¬ (x ⟨11, by decide⟩ c = 1 ∧ x ⟨18, by decide⟩ c = 1)) :
    Q.le Q.U_forced t := by
  apply kauru_forbidding_K_lower_bound x t h
  intro ⟨c, hc⟩
  have h11 : x ⟨11, by decide⟩ c = 1 := by
    have := hc ⟨11, by decide⟩
    have hk : isForcedK ⟨11, by decide⟩ = true := by decide
    simp only [hk, ite_true] at this; exact this
  have h18 : x ⟨18, by decide⟩ c = 1 := by
    have := hc ⟨18, by decide⟩
    have hk : isForcedK ⟨18, by decide⟩ = true := by decide
    simp only [hk, ite_true] at this; exact this
  exact hsep c ⟨h11, h18⟩

/-! ### Sharpness Witness: Official Solution 1 with Vertices 11 and 54 Swapped -/

def swap11_54ClusterNat (v : Nat) : Nat :=
  if v == 11 then sol1ClusterNat 54
  else if v == 54 then sol1ClusterNat 11
  else sol1ClusterNat v

theorem swap11_54ClusterNat_lt (v : Nat) : swap11_54ClusterNat v < 25 := by
  unfold swap11_54ClusterNat sol1ClusterNat
  by_cases h11 : (v == 11) = true
  · simp only [h11, ite_true]; exact Nat.mod_lt _ (by decide)
  · simp only [h11]
    by_cases h54 : (v == 54) = true
    · simp only [h54, ite_true]; exact Nat.mod_lt _ (by decide)
    · simp only [h54]; exact Nat.mod_lt _ (by decide)

def swap11_54Cluster (v : Fin 175) : Fin 25 :=
  ⟨swap11_54ClusterNat v.val, swap11_54ClusterNat_lt v.val⟩

def swap11_54X (v : Fin 175) (c : Fin 25) : Int :=
  if c = swap11_54Cluster v then 1 else 0

def checkSwap11_54Cap : Bool :=
  checkInterval 5 0 25 (fun c =>
    decide (sumInterval 8 0 175 (fun v => if c == swap11_54ClusterNat v then 1 else 0) ≤ 7))

theorem swap11_54_cap_checked : checkSwap11_54Cap = true := by
  decide

def checkSwap11_54Pair (u v : Nat) : Bool :=
  if swap11_54ClusterNat u == swap11_54ClusterNat v then Nat.ble (weightIntNat u v) U_INT else true

def checkSwap11_54Pairs : Bool :=
  checkInterval 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSwap11_54Pair u v))

theorem swap11_54_pairs_checked : checkSwap11_54Pairs = true := by
  decide

theorem kauru_swap11_54_feasible : ValidFeasible swap11_54X Q.U_forced where
  t_nonneg := by unfold Q.le Q.zero Q.U_forced; decide
  binary := by
    intro v c
    unfold swap11_54X
    by_cases h : c = swap11_54Cluster v
    · right; simp only [h, ite_true]
    · left; simp only [h, ite_false]
  assign := by
    intro v
    exact sumFin_single_eq_one (swap11_54Cluster v)
  cap := by
    intro c
    have hchk := checkInterval_sound 5 0 25 _ (by decide) swap11_54_cap_checked c.val (Nat.zero_le _) c.isLt
    have hle : sumInterval 8 0 175 (fun v => if c.val == swap11_54ClusterNat v then (1 : Int) else 0) ≤ 7 :=
      of_decide_eq_true hchk
    have heq : sumFin 175 (fun v => swap11_54X v c) =
        sumInterval 8 0 175 (fun v => if c.val == swap11_54ClusterNat v then (1 : Int) else 0) := by
      apply sumFin_eq_sumInterval8 175 (by decide)
      intro k hk
      unfold swap11_54X swap11_54Cluster
      by_cases h : c.val = swap11_54ClusterNat k
      · have hc : c = ⟨swap11_54ClusterNat k, swap11_54ClusterNat_lt k⟩ := Fin.ext h
        rw [hc]; simp only [ite_true, nat_beq_true rfl]
      · have hc : c ≠ ⟨swap11_54ClusterNat k, swap11_54ClusterNat_lt k⟩ := fun he => h (congrArg Fin.val he)
        have hb : (c.val == swap11_54ClusterNat k) = false := nat_beq_false h
        simp only [hc, hb, Bool.false_eq_true, ite_false]
    rw [heq]; exact hle
  pair_bound := by
    intro u v c huv
    have htn : Q.le Q.zero Q.U_forced := by unfold Q.le Q.zero Q.U_forced; decide
    by_cases hu : c = swap11_54Cluster u
    · have hxu : swap11_54X u c = 1 := by unfold swap11_54X; simp only [hu, ite_true]
      by_cases hv : c = swap11_54Cluster v
      · have hxv : swap11_54X v c = 1 := by unfold swap11_54X; simp only [hv, ite_true]
        rw [hxu, hxv]
        have hsame : swap11_54ClusterNat u.val = swap11_54ClusterNat v.val := congrArg Fin.val (hu.symm.trans hv)
        have h1 : checkInterval 8 (u.val + 1) 175 (fun v => checkSwap11_54Pair u.val v) = true :=
          checkInterval_sound 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSwap11_54Pair u v))
            (by decide) swap11_54_pairs_checked u.val (Nat.zero_le _) u.isLt
        have hchk : checkSwap11_54Pair u.val v.val = true :=
          checkInterval_sound 8 (u.val + 1) 175 (fun v => checkSwap11_54Pair u.val v)
            (sub_175_le_256 u.val) h1 v.val huv v.isLt
        unfold checkSwap11_54Pair at hchk
        have hsameb : (swap11_54ClusterNat u.val == swap11_54ClusterNat v.val) = true := nat_beq_true hsame
        simp only [hsameb, ite_true] at hchk
        have hwle : weightInt u v ≤ U_INT := Nat.ble_eq.mp hchk
        exact Q.pair_row_of_two (weightInt u v) Q.U_forced (Q.le_U_forced_of_le_u (weightInt u v) hwle)
      · have hxv : swap11_54X v c = 0 := by unfold swap11_54X; simp only [hv, ite_false]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (1 + 0) Q.U_forced (by decide) htn
    · have hxu : swap11_54X u c = 0 := by unfold swap11_54X; simp only [hu, ite_false]
      by_cases hv : c = swap11_54Cluster v
      · have hxv : swap11_54X v c = 1 := by unfold swap11_54X; simp only [hv, ite_true]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (0 + 1) Q.U_forced (by decide) htn
      · have hxv : swap11_54X v c = 0 := by unfold swap11_54X; simp only [hv, ite_false]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (0 + 0) Q.U_forced (by decide) htn

theorem kauru_swap11_54_separates_11_18 :
    ∀ c : Fin 25, ¬ (swap11_54X ⟨11, by decide⟩ c = 1 ∧ swap11_54X ⟨18, by decide⟩ c = 1) := by
  intro c ⟨h11, h18⟩
  have hc11 : c = swap11_54Cluster ⟨11, by decide⟩ := by
    unfold swap11_54X at h11
    by_cases h : c = swap11_54Cluster ⟨11, by decide⟩
    · exact h
    · simp only [h, ite_false] at h11; omega
  have hc18 : c = swap11_54Cluster ⟨18, by decide⟩ := by
    unfold swap11_54X at h18
    by_cases h : c = swap11_54Cluster ⟨18, by decide⟩
    · exact h
    · simp only [h, ite_false] at h18; omega
  have hval : (swap11_54Cluster ⟨11, by decide⟩).val = (swap11_54Cluster ⟨18, by decide⟩).val :=
    congrArg Fin.val (hc11.symm.trans hc18)
  have hne : (swap11_54Cluster ⟨11, by decide⟩).val ≠ (swap11_54Cluster ⟨18, by decide⟩).val := by decide
  exact hne hval

theorem kauru_swap11_54_forbids_K :
    ¬ ∃ c : Fin 25, ∀ v : Fin 175, swap11_54X v c = (if isForcedK v = true then 1 else 0) := by
  intro ⟨c, hc⟩
  have h11 : swap11_54X ⟨11, by decide⟩ c = 1 := by
    have := hc ⟨11, by decide⟩
    have hk : isForcedK ⟨11, by decide⟩ = true := by decide
    simp only [hk, ite_true] at this; exact this
  have h18 : swap11_54X ⟨18, by decide⟩ c = 1 := by
    have := hc ⟨18, by decide⟩
    have hk : isForcedK ⟨18, by decide⟩ = true := by decide
    simp only [hk, ite_true] at this; exact this
  exact kauru_swap11_54_separates_11_18 c ⟨h11, h18⟩

theorem kauru_swap11_54_tight_witness :
    swap11_54X ⟨18, by decide⟩ ⟨10, by decide⟩ = 1 ∧
    swap11_54X ⟨54, by decide⟩ ⟨10, by decide⟩ = 1 ∧
    Q.eqv (weightQ ⟨18, by decide⟩ ⟨54, by decide⟩) Q.U_forced := by
  unfold swap11_54X weightQ Q.eqv Q.ofScaled9 Q.U_forced SCALE
  decide

theorem kauru_sharp_forced_cluster_optimality :
    (∀ (x : Fin 175 → Fin 25 → Int) (t : Q), ValidFeasible x t → Q.lt t Q.U_forced →
      ∃ c : Fin 25, ∀ v : Fin 175, x v c = (if isForcedK v = true then 1 else 0)) ∧
    (∀ (x : Fin 175 → Fin 25 → Int) (t : Q), ValidFeasible x t →
      (∀ c : Fin 25, ¬ (x ⟨11, by decide⟩ c = 1 ∧ x ⟨18, by decide⟩ c = 1)) → Q.le Q.U_forced t) ∧
    (ValidFeasible swap11_54X Q.U_forced ∧
      (∀ c : Fin 25, ¬ (swap11_54X ⟨11, by decide⟩ c = 1 ∧ swap11_54X ⟨18, by decide⟩ c = 1))) :=
  ⟨kauru_forced_cluster_below_U, kauru_separating_11_18_lower_bound,
   ⟨kauru_swap11_54_feasible, kauru_swap11_54_separates_11_18⟩⟩

/-! ## 10. Exact Parametric Optimization (`OPT(d) = min(d, U)` for `d ≥ 13925761687/10000000`) -/

def S2_INT : Nat := 1392576168700
def Q.S2_sol1 : Q := ⟨13925761687, 10000000, by decide⟩

def Q.min (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then a else b

theorem Q.le_trans {a b c : Q} (h1 : Q.le a b) (h2 : Q.le b c) : Q.le a c := by
  unfold Q.le at h1 h2 ⊢
  have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hc : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have he1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have he2 : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
  have he3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  have m3 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right m3 hb

theorem Q.min_le_left (a b : Q) : Q.le (Q.min a b) a := by
  unfold Q.min Q.le
  by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  · simp only [h, ite_true]; exact Int.le_refl _
  · simp only [h, ite_false]; omega

theorem Q.min_le_right (a b : Q) : Q.le (Q.min a b) b := by
  unfold Q.min Q.le
  by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact Int.le_refl _

theorem Q.pair_row_forces_le_Q (q t : Q)
    (h : Q.le (Q.sub (Q.mulInt q (1 + 1)) t) q) : Q.le q t := by
  unfold Q.le Q.sub Q.mulInt at h
  unfold Q.le
  dsimp at h ⊢
  have hqd : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
  have h2 : q.num * 2 * (t.den : Int) = q.num * (t.den : Int) + q.num * (t.den : Int) := by
    have : q.num * 2 = q.num + q.num := by omega
    rw [this, Int.add_mul]
  have hr : q.num * ((q.den : Int) * (t.den : Int)) = (q.num * (t.den : Int)) * (q.den : Int) := by ac_rfl
  rw [h2, hr] at h
  have h3 := Int.le_of_mul_le_mul_right h hqd
  omega

theorem Q.pair_row_of_le_one_Q (q : Q) (k : Int) (t : Q)
    (hq : Q.le Q.zero q) (hk : k ≤ 1) (ht : Q.le Q.zero t) :
    Q.le (Q.sub (Q.mulInt q k) t) q := by
  unfold Q.le Q.zero at hq ht
  unfold Q.le Q.sub Q.mulInt
  dsimp at hq ht ⊢
  rw [Int.zero_mul, Int.mul_one] at hq ht
  have h1 : q.num * k ≤ q.num := by
    have := Int.mul_le_mul_of_nonneg_left hk hq
    rwa [Int.mul_one] at this
  have h2 : q.num * k * (t.den : Int) ≤ q.num * (t.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg t.den)
  have h3 : q.num * k * (t.den : Int) - t.num * (q.den : Int) ≤ q.num * (t.den : Int) := by
    have htn : 0 ≤ t.num * (q.den : Int) := Int.mul_nonneg ht (Int.natCast_nonneg q.den)
    omega
  have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg q.den)
  have hr : q.num * ((q.den : Int) * (t.den : Int)) = (q.num * (t.den : Int)) * (q.den : Int) := by ac_rfl
  rw [hr]; exact h4

theorem Q.pair_row_of_two_Q (q t : Q) (hqt : Q.le q t) :
    Q.le (Q.sub (Q.mulInt q (1 + 1)) t) q := by
  unfold Q.le at hqt
  unfold Q.le Q.sub Q.mulInt
  dsimp at hqt ⊢
  have h2 : q.num * 2 * (t.den : Int) = q.num * (t.den : Int) + q.num * (t.den : Int) := by
    have : q.num * 2 = q.num + q.num := by omega
    rw [this, Int.add_mul]
  rw [h2]
  have h3 : q.num * (t.den : Int) + q.num * (t.den : Int) - t.num * (q.den : Int) ≤ q.num * (t.den : Int) := by omega
  have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg q.den)
  have hr : q.num * ((q.den : Int) * (t.den : Int)) = (q.num * (t.den : Int)) * (q.den : Int) := by ac_rfl
  rw [hr]; exact h4

def isCritPair (u v : Fin 175) : Bool :=
  (u.val == 11 && v.val == 18) || (u.val == 18 && v.val == 11)

def weightParamQ (d : Q) (u v : Fin 175) : Q :=
  if isCritPair u v = true then d else weightQ u v

structure ValidFeasibleParam (d : Q) (x : Fin 175 → Fin 25 → Int) (t : Q) : Prop where
  t_nonneg : Q.le Q.zero t
  binary : ∀ (v : Fin 175) (c : Fin 25), x v c = 0 ∨ x v c = 1
  assign : ∀ (v : Fin 175), sumFin 25 (fun c => x v c) = 1
  cap : ∀ (c : Fin 25), sumFin 175 (fun v => x v c) ≤ 7
  pair_bound : ∀ (u v : Fin 175) (c : Fin 25), u.val < v.val →
    Q.le (Q.sub (Q.mulInt (weightParamQ d u v) (x u c + x v c)) t) (weightParamQ d u v)

def checkSol1NonCritPair (u v : Nat) : Bool :=
  if (u == 11 && v == 18) || (u == 18 && v == 11) then true
  else if sol1ClusterNat u == sol1ClusterNat v then Nat.ble (weightIntNat u v) S2_INT
  else true

def checkSol1NonCritPairs : Bool :=
  checkInterval 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSol1NonCritPair u v))

theorem sol1_noncrit_pairs_checked : checkSol1NonCritPairs = true := by
  decide

theorem Q.le_S2_sol1_of_le_s2 (d : Nat) (h : d ≤ S2_INT) :
    Q.le (Q.ofScaled9 d) Q.S2_sol1 := by
  unfold S2_INT at h
  unfold Q.le Q.ofScaled9 Q.S2_sol1 SCALE
  dsimp
  have h1 : (d : Int) ≤ (1392576168700 : Int) := Int.ofNat_le.mpr h
  have h2 : (d : Int) * 10000000 ≤ (1392576168700 : Int) * 10000000 :=
    Int.mul_le_mul_of_nonneg_right h1 (by decide)
  have h3 : (1392576168700 : Int) * 10000000 = (13925761687 : Int) * 1000000000 := by decide
  rw [h3] at h2; exact h2

theorem kauru_sol1_second_max_witness :
    sol1X ⟨1, by decide⟩ ⟨15, by decide⟩ = 1 ∧
    sol1X ⟨146, by decide⟩ ⟨15, by decide⟩ = 1 ∧
    Q.eqv (weightQ ⟨1, by decide⟩ ⟨146, by decide⟩) Q.S2_sol1 := by
  unfold sol1X weightQ Q.eqv Q.ofScaled9 Q.S2_sol1 SCALE
  decide

theorem kauru_parametric_lower_bound (d : Q) (x : Fin 175 → Fin 25 → Int) (t : Q)
    (h : ValidFeasibleParam d x t) : Q.le (Q.min d Q.U_forced) t := by
  have hnn_x : ∀ v c, 0 ≤ x v c := by
    intro v c; cases h.binary v c with | inl h0 => omega | inr h1 => omega
  have h11_sum := h.assign ⟨11, by decide⟩
  have ⟨c11, hc11_pos⟩ := sumFin_exists_pos_of_pos (fun c => hnn_x ⟨11, by decide⟩ c) (by omega)
  have hc11_x : x ⟨11, by decide⟩ c11 = 1 := by
    cases h.binary ⟨11, by decide⟩ c11 with | inl h0 => omega | inr h1 => exact h1
  cases h.binary ⟨18, by decide⟩ c11 with
  | inr hc18_x =>
    have hp := h.pair_bound ⟨11, by decide⟩ ⟨18, by decide⟩ c11 (by decide)
    have hcrit : weightParamQ d ⟨11, by decide⟩ ⟨18, by decide⟩ = d := by
      unfold weightParamQ isCritPair; rfl
    rw [hcrit, hc11_x, hc18_x] at hp
    have hdt := Q.pair_row_forces_le_Q d t hp
    exact Q.le_trans (Q.min_le_left d Q.U_forced) hdt
  | inl hc18_0 =>
    have hsep : ∀ c : Fin 25, ¬ (x ⟨11, by decide⟩ c = 1 ∧ x ⟨18, by decide⟩ c = 1) := by
      intro c ⟨h11c, h18c⟩
      have heq := sumFin_binary_unique_one (h.binary ⟨11, by decide⟩) h11_sum h11c hc11_x
      rw [heq] at h18c; omega
    have horig : ValidFeasible x t := {
      t_nonneg := h.t_nonneg
      binary := h.binary
      assign := h.assign
      cap := h.cap
      pair_bound := by
        intro u v c huv
        cases hcp : isCritPair u v
        · have hp := h.pair_bound u v c huv
          unfold weightParamQ at hp
          simp only [hcp, Bool.false_eq_true, ite_false] at hp
          exact hp
        · have hle1 : x u c + x v c ≤ 1 := by
            unfold isCritPair at hcp
            have huv_cases : (u = ⟨11, by decide⟩ ∧ v = ⟨18, by decide⟩) ∨
                (u = ⟨18, by decide⟩ ∧ v = ⟨11, by decide⟩) := by
              cases Bool.or_eq_true_iff.mp hcp with
              | inl h1 =>
                have hp1 := Bool.and_eq_true_iff.mp h1
                exact Or.inl ⟨Fin.ext (nat_eq_of_beq hp1.1), Fin.ext (nat_eq_of_beq hp1.2)⟩
              | inr h2 =>
                have hp2 := Bool.and_eq_true_iff.mp h2
                exact Or.inr ⟨Fin.ext (nat_eq_of_beq hp2.1), Fin.ext (nat_eq_of_beq hp2.2)⟩
            cases h.binary u c with
            | inl hu0 => cases h.binary v c with | inl hv0 => omega | inr hv1 => omega
            | inr hu1 =>
              cases h.binary v c with
              | inl hv0 => omega
              | inr hv1 =>
                cases huv_cases with
                | inl h1 => rw [h1.1] at hu1; rw [h1.2] at hv1; exact False.elim (hsep c ⟨hu1, hv1⟩)
                | inr h2 => rw [h2.1] at hu1; rw [h2.2] at hv1; exact False.elim (hsep c ⟨hv1, hu1⟩)
          exact Q.pair_row_of_le_one (weightInt u v) (x u c + x v c) t hle1 h.t_nonneg
    }
    have hUt := kauru_separating_11_18_lower_bound x t horig hsep
    exact Q.le_trans (Q.min_le_right d Q.U_forced) hUt

theorem kauru_parametric_sol1_feasible (d : Q) (hd : Q.le Q.S2_sol1 d) :
    ValidFeasibleParam d sol1X d := by
  have hd_nn : Q.le Q.zero d := Q.le_trans (by unfold Q.le Q.zero Q.S2_sol1; decide) hd
  refine {
    t_nonneg := hd_nn
    binary := kauru_upper_bound_witness.binary
    assign := kauru_upper_bound_witness.assign
    cap := kauru_upper_bound_witness.cap
    pair_bound := ?_
  }
  intro u v c huv
  cases hcp : isCritPair u v
  · unfold weightParamQ
    simp only [hcp, Bool.false_eq_true, ite_false]
    by_cases hu : c = sol1Cluster u
    · have hxu : sol1X u c = 1 := by unfold sol1X; simp only [hu, ite_true]
      by_cases hv : c = sol1Cluster v
      · have hxv : sol1X v c = 1 := by unfold sol1X; simp only [hv, ite_true]
        rw [hxu, hxv]
        have hsame : sol1ClusterNat u.val = sol1ClusterNat v.val := congrArg Fin.val (hu.symm.trans hv)
        have h1 : checkInterval 8 (u.val + 1) 175 (fun v => checkSol1NonCritPair u.val v) = true :=
          checkInterval_sound 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSol1NonCritPair u v))
            (by decide) sol1_noncrit_pairs_checked u.val (Nat.zero_le _) u.isLt
        have hchk : checkSol1NonCritPair u.val v.val = true :=
          checkInterval_sound 8 (u.val + 1) 175 (fun v => checkSol1NonCritPair u.val v)
            (sub_175_le_256 u.val) h1 v.val huv v.isLt
        unfold checkSol1NonCritPair at hchk
        have hcp' : ((u.val == 11 && v.val == 18) || (u.val == 18 && v.val == 11)) = false := hcp
        have hsameb : (sol1ClusterNat u.val == sol1ClusterNat v.val) = true := nat_beq_true hsame
        simp only [hcp', Bool.false_eq_true, ite_false, hsameb, ite_true] at hchk
        have hwle : weightInt u v ≤ S2_INT := Nat.ble_eq.mp hchk
        exact Q.pair_row_of_two (weightInt u v) d (Q.le_trans (Q.le_S2_sol1_of_le_s2 (weightInt u v) hwle) hd)
      · have hxv : sol1X v c = 0 := by unfold sol1X; simp only [hv, ite_false]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (1 + 0) d (by decide) hd_nn
    · have hxu : sol1X u c = 0 := by unfold sol1X; simp only [hu, ite_false]
      by_cases hv : c = sol1Cluster v
      · have hxv : sol1X v c = 1 := by unfold sol1X; simp only [hv, ite_true]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (0 + 1) d (by decide) hd_nn
      · have hxv : sol1X v c = 0 := by unfold sol1X; simp only [hv, ite_false]
        rw [hxu, hxv]
        exact Q.pair_row_of_le_one (weightInt u v) (0 + 0) d (by decide) hd_nn
  · unfold weightParamQ
    simp only [hcp, ite_true]
    cases kauru_upper_bound_witness.binary u c with
    | inl hu0 =>
      cases kauru_upper_bound_witness.binary v c with
      | inl hv0 => rw [hu0, hv0]; exact Q.pair_row_of_le_one_Q d (0 + 0) d hd_nn (by decide) hd_nn
      | inr hv1 => rw [hu0, hv1]; exact Q.pair_row_of_le_one_Q d (0 + 1) d hd_nn (by decide) hd_nn
    | inr hu1 =>
      cases kauru_upper_bound_witness.binary v c with
      | inl hv0 => rw [hu1, hv0]; exact Q.pair_row_of_le_one_Q d (1 + 0) d hd_nn (by decide) hd_nn
      | inr hv1 => rw [hu1, hv1]; exact Q.pair_row_of_two_Q d d (by unfold Q.le; exact Int.le_refl _)

theorem kauru_parametric_swap_feasible (d : Q) (hd_nn : Q.le Q.zero d) :
    ValidFeasibleParam d swap11_54X Q.U_forced := by
  have hU_nn : Q.le Q.zero Q.U_forced := by unfold Q.le Q.zero Q.U_forced; decide
  refine {
    t_nonneg := hU_nn
    binary := kauru_swap11_54_feasible.binary
    assign := kauru_swap11_54_feasible.assign
    cap := kauru_swap11_54_feasible.cap
    pair_bound := ?_
  }
  intro u v c huv
  cases hcp : isCritPair u v
  · unfold weightParamQ
    simp only [hcp, Bool.false_eq_true, ite_false]
    exact kauru_swap11_54_feasible.pair_bound u v c huv
  · unfold weightParamQ
    simp only [hcp, ite_true]
    have hle1 : swap11_54X u c + swap11_54X v c ≤ 1 := by
      unfold isCritPair at hcp
      have huv_cases : (u = ⟨11, by decide⟩ ∧ v = ⟨18, by decide⟩) ∨
          (u = ⟨18, by decide⟩ ∧ v = ⟨11, by decide⟩) := by
        cases Bool.or_eq_true_iff.mp hcp with
        | inl h1 =>
          have hp1 := Bool.and_eq_true_iff.mp h1
          exact Or.inl ⟨Fin.ext (nat_eq_of_beq hp1.1), Fin.ext (nat_eq_of_beq hp1.2)⟩
        | inr h2 =>
          have hp2 := Bool.and_eq_true_iff.mp h2
          exact Or.inr ⟨Fin.ext (nat_eq_of_beq hp2.1), Fin.ext (nat_eq_of_beq hp2.2)⟩
      cases kauru_swap11_54_feasible.binary u c with
      | inl hu0 => cases kauru_swap11_54_feasible.binary v c with | inl hv0 => omega | inr hv1 => omega
      | inr hu1 =>
        cases kauru_swap11_54_feasible.binary v c with
        | inl hv0 => omega
        | inr hv1 =>
          cases huv_cases with
          | inl h1 =>
            rw [h1.1] at hu1; rw [h1.2] at hv1
            exact False.elim (kauru_swap11_54_separates_11_18 c ⟨hu1, hv1⟩)
          | inr h2 =>
            rw [h2.1] at hu1; rw [h2.2] at hv1
            exact False.elim (kauru_swap11_54_separates_11_18 c ⟨hv1, hu1⟩)
    exact Q.pair_row_of_le_one_Q d (swap11_54X u c + swap11_54X v c) Q.U_forced hd_nn hle1 hU_nn

theorem kauru_parametric_exact_optimality (d : Q) (hd : Q.le Q.S2_sol1 d) :
    (∀ (x : Fin 175 → Fin 25 → Int) (t : Q), ValidFeasibleParam d x t → Q.le (Q.min d Q.U_forced) t) ∧
    (∃ x : Fin 175 → Fin 25 → Int, ValidFeasibleParam d x (Q.min d Q.U_forced)) := by
  refine ⟨kauru_parametric_lower_bound d, ?_⟩
  unfold Q.min
  by_cases hle : d.num * (Q.U_forced.den : Int) ≤ Q.U_forced.num * (d.den : Int)
  · simp only [hle, ite_true]
    exact ⟨sol1X, kauru_parametric_sol1_feasible d hd⟩
  · simp only [hle, ite_false]
    have hd_nn : Q.le Q.zero d := Q.le_trans (by unfold Q.le Q.zero Q.S2_sol1; decide) hd
    exact ⟨swap11_54X, kauru_parametric_swap_feasible d hd_nn⟩

/-! ## 11. Exact Global Optimality of Explicit Absolute-Slack Relaxation (`T(1 - 2e) - h`) -/

def Q.one : Q := ⟨1, 1, by decide⟩
def Q.ofInt (k : Int) : Q := ⟨k, 1, by decide⟩
def Q.add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sumFinQ (n : Nat) (f : Fin n → Q) : Q :=
  match n with
  | 0 => Q.zero
  | k + 1 => Q.add (sumFinQ k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)

theorem Q.le_refl (a : Q) : Q.le a a := Int.le_refl _

theorem Q.eqv_symm {a b : Q} (h : Q.eqv a b) : Q.eqv b a := h.symm

theorem Q.le_of_eqv {a b : Q} (h : Q.eqv a b) : Q.le a b := by
  unfold Q.eqv at h; unfold Q.le; omega

theorem Q.eqv_trans {a b c : Q} (h1 : Q.eqv a b) (h2 : Q.eqv b c) : Q.eqv a c := by
  have l1 := Q.le_trans (Q.le_of_eqv h1) (Q.le_of_eqv h2)
  have l2 := Q.le_trans (Q.le_of_eqv (Q.eqv_symm h2)) (Q.le_of_eqv (Q.eqv_symm h1))
  unfold Q.le at l1 l2; unfold Q.eqv; omega

theorem Q.add_le_add {a b c d : Q} (h1 : Q.le a b) (h2 : Q.le c d) :
    Q.le (Q.add a c) (Q.add b d) := by
  unfold Q.le at h1 h2
  unfold Q.le Q.add; dsimp
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg d.den))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den))
  rw [Int.add_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem Q.add_eqv_add {a b c d : Q} (h1 : Q.eqv a b) (h2 : Q.eqv c d) :
    Q.eqv (Q.add a c) (Q.add b d) := by
  have l1 := Q.add_le_add (Q.le_of_eqv h1) (Q.le_of_eqv h2)
  have l2 := Q.add_le_add (Q.le_of_eqv (Q.eqv_symm h1)) (Q.le_of_eqv (Q.eqv_symm h2))
  unfold Q.le at l1 l2; unfold Q.eqv; omega

theorem sumFinQ_le_sumFinQ {n : Nat} {f g : Fin n → Q} (h : ∀ i, Q.le (f i) (g i)) :
    Q.le (sumFinQ n f) (sumFinQ n g) := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ k ih =>
    simp only [sumFinQ]
    exact Q.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinQ_eqv_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, Q.eqv (f i) (g i)) :
    Q.eqv (sumFinQ n f) (sumFinQ n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinQ]
    exact Q.add_eqv_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinQ_ofInt_eqv (n : Nat) (f : Fin n → Int) :
    Q.eqv (sumFinQ n (fun i => Q.ofInt (f i))) (Q.ofInt (sumFin n f)) := by
  induction n with
  | zero => unfold sumFinQ sumFin Q.eqv Q.zero Q.ofInt; rfl
  | succ k ih =>
    simp only [sumFinQ, sumFin]
    have ih' := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold Q.eqv Q.ofInt at ih'
    unfold Q.eqv Q.add Q.ofInt; dsimp at ih' ⊢
    simp only [Int.mul_one] at ih' ⊢
    rw [Int.add_mul, ih']

theorem sumFinQ_add_eqv (n : Nat) (f g : Fin n → Q) :
    Q.eqv (sumFinQ n (fun i => Q.add (f i) (g i))) (Q.add (sumFinQ n f) (sumFinQ n g)) := by
  induction n with
  | zero => unfold sumFinQ Q.eqv Q.add Q.zero; decide
  | succ k ih =>
    simp only [sumFinQ]
    let sf := sumFinQ k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := sumFinQ k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sfg := sumFinQ k (fun i => Q.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
    let fl := f ⟨k, Nat.lt_succ_self k⟩
    let gl := g ⟨k, Nat.lt_succ_self k⟩
    have ih' : Q.eqv sfg (Q.add sf sg) :=
      ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hstep : Q.eqv (Q.add sfg (Q.add fl gl)) (Q.add (Q.add sf sg) (Q.add fl gl)) :=
      Q.add_eqv_add ih' rfl
    have hrearr : Q.eqv (Q.add (Q.add sf sg) (Q.add fl gl)) (Q.add (Q.add sf fl) (Q.add sg gl)) := by
      unfold Q.eqv Q.add; dsimp
      simp only [Int.add_mul]
      have e1 : sf.num * (sg.den : Int) * ((fl.den : Int) * (gl.den : Int)) * ((sf.den : Int) * (fl.den : Int) * ((sg.den : Int) * (gl.den : Int))) =
          sf.num * (fl.den : Int) * ((sg.den : Int) * (gl.den : Int)) * ((sf.den : Int) * (sg.den : Int) * ((fl.den : Int) * (gl.den : Int))) := by ac_rfl
      have e2 : sg.num * (sf.den : Int) * ((fl.den : Int) * (gl.den : Int)) * ((sf.den : Int) * (fl.den : Int) * ((sg.den : Int) * (gl.den : Int))) =
          sg.num * (gl.den : Int) * ((sf.den : Int) * (fl.den : Int)) * ((sf.den : Int) * (sg.den : Int) * ((fl.den : Int) * (gl.den : Int))) := by ac_rfl
      have e3 : fl.num * (gl.den : Int) * ((sf.den : Int) * (sg.den : Int)) * ((sf.den : Int) * (fl.den : Int) * ((sg.den : Int) * (gl.den : Int))) =
          fl.num * (sf.den : Int) * ((sg.den : Int) * (gl.den : Int)) * ((sf.den : Int) * (sg.den : Int) * ((fl.den : Int) * (gl.den : Int))) := by ac_rfl
      have e4 : gl.num * (fl.den : Int) * ((sf.den : Int) * (sg.den : Int)) * ((sf.den : Int) * (fl.den : Int) * ((sg.den : Int) * (gl.den : Int))) =
          gl.num * (sg.den : Int) * ((sf.den : Int) * (fl.den : Int)) * ((sf.den : Int) * (sg.den : Int) * ((fl.den : Int) * (gl.den : Int))) := by ac_rfl
      rw [e1, e2, e3, e4]; omega
    exact Q.eqv_trans hstep hrearr

theorem sumFinQ_scale_int_eqv (n : Nat) (f : Fin n → Int) (c : Q) :
    Q.eqv (sumFinQ n (fun i => Q.mulInt c (f i))) (Q.mulInt c (sumFin n f)) := by
  induction n with
  | zero => unfold sumFinQ sumFin Q.eqv Q.zero Q.mulInt; simp
  | succ k ih =>
    simp only [sumFinQ, sumFin]
    let sk := sumFinQ k (fun i => Q.mulInt c (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
    let fk := sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have ih' : Q.eqv sk (Q.mulInt c fk) := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hstep : Q.eqv (Q.add sk (Q.mulInt c (f ⟨k, Nat.lt_succ_self k⟩)))
        (Q.add (Q.mulInt c fk) (Q.mulInt c (f ⟨k, Nat.lt_succ_self k⟩))) :=
      Q.add_eqv_add ih' rfl
    have hcomb : Q.eqv (Q.add (Q.mulInt c fk) (Q.mulInt c (f ⟨k, Nat.lt_succ_self k⟩)))
        (Q.mulInt c (fk + f ⟨k, Nat.lt_succ_self k⟩)) := by
      unfold Q.eqv Q.add Q.mulInt; dsimp
      rw [Int.mul_add, Int.add_mul, Int.add_mul]
      have e1 : c.num * fk * (c.den : Int) * (c.den : Int) = c.num * fk * ((c.den : Int) * (c.den : Int)) := by ac_rfl
      have e2 : c.num * f ⟨k, Nat.lt_succ_self k⟩ * (c.den : Int) * (c.den : Int) =
          c.num * f ⟨k, Nat.lt_succ_self k⟩ * ((c.den : Int) * (c.den : Int)) := by ac_rfl
      rw [e1, e2]
    exact Q.eqv_trans hstep hcomb

theorem sumFinQ_const_eqv (n : Nat) (c : Q) :
    Q.eqv (sumFinQ n (fun _ => c)) (Q.mulInt c (n : Int)) := by
  have h1 : Q.eqv (sumFinQ n (fun _ => c)) (sumFinQ n (fun _ => Q.mulInt c 1)) :=
    sumFinQ_eqv_congr (fun _ => by unfold Q.eqv Q.mulInt; dsimp; rw [Int.mul_one])
  have h2 := sumFinQ_scale_int_eqv n (fun _ => (1 : Int)) c
  rw [sumFin_const, Int.mul_one] at h2
  exact Q.eqv_trans h1 h2

theorem sumFinQ_round_upper (n : Nat) (f : Fin n → Q) (r : Fin n → Int) (e : Q)
    (hlo : ∀ i, Q.le (Q.ofInt (r i)) (Q.add (f i) e)) :
    Q.le (Q.ofInt (sumFin n r)) (Q.add (sumFinQ n f) (Q.mulInt e (n : Int))) :=
  Q.le_trans (Q.le_of_eqv (Q.eqv_symm (sumFinQ_ofInt_eqv n r)))
    (Q.le_trans (sumFinQ_le_sumFinQ hlo)
      (Q.le_trans (Q.le_of_eqv (sumFinQ_add_eqv n f (fun _ => e)))
        (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (sumFinQ_const_eqv n e)))))

theorem sumFinQ_round_lower (n : Nat) (f : Fin n → Q) (r : Fin n → Int) (e : Q)
    (hhi : ∀ i, Q.le (f i) (Q.add (Q.ofInt (r i)) e)) :
    Q.le (sumFinQ n f) (Q.add (Q.ofInt (sumFin n r)) (Q.mulInt e (n : Int))) :=
  Q.le_trans (sumFinQ_le_sumFinQ hhi)
    (Q.le_trans (Q.le_of_eqv (sumFinQ_add_eqv n (fun i => Q.ofInt (r i)) (fun _ => e)))
      (Q.add_le_add (Q.le_of_eqv (sumFinQ_ofInt_eqv n r)) (Q.le_of_eqv (sumFinQ_const_eqv n e))))

theorem sumFinQ_convex_int_eqv (n : Nat) (w : Fin n → Q) (a b : Fin n → Int) (c1 c2 : Q)
    (hw : ∀ i, Q.eqv (w i) (Q.add (Q.mulInt c1 (a i)) (Q.mulInt c2 (b i)))) :
    Q.eqv (sumFinQ n w) (Q.add (Q.mulInt c1 (sumFin n a)) (Q.mulInt c2 (sumFin n b))) :=
  Q.eqv_trans (sumFinQ_eqv_congr hw)
    (Q.eqv_trans (sumFinQ_add_eqv n (fun i => Q.mulInt c1 (a i)) (fun i => Q.mulInt c2 (b i)))
      (Q.add_eqv_add (sumFinQ_scale_int_eqv n a c1) (sumFinQ_scale_int_eqv n b c2)))

theorem fin_exists_of_not_forall_not {n : Nat} {p : Fin n → Prop} [DecidablePred p]
    (h : ¬ ∀ i : Fin n, ¬ p i) : ∃ i : Fin n, p i := by
  induction n with
  | zero =>
    exact False.elim (h (fun i => False.elim (Nat.not_lt_zero i.val i.isLt)))
  | succ k ih =>
    by_cases hlast : p ⟨k, Nat.lt_succ_self k⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    · have hpre : ¬ ∀ i : Fin k, ¬ p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
        intro hall
        apply h
        intro j
        by_cases hj : j.val < k
        · exact hall ⟨j.val, hj⟩
        · have hjv : j.val = k := by have := j.isLt; omega
          have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjv
          rw [hjk]; exact hlast
      have ⟨i, hi⟩ := ih hpre
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

def decFinExists : (n : Nat) → (p : Fin n → Prop) → (∀ i, Decidable (p i)) → Decidable (∃ i : Fin n, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Nat.not_lt_zero i.val i.isLt)
  | k + 1, p, dec =>
    match decFinExists k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => dec ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | isTrue hpre =>
      isTrue (by rcases hpre with ⟨i, hi⟩; exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩)
    | isFalse hpre =>
      match dec ⟨k, Nat.lt_succ_self k⟩ with
      | isTrue hlast => isTrue ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
      | isFalse hlast =>
        isFalse (fun ⟨j, hj⟩ =>
          if hjk : j.val < k then hpre ⟨⟨j.val, hjk⟩, hj⟩
          else
            have hjv : j.val = k := by have := j.isLt; omega
            have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjv
            hlast (heq ▸ hj))

theorem exists_co_clustered_ge_T (x : Fin 175 → Fin 25 → Int)
    (hbin : ∀ v c, x v c = 0 ∨ x v c = 1)
    (hassign : ∀ v, sumFin 25 (fun c => x v c) = 1)
    (hcap : ∀ c, sumFin 175 (fun v => x v c) ≤ 7) :
    ∃ (u v : Fin 175) (c : Fin 25), u.val < v.val ∧ x u c = 1 ∧ x v c = 1 ∧ THRESH_INT ≤ weightInt u v := by
  have hnot_all : ¬ ∀ u : Fin 175, ¬ (∃ v : Fin 175, ∃ c : Fin 25,
      u.val < v.val ∧ x u c = 1 ∧ x v c = 1 ∧ THRESH_INT ≤ weightInt u v) := by
    intro hall
    let t_below : Q := Q.ofScaled9 (THRESH_INT - 1)
    have ht_lt : Q.lt t_below Q.T_opt := by
      unfold t_below Q.lt Q.ofScaled9 Q.T_opt SCALE THRESH_INT; decide
    have ht_nn : Q.le Q.zero t_below := by
      unfold t_below Q.le Q.zero Q.ofScaled9 SCALE THRESH_INT; decide
    have hfeas : ValidFeasible x t_below := {
      t_nonneg := ht_nn
      binary := hbin
      assign := hassign
      cap := hcap
      pair_bound := by
        intro u v c huv
        cases hbin u c with
        | inl hu0 =>
          cases hbin v c with
          | inl hv0 => rw [hu0, hv0]; exact Q.pair_row_of_le_one (weightInt u v) (0 + 0) t_below (by decide) ht_nn
          | inr hv1 => rw [hu0, hv1]; exact Q.pair_row_of_le_one (weightInt u v) (0 + 1) t_below (by decide) ht_nn
        | inr hu1 =>
          cases hbin v c with
          | inl hv0 => rw [hu1, hv0]; exact Q.pair_row_of_le_one (weightInt u v) (1 + 0) t_below (by decide) ht_nn
          | inr hv1 =>
            have hlt : weightInt u v < THRESH_INT := by
              by_cases hge : THRESH_INT ≤ weightInt u v
              · exact False.elim (hall u ⟨v, c, huv, hu1, hv1, hge⟩)
              · omega
            rw [hu1, hv1]
            have hle : Q.le (Q.ofScaled9 (weightInt u v)) t_below := by
              unfold t_below Q.le Q.ofScaled9 SCALE THRESH_INT; dsimp
              unfold THRESH_INT at hlt
              have : (weightInt u v : Int) ≤ (1398015685900 - 1 : Nat) := by omega
              exact Int.mul_le_mul_of_nonneg_right this (by decide)
            exact Q.pair_row_of_two (weightInt u v) t_below hle
    }
    exact kauru_no_solution_below_T_opt x t_below hfeas ht_lt
  haveI : ∀ (u v : Fin 175), Decidable (∃ c : Fin 25,
      u.val < v.val ∧ x u c = 1 ∧ x v c = 1 ∧ THRESH_INT ≤ weightInt u v) := fun u v =>
    decFinExists 25 (fun c => u.val < v.val ∧ x u c = 1 ∧ x v c = 1 ∧ THRESH_INT ≤ weightInt u v) (fun _ => inferInstance)
  haveI : ∀ (u : Fin 175), Decidable (∃ v : Fin 175, ∃ c : Fin 25,
      u.val < v.val ∧ x u c = 1 ∧ x v c = 1 ∧ THRESH_INT ≤ weightInt u v) := fun u =>
    decFinExists 175 (fun v => ∃ c : Fin 25, u.val < v.val ∧ x u c = 1 ∧ x v c = 1 ∧ THRESH_INT ≤ weightInt u v) (fun _ => inferInstance)
  exact fin_exists_of_not_forall_not hnot_all

structure AbsSlackFeasible (e h : Q) (x : Fin 175 → Fin 25 → Q) (t : Q) : Prop where
  t_nonneg : Q.le Q.zero t
  bounds : ∀ (v : Fin 175) (c : Fin 25), Q.le Q.zero (x v c) ∧ Q.le (x v c) Q.one
  near_bin : ∀ (v : Fin 175) (c : Fin 25), Q.le (x v c) e ∨ Q.le (Q.sub Q.one e) (x v c)
  assign_lo : ∀ (v : Fin 175), Q.le (Q.sub Q.one h) (sumFinQ 25 (fun c => x v c))
  assign_hi : ∀ (v : Fin 175), Q.le (sumFinQ 25 (fun c => x v c)) (Q.add (Q.ofInt 1) h)
  cap : ∀ (c : Fin 25), Q.le (sumFinQ 175 (fun v => x v c)) (Q.add (Q.ofInt 7) h)
  pair_bound : ∀ (u v : Fin 175) (c : Fin 25), u.val < v.val →
    Q.le (Q.sub (Q.mul (weightQ u v) (Q.add (x u c) (x v c))) t) (Q.add (weightQ u v) h)

def absSlackOpt (e h : Q) : Q :=
  Q.sub (Q.mul Q.T_opt (Q.sub Q.one (Q.mulInt e 2))) h

def absSlackWitnessX (e : Q) (v : Fin 175) (c : Fin 25) : Q :=
  if c = sol1Cluster v then Q.sub Q.one e
  else if c.val = (sol1ClusterNat v.val + 1) % 25 then e
  else Q.zero

theorem Q.abs_slack_pair_step (w s e h t : Q)
    (hw_nn : Q.le Q.zero w) (hw_ge : Q.le Q.T_opt w)
    (h1m2e : Q.le Q.zero (Q.sub Q.one (Q.mulInt e 2)))
    (hs_ge : Q.le (Q.sub (Q.ofInt 2) (Q.mulInt e 2)) s)
    (hp : Q.le (Q.sub (Q.mul w s) t) (Q.add w h)) :
    Q.le (absSlackOpt e h) t := by
  have hwn : 0 ≤ w.num := by unfold Q.le Q.zero at hw_nn; dsimp at hw_nn; simp only [Int.zero_mul, Int.mul_one] at hw_nn; exact hw_nn
  have h1m2en : 0 ≤ (e.den : Int) - e.num * 2 := by
    unfold Q.le Q.zero Q.sub Q.one Q.mulInt at h1m2e; dsimp at h1m2e
    simp only [Int.zero_mul, Int.mul_one, Int.one_mul] at h1m2e; exact h1m2e
  have hed : (0 : Int) < (e.den : Int) := Int.natCast_pos.mpr e.den_pos
  have hhd : (0 : Int) < (h.den : Int) := Int.natCast_pos.mpr h.den_pos
  have hwd : (0 : Int) < (w.den : Int) := Int.natCast_pos.mpr w.den_pos
  have hsd : (0 : Int) < (s.den : Int) := Int.natCast_pos.mpr s.den_pos
  have htd : (0 : Int) < (t.den : Int) := Int.natCast_pos.mpr t.den_pos
  have hs_int : (2 * (e.den : Int) - e.num * 2) * (s.den : Int) ≤ s.num * (e.den : Int) := by
    unfold Q.le Q.sub Q.ofInt Q.mulInt at hs_ge; dsimp at hs_ge
    simp only [Int.mul_one, Int.one_mul] at hs_ge; exact hs_ge
  have hp_int : (w.num * s.num * (t.den : Int) - t.num * ((w.den : Int) * (s.den : Int))) * (h.den : Int) ≤
      (w.num * (h.den : Int) + h.num * (w.den : Int)) * ((s.den : Int) * (t.den : Int)) := by
    unfold Q.le Q.sub Q.mul Q.add at hp; dsimp at hp
    have hL : (w.num * s.num * (t.den : Int) - t.num * ((w.den : Int) * (s.den : Int))) * ((w.den : Int) * (h.den : Int)) =
        ((w.num * s.num * (t.den : Int) - t.num * ((w.den : Int) * (s.den : Int))) * (h.den : Int)) * (w.den : Int) := by ac_rfl
    have hR : (w.num * (h.den : Int) + h.num * (w.den : Int)) * ((w.den : Int) * (s.den : Int) * (t.den : Int)) =
        ((w.num * (h.den : Int) + h.num * (w.den : Int)) * ((s.den : Int) * (t.den : Int))) * (w.den : Int) := by ac_rfl
    rw [hL, hR] at hp
    exact Int.le_of_mul_le_mul_right hp hwd
  have hstep_w : Q.le (Q.sub (Q.mul w (Q.sub Q.one (Q.mulInt e 2))) h) t := by
    have hp_e := Int.mul_le_mul_of_nonneg_right hp_int (Int.le_of_lt hed)
    have hws_e : w.num * ((2 * (e.den : Int) - e.num * 2) * (s.den : Int)) * (t.den : Int) * (h.den : Int) ≤
        w.num * (s.num * (e.den : Int)) * (t.den : Int) * (h.den : Int) := by
      have m1 := Int.mul_le_mul_of_nonneg_left hs_int hwn
      have m2 := Int.mul_le_mul_of_nonneg_right m1 (Int.le_of_lt htd)
      exact Int.mul_le_mul_of_nonneg_right m2 (Int.le_of_lt hhd)
    unfold Q.le Q.sub Q.mul Q.one Q.mulInt; dsimp
    simp only [Int.one_mul, Int.mul_one]
    have hgoal_s : ((w.num * ((e.den : Int) - e.num * 2) * (h.den : Int) - h.num * ((w.den : Int) * (e.den : Int))) * (t.den : Int)) * (s.den : Int) ≤
        (t.num * ((w.den : Int) * (e.den : Int) * (h.den : Int))) * (s.den : Int) := by
      have hA : (w.num * s.num * (t.den : Int) - t.num * ((w.den : Int) * (s.den : Int))) * (h.den : Int) * (e.den : Int) =
          w.num * (s.num * (e.den : Int)) * (t.den : Int) * (h.den : Int) -
          (t.num * ((w.den : Int) * (e.den : Int) * (h.den : Int))) * (s.den : Int) := by
        rw [Int.sub_mul, Int.sub_mul]
        have a1 : w.num * s.num * (t.den : Int) * (h.den : Int) * (e.den : Int) =
            w.num * (s.num * (e.den : Int)) * (t.den : Int) * (h.den : Int) := by ac_rfl
        have a2 : t.num * ((w.den : Int) * (s.den : Int)) * (h.den : Int) * (e.den : Int) =
            t.num * ((w.den : Int) * (e.den : Int) * (h.den : Int)) * (s.den : Int) := by ac_rfl
        rw [a1, a2]
      have hB : (w.num * (h.den : Int) + h.num * (w.den : Int)) * ((s.den : Int) * (t.den : Int)) * (e.den : Int) =
          w.num * ((e.den : Int) * (s.den : Int)) * (t.den : Int) * (h.den : Int) +
          (h.num * ((w.den : Int) * (e.den : Int))) * (t.den : Int) * (s.den : Int) := by
        rw [Int.add_mul, Int.add_mul]
        have b1 : w.num * (h.den : Int) * ((s.den : Int) * (t.den : Int)) * (e.den : Int) =
            w.num * ((e.den : Int) * (s.den : Int)) * (t.den : Int) * (h.den : Int) := by ac_rfl
        have b2 : h.num * (w.den : Int) * ((s.den : Int) * (t.den : Int)) * (e.den : Int) =
            h.num * ((w.den : Int) * (e.den : Int)) * (t.den : Int) * (s.den : Int) := by ac_rfl
        rw [b1, b2]
      have hC : w.num * ((2 * (e.den : Int) - e.num * 2) * (s.den : Int)) * (t.den : Int) * (h.den : Int) -
          w.num * ((e.den : Int) * (s.den : Int)) * (t.den : Int) * (h.den : Int) =
          (w.num * ((e.den : Int) - e.num * 2) * (h.den : Int)) * (t.den : Int) * (s.den : Int) := by
        have hdiff : (2 * (e.den : Int) - e.num * 2) * (s.den : Int) - (e.den : Int) * (s.den : Int) =
            ((e.den : Int) - e.num * 2) * (s.den : Int) := by
          rw [← Int.sub_mul]; congr 1; omega
        have c1 : w.num * ((2 * (e.den : Int) - e.num * 2) * (s.den : Int)) * (t.den : Int) * (h.den : Int) -
            w.num * ((e.den : Int) * (s.den : Int)) * (t.den : Int) * (h.den : Int) =
            w.num * (((2 * (e.den : Int) - e.num * 2) * (s.den : Int) - (e.den : Int) * (s.den : Int))) * (t.den : Int) * (h.den : Int) := by
          rw [← Int.sub_mul, ← Int.sub_mul, ← Int.mul_sub]
        rw [c1, hdiff]; ac_rfl
      rw [hA, hB] at hp_e
      rw [Int.sub_mul, Int.sub_mul]; omega
    exact Int.le_of_mul_le_mul_right hgoal_s hsd
  have hstep_T : Q.le (absSlackOpt e h) (Q.sub (Q.mul w (Q.sub Q.one (Q.mulInt e 2))) h) := by
    unfold Q.le at hw_ge
    unfold absSlackOpt Q.le Q.sub Q.mul Q.one Q.mulInt; dsimp
    simp only [Int.one_mul, Int.mul_one]
    have hm1 := Int.mul_le_mul_of_nonneg_right hw_ge h1m2en
    have hm2 := Int.mul_le_mul_of_nonneg_right hm1
      (Int.mul_nonneg (Int.natCast_nonneg e.den) (Int.mul_nonneg (Int.natCast_nonneg h.den) (Int.natCast_nonneg h.den)))
    rw [Int.sub_mul, Int.sub_mul]
    have eL : Q.T_opt.num * ((e.den : Int) - e.num * 2) * (h.den : Int) * ((w.den : Int) * (e.den : Int) * (h.den : Int)) =
        Q.T_opt.num * (w.den : Int) * ((e.den : Int) - e.num * 2) * ((e.den : Int) * ((h.den : Int) * (h.den : Int))) := by ac_rfl
    have eR : w.num * ((e.den : Int) - e.num * 2) * (h.den : Int) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int)) =
        w.num * (Q.T_opt.den : Int) * ((e.den : Int) - e.num * 2) * ((e.den : Int) * ((h.den : Int) * (h.den : Int))) := by ac_rfl
    have eH : h.num * ((Q.T_opt.den : Int) * (e.den : Int)) * ((w.den : Int) * (e.den : Int) * (h.den : Int)) =
        h.num * ((w.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int)) := by ac_rfl
    rw [eL, eR, eH]; omega
  exact Q.le_trans hstep_T hstep_w

def roundQ (e q : Q) : Int :=
  if q.num * (e.den : Int) ≤ e.num * (q.den : Int) then 0 else 1

theorem roundQ_bin (e q : Q) : roundQ e q = 0 ∨ roundQ e q = 1 := by
  unfold roundQ
  by_cases hle : q.num * (e.den : Int) ≤ e.num * (q.den : Int)
  · left; simp only [hle, ite_true]
  · right; simp only [hle, ite_false]

theorem roundQ_lo (e q : Q) (he : Q.le Q.zero e) (hq0 : Q.le Q.zero q)
    (hnb : Q.le q e ∨ Q.le (Q.sub Q.one e) q) :
    Q.le (Q.ofInt (roundQ e q)) (Q.add q e) := by
  unfold roundQ
  by_cases hle : q.num * (e.den : Int) ≤ e.num * (q.den : Int)
  · simp only [hle, ite_true]
    unfold Q.le Q.zero at hq0 he
    unfold Q.le Q.ofInt Q.add; dsimp at hq0 he ⊢
    simp only [Int.zero_mul, Int.mul_one] at hq0 he ⊢
    have a1 : 0 ≤ q.num * (e.den : Int) := Int.mul_nonneg hq0 (Int.natCast_nonneg _)
    have a2 : 0 ≤ e.num * (q.den : Int) := Int.mul_nonneg he (Int.natCast_nonneg _)
    omega
  · simp only [hle, ite_false]
    have hge : Q.le (Q.sub Q.one e) q := by
      cases hnb with | inl h1 => exact False.elim (hle h1) | inr h2 => exact h2
    unfold Q.le Q.sub Q.one at hge
    unfold Q.le Q.ofInt Q.add; dsimp at hge ⊢
    simp only [Int.one_mul, Int.mul_one] at hge ⊢
    rw [Int.sub_mul] at hge
    have : (q.den : Int) * (e.den : Int) = (e.den : Int) * (q.den : Int) := Int.mul_comm _ _
    omega

theorem roundQ_hi (e q : Q) (he : Q.le Q.zero e) (hq1 : Q.le q Q.one) :
    Q.le q (Q.add (Q.ofInt (roundQ e q)) e) := by
  unfold roundQ
  by_cases hle : q.num * (e.den : Int) ≤ e.num * (q.den : Int)
  · simp only [hle, ite_true]
    unfold Q.le Q.add Q.ofInt; dsimp
    simp only [Int.zero_mul, Int.mul_one, Int.zero_add, Int.one_mul]
    exact hle
  · simp only [hle, ite_false]
    unfold Q.le Q.one at hq1; unfold Q.le Q.zero at he
    unfold Q.le Q.add Q.ofInt; dsimp at hq1 he ⊢
    simp only [Int.mul_one, Int.one_mul, Int.zero_mul] at hq1 he ⊢
    have h1 : q.num * (e.den : Int) ≤ (q.den : Int) * (e.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hq1 (Int.natCast_nonneg _)
    have h2 : 0 ≤ e.num * (q.den : Int) := Int.mul_nonneg he (Int.natCast_nonneg _)
    rw [Int.mul_comm (q.den : Int) (e.den : Int)] at h1
    rw [Int.add_mul]
    omega

theorem round_sum_le_of_upper (n : Nat) (B : Int) (e h : Q)
    (hsmall : (n : Int) * e.num * (h.den : Int) + h.num * (e.den : Int) < (e.den : Int) * (h.den : Int))
    (f : Fin n → Q) (r : Fin n → Int)
    (hlo : ∀ i, Q.le (Q.ofInt (r i)) (Q.add (f i) e))
    (hcap : Q.le (sumFinQ n f) (Q.add (Q.ofInt B) h)) :
    sumFin n r ≤ B := by
  have hed : (0 : Int) < (e.den : Int) := Int.natCast_pos.mpr e.den_pos
  have hhd : (0 : Int) < (h.den : Int) := Int.natCast_pos.mpr h.den_pos
  have hsum_lo := sumFinQ_round_upper n f r e hlo
  have hsum_le : Q.le (Q.ofInt (sumFin n r)) (Q.add (Q.add (Q.ofInt B) h) (Q.mulInt e (n : Int))) :=
    Q.le_trans hsum_lo (Q.add_le_add hcap (Q.le_refl _))
  unfold Q.le Q.ofInt Q.add Q.mulInt at hsum_le; dsimp at hsum_le
  simp only [Int.mul_one, Int.one_mul] at hsum_le
  have hbound : (B * (h.den : Int) + h.num) * (e.den : Int) + e.num * (n : Int) * (h.den : Int) <
      (B + 1) * ((h.den : Int) * (e.den : Int)) := by
    rw [Int.add_mul, Int.add_mul, Int.one_mul]
    have e1 : e.num * (n : Int) * (h.den : Int) = (n : Int) * e.num * (h.den : Int) := by ac_rfl
    have e2 : (h.den : Int) * (e.den : Int) = (e.den : Int) * (h.den : Int) := Int.mul_comm _ _
    have e3 : B * (h.den : Int) * (e.den : Int) = B * ((h.den : Int) * (e.den : Int)) := Int.mul_assoc _ _ _
    omega
  have hstrict : sumFin n r * ((h.den : Int) * (e.den : Int)) < (B + 1) * ((h.den : Int) * (e.den : Int)) := by omega
  have hlt := Int.lt_of_mul_lt_mul_right hstrict (Int.le_of_lt (Int.mul_pos hhd hed))
  omega

theorem round_sum_pos_of_lower (n : Nat) (e h : Q)
    (hsmall : (n : Int) * e.num * (h.den : Int) + h.num * (e.den : Int) < (e.den : Int) * (h.den : Int))
    (f : Fin n → Q) (r : Fin n → Int)
    (hhi : ∀ i, Q.le (f i) (Q.add (Q.ofInt (r i)) e))
    (hlo : Q.le (Q.sub Q.one h) (sumFinQ n f)) :
    0 < sumFin n r := by
  have hed : (0 : Int) < (e.den : Int) := Int.natCast_pos.mpr e.den_pos
  have hhd : (0 : Int) < (h.den : Int) := Int.natCast_pos.mpr h.den_pos
  have hsum_hi := sumFinQ_round_lower n f r e hhi
  have hsum_ge : Q.le (Q.sub Q.one h) (Q.add (Q.ofInt (sumFin n r)) (Q.mulInt e (n : Int))) :=
    Q.le_trans hlo hsum_hi
  unfold Q.le Q.sub Q.one Q.add Q.ofInt Q.mulInt at hsum_ge; dsimp at hsum_ge
  simp only [Int.one_mul, Int.mul_one] at hsum_ge
  rw [Int.sub_mul, Int.add_mul] at hsum_ge
  have e1 : e.num * (n : Int) * (h.den : Int) = (n : Int) * e.num * (h.den : Int) := by ac_rfl
  have e2 : (h.den : Int) * (e.den : Int) = (e.den : Int) * (h.den : Int) := Int.mul_comm _ _
  have hassoc : sumFin n r * (e.den : Int) * (h.den : Int) = sumFin n r * ((e.den : Int) * (h.den : Int)) := Int.mul_assoc _ _ _
  have hpos : 0 * ((e.den : Int) * (h.den : Int)) < sumFin n r * ((e.den : Int) * (h.den : Int)) := by
    rw [Int.zero_mul]; omega
  exact Int.lt_of_mul_lt_mul_right hpos (Int.le_of_lt (Int.mul_pos hed hhd))

theorem kauru_abs_slack_lower_bound (e h : Q)
    (he : Q.le Q.zero e) (hh : Q.le Q.zero h)
    (hsmall : Q.lt (Q.add (Q.mulInt e 175) h) Q.one)
    (x : Fin 175 → Fin 25 → Q) (t : Q) (hf : AbsSlackFeasible e h x t) :
    Q.le (absSlackOpt e h) t := by
  have he_nn : 0 ≤ e.num := by unfold Q.le Q.zero at he; dsimp at he; simp only [Int.zero_mul, Int.mul_one] at he; exact he
  have hh_nn : 0 ≤ h.num := by unfold Q.le Q.zero at hh; dsimp at hh; simp only [Int.zero_mul, Int.mul_one] at hh; exact hh
  have hed : (0 : Int) < (e.den : Int) := Int.natCast_pos.mpr e.den_pos
  have hhd : (0 : Int) < (h.den : Int) := Int.natCast_pos.mpr h.den_pos
  have h175_int : ((175 : Nat) : Int) * e.num * (h.den : Int) + h.num * (e.den : Int) < (e.den : Int) * (h.den : Int) := by
    unfold Q.lt Q.add Q.mulInt Q.one at hsmall; dsimp at hsmall
    simp only [Int.mul_one, Int.one_mul] at hsmall
    have : e.num * 175 * (h.den : Int) = ((175 : Nat) : Int) * e.num * (h.den : Int) := by ac_rfl
    omega
  have h25_int : ((25 : Nat) : Int) * e.num * (h.den : Int) + h.num * (e.den : Int) < (e.den : Int) * (h.den : Int) := by
    have hsp : ((175 : Nat) : Int) * e.num * (h.den : Int) = ((25 : Nat) : Int) * e.num * (h.den : Int) + 150 * e.num * (h.den : Int) := by
      have : ((175 : Nat) : Int) * e.num = ((25 : Nat) : Int) * e.num + 150 * e.num := by omega
      rw [this, Int.add_mul]
    have hnn150 : 0 ≤ 150 * e.num * (h.den : Int) := Int.mul_nonneg (Int.mul_nonneg (by decide) he_nn) (Int.le_of_lt hhd)
    omega
  let xr : Fin 175 → Fin 25 → Int := fun v c => roundQ e (x v c)
  have hxr_bin : ∀ v c, xr v c = 0 ∨ xr v c = 1 := fun v c => roundQ_bin e (x v c)
  have hxr_assign : ∀ v : Fin 175, sumFin 25 (fun c => xr v c) = 1 := by
    intro v
    have hle1 : sumFin 25 (fun c => xr v c) ≤ 1 :=
      round_sum_le_of_upper 25 1 e h h25_int (fun c => x v c) (fun c => xr v c)
        (fun c => roundQ_lo e (x v c) he (hf.bounds v c).1 (hf.near_bin v c)) (hf.assign_hi v)
    have hgt0 : 0 < sumFin 25 (fun c => xr v c) :=
      round_sum_pos_of_lower 25 e h h25_int (fun c => x v c) (fun c => xr v c)
        (fun c => roundQ_hi e (x v c) he (hf.bounds v c).2) (hf.assign_lo v)
    omega
  have hxr_cap : ∀ c : Fin 25, sumFin 175 (fun v => xr v c) ≤ 7 := fun c =>
    round_sum_le_of_upper 175 7 e h h175_int (fun v => x v c) (fun v => xr v c)
      (fun v => roundQ_lo e (x v c) he (hf.bounds v c).1 (hf.near_bin v c)) (hf.cap c)
  have ⟨u, v, c, huv, hru, hrv, hwge⟩ := exists_co_clustered_ge_T xr hxr_bin hxr_assign hxr_cap
  have hge_of_r1 : ∀ (w : Fin 175), xr w c = 1 → Q.le (Q.sub Q.one e) (x w c) := by
    intro w hrw
    dsimp [xr, roundQ] at hrw
    if hle : (x w c).num * (e.den : Int) ≤ e.num * ((x w c).den : Int) then
      simp only [hle, ite_true] at hrw; exact absurd hrw (by decide)
    else
      cases hf.near_bin w c with | inl h1 => exact False.elim (hle h1) | inr h2 => exact h2
  have hsum_ge : Q.le (Q.sub (Q.ofInt 2) (Q.mulInt e 2)) (Q.add (x u c) (x v c)) := by
    have heq2 : Q.eqv (Q.sub (Q.ofInt 2) (Q.mulInt e 2)) (Q.add (Q.sub Q.one e) (Q.sub Q.one e)) := by
      unfold Q.eqv Q.sub Q.add Q.one Q.ofInt Q.mulInt; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have h1 : (2 * (e.den : Int) - e.num * 2) * ((e.den : Int) * (e.den : Int)) =
          ((e.den : Int) - e.num + ((e.den : Int) - e.num)) * ((e.den : Int) * (e.den : Int)) := by
        congr 1; omega
      have h2 : (((e.den : Int) - e.num) * (e.den : Int) + ((e.den : Int) - e.num) * (e.den : Int)) * (e.den : Int) =
          ((e.den : Int) - e.num + ((e.den : Int) - e.num)) * ((e.den : Int) * (e.den : Int)) := by
        rw [← Int.add_mul, Int.mul_assoc]
      rw [h1, h2]
    exact Q.le_trans (Q.le_of_eqv heq2) (Q.add_le_add (hge_of_r1 u hru) (hge_of_r1 v hrv))
  have h1m2e_nn : Q.le Q.zero (Q.sub Q.one (Q.mulInt e 2)) := by
    unfold Q.le Q.zero Q.sub Q.one Q.mulInt; dsimp
    simp only [Int.zero_mul, Int.one_mul, Int.mul_one]
    have hsp : ((175 : Nat) : Int) * e.num * (h.den : Int) = 2 * e.num * (h.den : Int) + 173 * e.num * (h.den : Int) := by
      have : ((175 : Nat) : Int) * e.num = 2 * e.num + 173 * e.num := by omega
      rw [this, Int.add_mul]
    have h2e : 2 * e.num * (h.den : Int) < (e.den : Int) * (h.den : Int) := by
      have : 0 ≤ 173 * e.num * (h.den : Int) := Int.mul_nonneg (Int.mul_nonneg (by decide) he_nn) (Int.le_of_lt hhd)
      have : 0 ≤ h.num * (e.den : Int) := Int.mul_nonneg hh_nn (Int.le_of_lt hed)
      omega
    have h2e' := Int.lt_of_mul_lt_mul_right h2e (Int.le_of_lt hhd)
    omega
  have hw_nn : Q.le Q.zero (weightQ u v) := by
    unfold Q.le Q.zero weightQ Q.ofScaled9; dsimp
    rw [Int.zero_mul, Int.mul_one]
    exact Int.natCast_nonneg _
  have hT_le_w : Q.le Q.T_opt (weightQ u v) := by
    unfold Q.le Q.T_opt weightQ Q.ofScaled9; dsimp
    unfold THRESH_INT at hwge
    have h1 : (1398015685900 : Int) ≤ (weightInt u v : Int) := Int.ofNat_le.mpr hwge
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ 10000000)
    have h3 : (13980156859 : Int) * (SCALE : Int) = (1398015685900 : Int) * 10000000 := by decide
    rw [h3]
    exact h2
  exact Q.abs_slack_pair_step (weightQ u v) (Q.add (x u c) (x v c)) e h t hw_nn hT_le_w h1m2e_nn hsum_ge (hf.pair_bound u v c huv)

theorem Q.abs_slack_witness_pair_same (w e h : Q)
    (hw_le : Q.le w Q.T_opt) (h1m2e : Q.le Q.zero (Q.sub Q.one (Q.mulInt e 2))) :
    Q.le (Q.sub (Q.mul w (Q.add (Q.sub Q.one e) (Q.sub Q.one e))) (absSlackOpt e h)) (Q.add w h) := by
  have h1m2en : 0 ≤ (e.den : Int) - e.num * 2 := by
    unfold Q.le Q.zero Q.sub Q.one Q.mulInt at h1m2e; dsimp at h1m2e
    simp only [Int.zero_mul, Int.mul_one, Int.one_mul] at h1m2e; exact h1m2e
  unfold Q.le at hw_le
  unfold absSlackOpt Q.le Q.sub Q.mul Q.add Q.one Q.mulInt; dsimp
  simp only [Int.one_mul, Int.mul_one]
  have hm1 := Int.mul_le_mul_of_nonneg_right hw_le h1m2en
  have hm2 := Int.mul_le_mul_of_nonneg_right hm1
    (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg w.den) (Int.natCast_nonneg e.den))
      (Int.mul_nonneg (Int.natCast_nonneg e.den) (Int.mul_nonneg (Int.natCast_nonneg h.den) (Int.natCast_nonneg h.den))))
  have h2e : ((e.den : Int) - e.num) * (e.den : Int) + ((e.den : Int) - e.num) * (e.den : Int) =
      ((e.den : Int) - e.num * 2) * (e.den : Int) + (e.den : Int) * (e.den : Int) := by
    rw [← Int.add_mul, ← Int.add_mul]; congr 1; omega
  have hL :
      (w.num * (((e.den : Int) - e.num) * (e.den : Int) + ((e.den : Int) - e.num) * (e.den : Int)) *
        ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int)) -
      (Q.T_opt.num * ((e.den : Int) - e.num * 2) * (h.den : Int) - h.num * ((Q.T_opt.den : Int) * (e.den : Int))) *
        ((w.den : Int) * ((e.den : Int) * (e.den : Int)))) * ((w.den : Int) * (h.den : Int)) =
      w.num * (Q.T_opt.den : Int) * ((e.den : Int) - e.num * 2) * ((w.den : Int) * (e.den : Int) * ((e.den : Int) * ((h.den : Int) * (h.den : Int)))) -
      Q.T_opt.num * (w.den : Int) * ((e.den : Int) - e.num * 2) * ((w.den : Int) * (e.den : Int) * ((e.den : Int) * ((h.den : Int) * (h.den : Int)))) +
      (w.num * (h.den : Int) + h.num * (w.den : Int)) *
        ((w.den : Int) * ((e.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int))) := by
    rw [h2e, Int.mul_add]
    have hA : (w.num * (((e.den : Int) - e.num * 2) * (e.den : Int)) + w.num * ((e.den : Int) * (e.den : Int))) *
        ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int)) * ((w.den : Int) * (h.den : Int)) =
        w.num * (Q.T_opt.den : Int) * ((e.den : Int) - e.num * 2) * ((w.den : Int) * (e.den : Int) * ((e.den : Int) * ((h.den : Int) * (h.den : Int)))) +
        w.num * (h.den : Int) * ((w.den : Int) * ((e.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int))) := by
      rw [Int.add_mul, Int.add_mul]
      have e1 : w.num * (((e.den : Int) - e.num * 2) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int)) * ((w.den : Int) * (h.den : Int)) =
          w.num * (Q.T_opt.den : Int) * ((e.den : Int) - e.num * 2) * ((w.den : Int) * (e.den : Int) * ((e.den : Int) * ((h.den : Int) * (h.den : Int)))) := by ac_rfl
      have e3 : w.num * ((e.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int)) * ((w.den : Int) * (h.den : Int)) =
          w.num * (h.den : Int) * ((w.den : Int) * ((e.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int))) := by ac_rfl
      rw [e1, e3]
    have hB : (Q.T_opt.num * ((e.den : Int) - e.num * 2) * (h.den : Int) - h.num * ((Q.T_opt.den : Int) * (e.den : Int))) *
        ((w.den : Int) * ((e.den : Int) * (e.den : Int))) * ((w.den : Int) * (h.den : Int)) =
        Q.T_opt.num * (w.den : Int) * ((e.den : Int) - e.num * 2) * ((w.den : Int) * (e.den : Int) * ((e.den : Int) * ((h.den : Int) * (h.den : Int)))) -
        h.num * (w.den : Int) * ((w.den : Int) * ((e.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int))) := by
      rw [Int.sub_mul, Int.sub_mul]
      have e2 : Q.T_opt.num * ((e.den : Int) - e.num * 2) * (h.den : Int) * ((w.den : Int) * ((e.den : Int) * (e.den : Int))) * ((w.den : Int) * (h.den : Int)) =
          Q.T_opt.num * (w.den : Int) * ((e.den : Int) - e.num * 2) * ((w.den : Int) * (e.den : Int) * ((e.den : Int) * ((h.den : Int) * (h.den : Int)))) := by ac_rfl
      have e4 : h.num * ((Q.T_opt.den : Int) * (e.den : Int)) * ((w.den : Int) * ((e.den : Int) * (e.den : Int))) * ((w.den : Int) * (h.den : Int)) =
          h.num * (w.den : Int) * ((w.den : Int) * ((e.den : Int) * (e.den : Int)) * ((Q.T_opt.den : Int) * (e.den : Int) * (h.den : Int))) := by ac_rfl
      rw [e2, e4]
    rw [Int.sub_mul, hA, hB, Int.add_mul]; omega
  rw [hL]; omega

theorem kauru_abs_slack_witness_feasible (e h : Q)
    (he : Q.le Q.zero e) (hh : Q.le Q.zero h)
    (hsmall : Q.lt (Q.add (Q.mulInt e 175) h) Q.one) :
    AbsSlackFeasible e h (absSlackWitnessX e) (absSlackOpt e h) := by
  have he_nn : 0 ≤ e.num := by unfold Q.le Q.zero at he; dsimp at he; simp only [Int.zero_mul, Int.mul_one] at he; exact he
  have hh_nn : 0 ≤ h.num := by unfold Q.le Q.zero at hh; dsimp at hh; simp only [Int.zero_mul, Int.mul_one] at hh; exact hh
  have hed : (0 : Int) < (e.den : Int) := Int.natCast_pos.mpr e.den_pos
  have hhd : (0 : Int) < (h.den : Int) := Int.natCast_pos.mpr h.den_pos
  have hsmall_int : 175 * e.num * (h.den : Int) + h.num * (e.den : Int) < (e.den : Int) * (h.den : Int) := by
    unfold Q.lt Q.add Q.mulInt Q.one at hsmall; dsimp at hsmall
    simp only [Int.mul_one, Int.one_mul] at hsmall
    have : e.num * 175 * (h.den : Int) = 175 * e.num * (h.den : Int) := by ac_rfl
    omega
  have he_lt_half : 2 * e.num < (e.den : Int) := by
    have hsp : 175 * e.num * (h.den : Int) = 2 * e.num * (h.den : Int) + 173 * e.num * (h.den : Int) := by
      have : (175 : Int) * e.num = 2 * e.num + 173 * e.num := by omega
      rw [this, Int.add_mul]
    have : 2 * e.num * (h.den : Int) < (e.den : Int) * (h.den : Int) := by
      have : 0 ≤ 173 * e.num * (h.den : Int) := Int.mul_nonneg (Int.mul_nonneg (by decide) he_nn) (Int.le_of_lt hhd)
      have : 0 ≤ h.num * (e.den : Int) := Int.mul_nonneg hh_nn (Int.le_of_lt hed)
      omega
    exact Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hhd)
  have hh_lt_1 : h.num < (h.den : Int) := by
    have : h.num * (e.den : Int) < (h.den : Int) * (e.den : Int) := by
      have : 0 ≤ 175 * e.num * (h.den : Int) := Int.mul_nonneg (Int.mul_nonneg (by decide) he_nn) (Int.le_of_lt hhd)
      have : (e.den : Int) * (h.den : Int) = (h.den : Int) * (e.den : Int) := Int.mul_comm _ _
      omega
    exact Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hed)
  have ht_nn : Q.le Q.zero (absSlackOpt e h) := by
    unfold absSlackOpt Q.le Q.zero Q.sub Q.mul Q.T_opt Q.one Q.mulInt; dsimp
    simp only [Int.zero_mul, Int.mul_one, Int.one_mul]
    have h175 : 175 * e.num < (e.den : Int) := by
      have : 175 * e.num * (h.den : Int) < (e.den : Int) * (h.den : Int) := by
        have : 0 ≤ h.num * (e.den : Int) := Int.mul_nonneg hh_nn (Int.le_of_lt hed)
        omega
      exact Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hhd)
    have h1 : (e.den : Int) ≤ 2 * ((e.den : Int) - e.num * 2) := by omega
    have h2 : (e.den : Int) * (h.den : Int) ≤ 2 * (((e.den : Int) - e.num * 2) * (h.den : Int)) := by
      have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hhd)
      rw [Int.mul_assoc] at hm; exact hm
    have h3 : h.num * (e.den : Int) ≤ (h.den : Int) * (e.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hh_lt_1) (Int.le_of_lt hed)
    have h4 : (h.den : Int) * (e.den : Int) = (e.den : Int) * (h.den : Int) := Int.mul_comm _ _
    have h5 : h.num * (10000000 * (e.den : Int)) = 10000000 * (h.num * (e.den : Int)) := by ac_rfl
    have h6 : 13980156859 * ((e.den : Int) - e.num * 2) * (h.den : Int) =
        13980156859 * (((e.den : Int) - e.num * 2) * (h.den : Int)) := by ac_rfl
    rw [h5, h6]
    have hpos : 0 ≤ ((e.den : Int) - e.num * 2) * (h.den : Int) :=
      Int.mul_nonneg (by omega) (Int.le_of_lt hhd)
    omega
  let shiftCluster (v : Fin 175) : Fin 25 := ⟨(sol1ClusterNat v.val + 1) % 25, Nat.mod_lt _ (by decide)⟩
  let shiftX (v : Fin 175) (c : Fin 25) : Int := if c = shiftCluster v then 1 else 0
  have hshift_ne : ∀ v : Fin 175, shiftCluster v ≠ sol1Cluster v := by
    intro v heq
    have hv := congrArg Fin.val heq
    dsimp [shiftCluster, sol1Cluster, sol1ClusterNat] at hv
    have hlt : sol1ClusterTree.get v.val % 25 < 25 := Nat.mod_lt _ (by decide)
    omega
  have hw_eq_add : ∀ (v : Fin 175) (c : Fin 25),
      Q.eqv (absSlackWitnessX e v c) (Q.add (Q.mulInt (Q.sub Q.one e) (sol1X v c)) (Q.mulInt e (shiftX v c))) := by
    intro v c
    unfold absSlackWitnessX sol1X shiftX
    by_cases h1 : c = sol1Cluster v
    · have hne_s : sol1Cluster v ≠ shiftCluster v := (hshift_ne v).symm
      simp only [h1, hne_s, ite_true, ite_false]
      unfold Q.eqv Q.add Q.mulInt Q.sub Q.one; dsimp
      simp only [Int.one_mul, Int.mul_one, Int.mul_zero, Int.zero_mul, Int.add_zero]
      ac_rfl
    · by_cases h2 : c = shiftCluster v
      · have hne_s : shiftCluster v ≠ sol1Cluster v := hshift_ne v
        have h2v' : (shiftCluster v).val = (sol1ClusterNat v.val + 1) % 25 := rfl
        simp only [h2, hne_s, h2v', ite_true, ite_false]
        unfold Q.eqv Q.add Q.mulInt Q.sub Q.one; dsimp
        simp only [Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
        ac_rfl
      · have h2v : c.val ≠ (sol1ClusterNat v.val + 1) % 25 := fun hv => h2 (Fin.ext hv)
        simp only [h1, h2, h2v, ite_false]
        unfold Q.eqv Q.add Q.mulInt Q.zero; simp
  have hshift_cap : ∀ c : Fin 25, sumFin 175 (fun v => shiftX v c) = 7 := by
    intro c
    let cprev : Fin 25 := ⟨(c.val + 24) % 25, Nat.mod_lt _ (by decide)⟩
    have hcongr : sumFin 175 (fun v => shiftX v c) = sumFin 175 (fun v => sol1X v cprev) := by
      apply sumFin_congr; intro v
      unfold shiftX sol1X
      have hiff : c = shiftCluster v ↔ cprev = sol1Cluster v := by
        have hc := c.isLt
        have hs : sol1ClusterNat v.val < 25 := Nat.mod_lt _ (by decide)
        constructor
        · intro he
          have hv : c.val = (sol1ClusterNat v.val + 1) % 25 := congrArg Fin.val he
          apply Fin.ext; dsimp [cprev, sol1Cluster, sol1ClusterNat] at hv ⊢; omega
        · intro he
          have hv : (c.val + 24) % 25 = sol1ClusterNat v.val := congrArg Fin.val he
          apply Fin.ext; dsimp [shiftCluster, sol1Cluster, sol1ClusterNat] at hv ⊢; omega
      by_cases h1 : c = shiftCluster v
      · have h2 : cprev = sol1Cluster v := hiff.mp h1
        simp only [h1, h2, ite_true]
      · have h2 : cprev ≠ sol1Cluster v := fun hm => h1 (hiff.mpr hm)
        simp only [h1, h2, ite_false]
    rw [hcongr]
    exact cluster_size_eq_7 kauru_upper_bound_witness cprev
  have h1me_plus_e : Q.eqv (Q.add (Q.mulInt (Q.sub Q.one e) 1) (Q.mulInt e 1)) Q.one := by
    unfold Q.eqv Q.add Q.mulInt Q.sub Q.one; dsimp
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.sub_mul]; omega
  have h7_eqv : Q.eqv (Q.add (Q.mulInt (Q.sub Q.one e) 7) (Q.mulInt e 7)) (Q.ofInt 7) := by
    unfold Q.eqv Q.add Q.mulInt Q.sub Q.one Q.ofInt; dsimp
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.sub_mul, Int.sub_mul]
    have a1 : (e.den : Int) * 7 * (e.den : Int) = 7 * ((e.den : Int) * (e.den : Int)) := by ac_rfl
    omega
  have hassign_eqv : ∀ v : Fin 175, Q.eqv (sumFinQ 25 (fun c => absSlackWitnessX e v c)) Q.one := by
    intro v
    have hc := sumFinQ_convex_int_eqv 25 (fun c => absSlackWitnessX e v c) (fun c => sol1X v c) (fun c => shiftX v c)
      (Q.sub Q.one e) e (fun c => hw_eq_add v c)
    rw [kauru_upper_bound_witness.assign v, sumFin_single_eq_one (shiftCluster v)] at hc
    exact Q.eqv_trans hc h1me_plus_e
  refine {
    t_nonneg := ht_nn
    bounds := ?_
    near_bin := ?_
    assign_lo := ?_
    assign_hi := ?_
    cap := ?_
    pair_bound := ?_
  }
  · intro v c
    unfold absSlackWitnessX
    by_cases h1 : c = sol1Cluster v
    · simp only [h1, ite_true]
      constructor
      · unfold Q.le Q.zero Q.sub Q.one; dsimp; omega
      · unfold Q.le Q.sub Q.one; dsimp; omega
    · by_cases h2 : c.val = (sol1ClusterNat v.val + 1) % 25
      · simp only [h1, h2, ite_false, ite_true]
        refine ⟨he, ?_⟩
        unfold Q.le Q.one; dsimp; omega
      · simp only [h1, h2, ite_false]
        exact ⟨Q.le_refl _, by unfold Q.le Q.zero Q.one; decide⟩
  · intro v c
    unfold absSlackWitnessX
    by_cases h1 : c = sol1Cluster v
    · simp only [h1, ite_true]; exact Or.inr (Q.le_refl _)
    · by_cases h2 : c.val = (sol1ClusterNat v.val + 1) % 25
      · simp only [h1, h2, ite_false, ite_true]; exact Or.inl (Q.le_refl _)
      · simp only [h1, h2, ite_false]; exact Or.inl he
  · intro v
    have h1mh : Q.le (Q.sub Q.one h) Q.one := by unfold Q.le Q.sub Q.one; dsimp; omega
    exact Q.le_trans h1mh (Q.le_of_eqv (Q.eqv_symm (hassign_eqv v)))
  · intro v
    have h1ph : Q.le Q.one (Q.add (Q.ofInt 1) h) := by unfold Q.le Q.add Q.one Q.ofInt; dsimp; omega
    exact Q.le_trans (Q.le_of_eqv (hassign_eqv v)) h1ph
  · intro c
    have hc := sumFinQ_convex_int_eqv 175 (fun v => absSlackWitnessX e v c) (fun v => sol1X v c) (fun v => shiftX v c)
      (Q.sub Q.one e) e (fun v => hw_eq_add v c)
    rw [cluster_size_eq_7 kauru_upper_bound_witness c, hshift_cap c] at hc
    have hcap_eqv := Q.eqv_trans hc h7_eqv
    have h7ph : Q.le (Q.ofInt 7) (Q.add (Q.ofInt 7) h) := by unfold Q.le Q.add Q.ofInt; dsimp; omega
    exact Q.le_trans (Q.le_of_eqv hcap_eqv) h7ph
  · intro u v c huv
    have hle1_ok : Q.le (Q.add (absSlackWitnessX e u c) (absSlackWitnessX e v c)) Q.one →
        Q.le (Q.sub (Q.mul (weightQ u v) (Q.add (absSlackWitnessX e u c) (absSlackWitnessX e v c))) (absSlackOpt e h))
          (Q.add (weightQ u v) h) := by
      intro hs1
      let s := Q.add (absSlackWitnessX e u c) (absSlackWitnessX e v c)
      let w := weightQ u v
      let t := absSlackOpt e h
      change Q.le s Q.one at hs1
      change Q.le (Q.sub (Q.mul w s) t) (Q.add w h)
      have hs_int : s.num ≤ (s.den : Int) := by
        unfold Q.le Q.one at hs1; dsimp at hs1; simp only [Int.mul_one, Int.one_mul] at hs1; exact hs1
      have ht_int : 0 ≤ t.num := by
        have ht0 : Q.le Q.zero t := ht_nn
        unfold Q.le Q.zero at ht0; dsimp at ht0; simp only [Int.zero_mul, Int.mul_one] at ht0; exact ht0
      have hw_nn : 0 ≤ w.num := Int.natCast_nonneg _
      unfold Q.le Q.sub Q.mul Q.add; dsimp
      have h1 : w.num * s.num ≤ w.num * (s.den : Int) := Int.mul_le_mul_of_nonneg_left hs_int hw_nn
      have h2 : w.num * s.num * (t.den : Int) ≤ w.num * (s.den : Int) * (t.den : Int) :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
      have h3 : 0 ≤ t.num * ((w.den : Int) * (s.den : Int)) :=
        Int.mul_nonneg ht_int (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      have h4 : w.num * s.num * (t.den : Int) - t.num * ((w.den : Int) * (s.den : Int)) ≤
          w.num * (s.den : Int) * (t.den : Int) := by omega
      have h5 := Int.mul_le_mul_of_nonneg_right h4 (Int.mul_nonneg (Int.natCast_nonneg w.den) (Int.natCast_nonneg h.den))
      have h6 : 0 ≤ h.num * (w.den : Int) * ((w.den : Int) * (s.den : Int) * (t.den : Int)) :=
        Int.mul_nonneg (Int.mul_nonneg hh_nn (Int.natCast_nonneg _))
          (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
      rw [Int.add_mul]
      have eR : w.num * (h.den : Int) * ((w.den : Int) * (s.den : Int) * (t.den : Int)) =
          w.num * (s.den : Int) * (t.den : Int) * ((w.den : Int) * (h.den : Int)) := by ac_rfl
      rw [eR]; omega
    have hval_cases : ∀ w : Fin 175,
        (c = sol1Cluster w ∧ absSlackWitnessX e w c = Q.sub Q.one e) ∨
        (c ≠ sol1Cluster w ∧ Q.le (absSlackWitnessX e w c) e) := by
      intro w
      by_cases h1 : c = sol1Cluster w
      · left; exact ⟨h1, by unfold absSlackWitnessX; simp only [h1, ite_true]⟩
      · right
        refine ⟨h1, ?_⟩
        unfold absSlackWitnessX
        simp only [h1, ite_false]
        by_cases h2 : c.val = (sol1ClusterNat w.val + 1) % 25
        · simp only [h2, ite_true]; exact Q.le_refl e
        · simp only [h2, ite_false]; exact he
    have hee_le1 : Q.le (Q.add e e) Q.one := by
      unfold Q.le Q.add Q.one; dsimp; simp only [Int.mul_one, Int.one_mul]
      have : e.num * (e.den : Int) + e.num * (e.den : Int) = (2 * e.num) * (e.den : Int) := by
        rw [← Int.add_mul]; congr 1; omega
      rw [this]; exact Int.mul_le_mul_of_nonneg_right (Int.le_of_lt he_lt_half) (Int.le_of_lt hed)
    have h1me_e_le1 : Q.le (Q.add (Q.sub Q.one e) e) Q.one := by
      unfold Q.le Q.add Q.sub Q.one; dsimp; simp only [Int.one_mul, Int.mul_one]
      rw [Int.sub_mul]; omega
    have he_1me_le1 : Q.le (Q.add e (Q.sub Q.one e)) Q.one := by
      unfold Q.le Q.add Q.sub Q.one; dsimp; simp only [Int.one_mul, Int.mul_one]
      rw [Int.sub_mul]; omega
    cases hval_cases u with
    | inl hu =>
      cases hval_cases v with
      | inl hv =>
        rw [hu.2, hv.2]
        have hsame : sol1Cluster u = sol1Cluster v := hu.1.symm.trans hv.1
        have hwle : Q.le (weightQ u v) Q.T_opt := by
          have hsameN : sol1ClusterNat u.val = sol1ClusterNat v.val := congrArg Fin.val hsame
          have h1 : checkInterval 8 (u.val + 1) 175 (fun v => checkSol1Pair u.val v) = true :=
            checkInterval_sound 8 0 175 (fun u => checkInterval 8 (u + 1) 175 (fun v => checkSol1Pair u v))
              (by decide) sol1_pairs_checked u.val (Nat.zero_le _) u.isLt
          have hchk : checkSol1Pair u.val v.val = true :=
            checkInterval_sound 8 (u.val + 1) 175 (fun v => checkSol1Pair u.val v)
              (sub_175_le_256 u.val) h1 v.val huv v.isLt
          unfold checkSol1Pair at hchk
          have hsameb : (sol1ClusterNat u.val == sol1ClusterNat v.val) = true := nat_beq_true hsameN
          simp only [hsameb, ite_true] at hchk
          exact Q.le_T_opt_of_le_thresh (weightInt u v) (Nat.ble_eq.mp hchk)
        have h1m2e : Q.le Q.zero (Q.sub Q.one (Q.mulInt e 2)) := by
          unfold Q.le Q.zero Q.sub Q.one Q.mulInt; dsimp; omega
        exact Q.abs_slack_witness_pair_same (weightQ u v) e h hwle h1m2e
      | inr hv =>
        apply hle1_ok
        rw [hu.2]
        exact Q.le_trans (Q.add_le_add (Q.le_refl _) hv.2) h1me_e_le1
    | inr hu =>
      cases hval_cases v with
      | inl hv =>
        apply hle1_ok
        rw [hv.2]
        exact Q.le_trans (Q.add_le_add hu.2 (Q.le_refl _)) he_1me_le1
      | inr hv =>
        apply hle1_ok
        exact Q.le_trans (Q.add_le_add hu.2 hv.2) hee_le1

theorem kauru_abs_slack_exact_optimality (e h : Q)
    (he : Q.le Q.zero e) (hh : Q.le Q.zero h)
    (hsmall : Q.lt (Q.add (Q.mulInt e 175) h) Q.one) :
    (∀ (x : Fin 175 → Fin 25 → Q) (t : Q), AbsSlackFeasible e h x t → Q.le (absSlackOpt e h) t) ∧
    AbsSlackFeasible e h (absSlackWitnessX e) (absSlackOpt e h) :=
  ⟨kauru_abs_slack_lower_bound e h he hh hsmall, kauru_abs_slack_witness_feasible e h he hh hsmall⟩

theorem kauru_abs_slack_1e6_exact_val :
    Q.eqv (absSlackOpt ⟨1, 1000000, by decide⟩ ⟨1, 1000000, by decide⟩)
      ⟨6990064444343141, 5000000000000, by decide⟩ := by
  unfold absSlackOpt Q.eqv Q.sub Q.mul Q.T_opt Q.one Q.mulInt
  decide

theorem junkModel_swap_below_U_rejected :
    ¬ ValidFeasible swap11_54X ⟨1426308115399, 1000000000, by decide⟩ := by
  intro h
  have hle := kauru_separating_11_18_lower_bound swap11_54X ⟨1426308115399, 1000000000, by decide⟩ h kauru_swap11_54_separates_11_18
  have hfalse : ¬ Q.le Q.U_forced ⟨1426308115399, 1000000000, by decide⟩ := by
    unfold Q.le Q.U_forced; decide
  exact hfalse hle

theorem junkModel_abs_slack_below_opt_rejected :
    ¬ AbsSlackFeasible ⟨1, 1000000, by decide⟩ ⟨1, 1000000, by decide⟩
      (absSlackWitnessX ⟨1, 1000000, by decide⟩) ⟨6990064444343140, 5000000000000, by decide⟩ := by
  intro hf
  have hle := kauru_abs_slack_lower_bound ⟨1, 1000000, by decide⟩ ⟨1, 1000000, by decide⟩
    (by unfold Q.le Q.zero; decide) (by unfold Q.le Q.zero; decide)
    (by unfold Q.lt Q.add Q.mulInt Q.one; decide) _ _ hf
  have hfalse : ¬ Q.le (absSlackOpt ⟨1, 1000000, by decide⟩ ⟨1, 1000000, by decide⟩)
      ⟨6990064444343140, 5000000000000, by decide⟩ := by
    unfold absSlackOpt Q.le Q.sub Q.mul Q.T_opt Q.one Q.mulInt; decide
  exact hfalse hle

end Kauru
