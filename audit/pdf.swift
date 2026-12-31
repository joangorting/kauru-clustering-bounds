// Extract page-delimited visible text, document attributes, link annotations and XMP.
import Foundation
import PDFKit
import CoreGraphics

func reject() -> Never {
    FileHandle.standardError.write(Data("invalid or unreadable PDF\n".utf8))
    exit(1)
}
for file in CommandLine.arguments.dropFirst() {
    let url = URL(fileURLWithPath: file)
    guard let pdf = PDFDocument(url: url), !pdf.isLocked, pdf.pageCount > 0,
          let doc = pdf.documentRef, let catalog = doc.catalog else { reject() }
    for i in 0..<pdf.pageCount {
        guard let page = pdf.page(at: i), let text = page.string, !text.isEmpty else { reject() }
        print(text)
        print("\u{0C}", terminator: "")
    }
    print("\n=== PDF_META ===")
    for (key, value) in pdf.documentAttributes ?? [:] {
        print(key, value)
    }
    var stream: CGPDFStreamRef?
    var format = CGPDFDataFormat.raw
    if CGPDFDictionaryGetStream(catalog, "Metadata", &stream), let stream = stream {
        guard let data = CGPDFStreamCopyData(stream, &format),
              let xml = String(data: data as Data, encoding: .utf8) else { reject() }
        print(xml)
    }
    for i in 0..<pdf.pageCount {
        if let page = pdf.page(at: i) {
            for link in page.annotations {
                print(link.contents ?? "", link.url?.absoluteString ?? "")
            }
        }
    }
}
