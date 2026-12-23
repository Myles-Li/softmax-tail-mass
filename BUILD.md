# Rebuild the preprint

The source loads the [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This is an independent manuscript. The style does not imply submission, acceptance or endorsement.

Use the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) in the same directory as the main source. The distribution omits the style. Download it from that pinned URL or use the explicit download option below. Preserve LF line endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The upstream file retains its own notices. The MIT terms in STYLE-LICENSE apply to the local helper scripts and blank starter only.

The v1.4 paper uses [paper.tex](paper.tex) with an inline bibliography. Its title block and PDF metadata have no author. The tested engine is Tectonic 0.17.0. Install Tectonic on PATH and use Python 3.11 or newer. In the manuscript directory run the following commands.

~~~sh
python -m pip install -r requirements.txt
python -B build.py --fetch-style --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
~~~

The optional Python packages are used only by the PDF checker. The build script downloads the style only when requested and missing. It checks the SHA-256 before saving a download and before every build. Tectonic fetches missing TeX components on first use. With the verified style already present and a populated TeX cache, run `python -B build.py --cached --output rebuilt.pdf` offline.

The default build timestamp is `SOURCE_DATE_EPOCH=1797984000`. A different environment setting, TeX bundle or engine may change the PDF bytes. The distributed [PDF](paper.pdf) is listed in [SHA256SUMS](SHA256SUMS). To check a rebuild, compare its SHA-256 with that entry and inspect the rendered pages. Expect 13 pages, Theorem 1, equations (1) through (5), the two cases in Section 2.2, Table 1, the verification boundary in Section 10.2, the kernel certificate in Section 11 and the references. Use the LaTeX source to copy formulas, since PDF text extraction may change mathematical symbols.

The script puts intermediate files in a fresh, automatically disposed build directory. A failed build does not replace the previous PDF. Check any TeX warnings and inspect each page, especially wide equations, proofs, figures, citations and page breaks. The checker tests common PDF problems and cannot validate the mathematics or all visible text.
