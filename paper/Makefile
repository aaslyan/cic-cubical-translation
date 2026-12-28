PDFLATEX ?= pdflatex
BIBTEX   ?= bibtex
TARGET   := main

.PHONY: all pdf clean check

all: pdf

pdf: $(TARGET).pdf

$(TARGET).pdf: $(TARGET).tex refs.bib sec1.tex sec2.tex sec3.tex sec4.tex sec5.tex sec6.tex sec7.tex sec8.tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error $(TARGET).tex
	$(BIBTEX) $(TARGET)
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error $(TARGET).tex
	$(PDFLATEX) -interaction=nonstopmode -halt-on-error $(TARGET).tex

check: $(TARGET).pdf
	@echo "=== Checking $(TARGET).log for errors, warnings, and overfull hboxes ==="
	@grep -E "^!|LaTeX Warning: Reference|LaTeX Warning: Citation|There were undefined|Overfull \\\\hbox" $(TARGET).log || echo "LOG CLEAN"
	@if command -v pdfinfo >/dev/null 2>&1; then pdfinfo $(TARGET).pdf | grep -E "Pages:|Page size:"; fi

clean:
	rm -f $(TARGET).aux $(TARGET).bbl $(TARGET).blg $(TARGET).log $(TARGET).out $(TARGET).toc $(TARGET).fdb_latexmk $(TARGET).fls $(TARGET).synctex.gz
