all: Logica_en_Lean.pdf

salida_verificacion.txt: FORCE
	cd .. && lake exe logica > libro/salida_verificacion.txt

Logica_en_Lean.pdf: Logica_en_Lean.tex resumen_Lean.tex licenciaCC.tex salida_verificacion.txt $(wildcard ../LogicaEnLean/*.lean)
	latexmk -pdf -interaction=nonstopmode -halt-on-error Logica_en_Lean.tex

clean:
	latexmk -C
	rm -f Logica_en_Lean.pdf

.PHONY: all clean FORCE
