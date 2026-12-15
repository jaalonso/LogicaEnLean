# Lógica en Lean 4

Adaptación a **Lean 4** del libro *Lógica en Haskell* de José A. Alonso
Jiménez (Universidad de Sevilla, 2007) y de sus programas.

El proyecto contiene:

- El código Lean 4 de los once capítulos del libro en `LogicaEnLean/`.
- El libro transformado en LaTeX y en PDF: `libro/Logica_en_Lean.tex` y
  `libro/Logica_en_Lean.pdf`.
- La verificación de todos los ejemplos del libro mediante
  `lake exe logica` (334 casos, 0 fallos).

Los seis primeros capítulos siguen la revisión del código publicada por
el autor en el repositorio `jaalonso/Logica-en-Haskell`; los cinco
restantes se traducen de los ficheros incluidos en el libro original.

## Cómo compilar y verificar

```bash
lake build        # compila todos los módulos Lean 4
lake exe logica   # ejecuta todos los ejemplos y muestra el resumen
```

La salida de la verificación se guarda también en
`libro/salida_verificacion.txt`.

Para compilar el libro:

```bash
cd libro
make              # regenera la salida de verificación y el PDF
```

o directamente:

```bash
cd libro
latexmk -pdf Logica_en_Lean.tex
```

## Estructura de los módulos

| Módulo Lean | Capítulo del libro |
|---|---|
| `LogicaEnLean/SintaxisSemantica.lean` | 1. Sintaxis y semántica de la lógica proposicional |
| `LogicaEnLean/FormasNormales.lean` | 2. Formas normales y cláusulas |
| `LogicaEnLean/Clausulas.lean` | 3. Cláusulas |
| `LogicaEnLean/TablerosSemanticos.lean` | 4. Tableros semánticos proposicionales |
| `LogicaEnLean/Secuentes.lean` | 5. Cálculo de secuentes proposicionales |
| `LogicaEnLean/DavisPutnam.lean` | 6. El procedimiento de Davis y Putnam |
| `LogicaEnLean/ResolucionProposicional.lean` | 7. Resolución proposicional |
| `LogicaEnLean/RefinamientosResolucion.lean` | 8. Refinamientos de resolución |
| `LogicaEnLean/ProgramacionLogicaProposicional.lean` | 9. Programación lógica proposicional |
| `LogicaEnLean/Unificacion.lean` | 10. Unificación de términos de primer orden |
| `LogicaEnLean/Prolog.lean` | 11. Implementación de Prolog |
| `LogicaEnLean/Verificacion.lean` | Apéndice A. Infraestructura de verificación |
| `LogicaEnLean/VerificaTodo.lean` | Apéndice A. Verificación de todos los programas |
| `LogicaEnLean/Basicos.lean` | Apéndice C. Librería auxiliar de listas y listas perezosas |

## Decisiones principales de la traducción

- El tipo de fórmulas proposicionales se llama `Formula` porque `Prop`
  está reservado en Lean 4 para el universo de proposiciones.
- La implicación se escribe `==>` (no `-->`, porque `--` inicia un
  comentario en Lean 4) y la equivalencia `<-->`.
- Las funciones de `Data.List` usadas en el libro se implementan en
  `LogicaEnLean.Basicos` conservando el orden de resultados de Haskell.
- Las búsquedas y algoritmos con recursión no estructural usan
  `partial def`; los casos imposibles usan `panic!`.
- Para las respuestas infinitas de Prolog se define `Logica.LazyList`,
  que reproduce la evaluación perezosa de Haskell mediante `Thunk`.
- La verificación con `Test.HUnit` se sustituye por listas de casos
  `Verificacion.Check` y la función `Verificacion.verifica`.

## Licencia y créditos

El libro, los ejemplos y los algoritmos originales son de José A.
Alonso Jiménez. Esta obra derivada se distribuye bajo la licencia
Creative Commons Reconocimiento–NoComercial–CompartirIgual 2.5 Spain,
la misma del original. El texto legal completo está en el fichero
[`LICENSE`](LICENSE).
