-- VerificaTodo.lean
-- Verificación de todos los programas.
-- Adaptación a Lean 4 del apéndice A de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Clausulas
import LogicaEnLean.TablerosSemanticos
import LogicaEnLean.Secuentes
import LogicaEnLean.DavisPutnam
import LogicaEnLean.ResolucionProposicional
import LogicaEnLean.RefinamientosResolucion
import LogicaEnLean.ProgramacionLogicaProposicional
import LogicaEnLean.Unificacion
import LogicaEnLean.Prolog

namespace VerificaTodo

/-- Lista de módulos junto con la acción que ejecuta sus ejemplos. -/
def modulos : List (Prod String (IO (Prod Nat Nat))) :=
  [ ("SintaxisSemantica",
      SintaxisSemantica.verificaSintaxisSemantica),
    ("FormasNormales",
      FormasNormales.verificaFormasNormales),
    ("Clausulas",
      Clausulas.verificaClausulas),
    ("TablerosSemanticos",
      TablerosSemanticos.verificaTablerosSemanticos),
    ("Secuentes",
      Secuentes.verificaSecuentes),
    ("DavisPutnam",
      DavisPutnam.verificaDavisPutnam),
    ("ResolucionProposicional",
      ResolucionProposicional.verificaResolucionProposicional),
    ("RefinamientosResolucion",
      RefinamientosResolucion.verificaRefinamientosResolucion),
    ("ProgramacionLogicaProposicional",
      ProgramacionLogicaProposicional.verificaProgramacionLogicaProposicional),
    ("Unificacion",
      Unificacion.verificaUnificacion),
    ("Prolog",
      Prolog.verificaProlog) ]

/-- `verificaTodo` ejecuta los ejemplos de todos los módulos y muestra el
    resumen global. -/
def verificaTodo : IO Unit := do
  let mut totalCasos := 0
  let mut totalFallos := 0
  for (nombre, accion) in modulos do
    IO.println s!"== {nombre} =="
    let (casos, fallos) <- accion
    totalCasos := totalCasos + casos
    totalFallos := totalFallos + fallos
  IO.println s!"Total: Casos: {totalCasos}  Fallos: {totalFallos}"

end VerificaTodo
