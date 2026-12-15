-- ProgramacionLogicaProposicional.lean
-- Programación lógica proposicional.
-- Adaptación a Lean 4 del capítulo 9 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Clausulas
import LogicaEnLean.Verificacion

/-!
# Capítulo 9. Programación lógica proposicional

Un programa lógico proposicional es una lista de secuentes
`(cabeza, cuerpo)` que representan cláusulas definidas
`cabeza /\ cuerpo1 /\ ... /\ cuerpok`.  Se estudian dos semánticas: la
semántica declarativa (base de Herbrand, modelos de Herbrand y menor
modelo) y la semántica operacional (resolución SLD).
-/

open SintaxisSemantica
open SintaxisSemantica.Formula
open FormasNormales
open Clausulas

namespace ProgramacionLogicaProposicional

-- ---------------------------------------------------------------------
-- Secuentes y programas
-- ---------------------------------------------------------------------

/-- Un secuente proposicional es un par formado por un átomo (cabeza) y
    una cláusula (cuerpo). -/
abbrev Secuente := Prod Formula Clausula

/-- `cabeza s` es la cabeza del secuente `s`. -/
def cabeza (s : Secuente) : Formula := s.1

/-- `cuerpo s` es el cuerpo del secuente `s`. -/
def cuerpo (s : Secuente) : Clausula := s.2

/-- `creaSecuente x y` es el secuente de cabeza `x` y cuerpo `y`. -/
def creaSecuente (x : Formula) (y : Clausula) : Secuente := (x, y)

/-- Un programa es una lista de secuentes. -/
abbrev Programa := List Secuente

def programa1 : Programa :=
  [(p, [q, r]), (p, [s]), (r, []), (q, []), (p1, [s]), (p2, [s])]

def programa2 : Programa :=
  [(p, [q]), (q, [])]

def programa3 : Programa :=
  [(p, [r]), (p, [])]

-- ---------------------------------------------------------------------
-- Transformación de secuentes a cláusulas
-- ---------------------------------------------------------------------

/-- `secuente2Clausula s` es la cláusula correspondiente al secuente
    `s`: la cabeza y las negaciones de los literales del cuerpo. -/
def secuente2Clausula (s : Secuente) : Clausula :=
  s.1 :: (s.2.map complementario)

-- ---------------------------------------------------------------------
-- Semántica declarativa
-- ---------------------------------------------------------------------

/-- `baseDeHerbrand prog` es la base de Herbrand del programa `prog`. -/
def baseDeHerbrand (prog : Programa) : Interpretacion :=
  simbolosProposicionalesConjuntoClausula (prog.map secuente2Clausula)

/-- `modelosDeHerbrand prog` es el conjunto de los modelos de Herbrand
    del programa `prog`. -/
def modelosDeHerbrand (prog : Programa) : List Interpretacion :=
  modelosConjuntoClausulas (prog.map secuente2Clausula)

/-- `menorModeloDeHerbrand prog` es el menor modelo de Herbrand del
    programa `prog`. -/
def menorModeloDeHerbrand (prog : Programa) : Interpretacion :=
  let modelos := modelosDeHerbrand prog
  match modelos with
  | [] => []
  | x :: xs => xs.foldl (fun acc y => Logica.intersect acc y) x

-- ---------------------------------------------------------------------
-- Semántica de punto fijo
-- ---------------------------------------------------------------------

/-- `subconjunto xs ys` se verifica si `xs` es subconjunto de `ys`. -/
def subconjunto {X : Type} [DecidableEq X] (xs ys : List X) : Bool :=
  xs.all (fun x => Logica.member x ys)

/-- `consecuenciasInmediatas prog i` es el conjunto de átomos que son
    consecuencia inmediata de `prog` e `i`. -/
def consecuenciasInmediatas (prog : Programa) (i : Interpretacion) :
    Interpretacion :=
  prog.filterMap (fun s =>
    if subconjunto (cuerpo s) i then some (cabeza s) else none)

/-- `menorPuntoFijo' prog i` itera el operador de consecuencias
    inmediatas hasta alcanzar el punto fijo. -/
partial def menorPuntoFijo' (prog : Programa) (i : Interpretacion) :
    Interpretacion :=
  let consecuencias := consecuenciasInmediatas prog i
  if consecuencias == i then i
  else menorPuntoFijo' prog consecuencias

/-- `menorPuntoFijo prog` es el menor punto fijo del programa `prog`. -/
def menorPuntoFijo (prog : Programa) : Interpretacion :=
  menorPuntoFijo' prog []

-- ---------------------------------------------------------------------
-- Resolución SLD
-- ---------------------------------------------------------------------

/-- Un objetivo es una lista de literales. -/
abbrev Objetivo := List Literal

/-- `sldResolvente o s` es la resolvente SLD del objetivo `o` con el
    secuente `s`. -/
def sldResolvente (o : Objetivo) (s : Secuente) : Objetivo :=
  cuerpo s ++ o.tail!

/-- `pruebaPorSLD_Resolucion prog o` se verifica si el objetivo `o` es
    demostrable por resolución SLD a partir de `prog`. -/
partial def pruebaPorSLD_Resolucion (prog : Programa) (o : Objetivo) :
    Bool :=
  if o.isEmpty then true
  else
    (prog.filter (fun s => cabeza s == o.head!)).any
      (fun s => pruebaPorSLD_Resolucion prog (sldResolvente o s))

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosProgramacionLogicaProposicional : List Verificacion.Check :=
  [ Verificacion.check "cabeza ej 1" (cabeza (p, [q, r]) == p),
    Verificacion.check "cuerpo ej 1" (cuerpo (p, [q, r]) == [q, r]),
    Verificacion.check "creaSecuente ej 1"
      (creaSecuente p [q, r] == (p, [q, r])),
    Verificacion.check "secuente2Clausula ej 1"
      (secuente2Clausula (p, [q, no r]) == [p, no q, r]),
    Verificacion.check "secuente2Clausula ej 2"
      (secuente2Clausula (p, [q, r]) == [p, no q, no r]),
    Verificacion.check "secuente2Clausula ej 3"
      (secuente2Clausula (p, []) == [p]),
    Verificacion.check "baseDeHerbrand ej 1"
      (baseDeHerbrand programa1 == [p, q, r, s, p1, p2]),
    Verificacion.check "modelosDeHerbrand ej 1"
      (modelosDeHerbrand programa1 ==
        [[p, q, r, s, p1, p2], [p, q, r, p1, p2], [p, q, r, p1],
         [p, q, r, p2], [p, q, r]]),
    Verificacion.check "menorModeloDeHerbrand ej 1"
      (menorModeloDeHerbrand programa1 == [p, q, r]),
    Verificacion.check "subconjunto ej 1"
      (subconjunto [1, 3] [3, 2, 1] == true),
    Verificacion.check "subconjunto ej 2"
      (subconjunto [1, 3, 5] [3, 2, 1] == false),
    Verificacion.check "consecuenciasInmediatas ej 1"
      (consecuenciasInmediatas programa1 [] == [r, q]),
    Verificacion.check "consecuenciasInmediatas ej 2"
      (consecuenciasInmediatas programa1 [r, q] == [p, r, q]),
    Verificacion.check "consecuenciasInmediatas ej 3"
      (consecuenciasInmediatas programa1 [p, r, q] == [p, r, q]),
    Verificacion.check "menorPuntoFijo ej 1"
      (menorPuntoFijo programa1 == [p, r, q]),
    Verificacion.check "sldResolvente ej 1"
      (sldResolvente [q, r] (q, [p, s]) == [p, s, r]),
    Verificacion.check "pruebaPorSLD_Resolucion ej 1"
      (pruebaPorSLD_Resolucion programa1 [p] == true),
    Verificacion.check "pruebaPorSLD_Resolucion ej 2"
      (pruebaPorSLD_Resolucion ((p, [s]) :: programa1) [p] == true),
    Verificacion.check "pruebaPorSLD_Resolucion ej 3"
      (pruebaPorSLD_Resolucion programa2 [p] == true),
    Verificacion.check "pruebaPorSLD_Resolucion ej 4"
      (pruebaPorSLD_Resolucion programa2 [r] == false),
    Verificacion.check "pruebaPorSLD_Resolucion ej 5"
      (pruebaPorSLD_Resolucion programa3 [p] == true) ]

def verificaProgramacionLogicaProposicional : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosProgramacionLogicaProposicional

end ProgramacionLogicaProposicional
