-- RefinamientosResolucion.lean
-- Refinamientos de resolución.
-- Adaptación a Lean 4 del capítulo 8 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Clausulas
import LogicaEnLean.DavisPutnam
import LogicaEnLean.ResolucionProposicional
import LogicaEnLean.Verificacion

/-!
# Capítulo 8. Refinamientos de resolución

Se implementan los refinamientos de resolución positiva, negativa,
unitaria, por entrada y lineal.  Todos ellos comparten la misma
búsqueda sobre un conjunto de soporte y un conjunto de cláusulas ya
usadas; lo único que cambia es la función que calcula las resolventes
permitidas en cada paso.  En Lean 4 esa idea se expresa pasando dicha
función como argumento a `buscaInconsistencia`.
-/

open SintaxisSemantica
open SintaxisSemantica.Formula
open FormasNormales
open Clausulas
open DavisPutnam
open ResolucionProposicional

namespace RefinamientosResolucion

-- ---------------------------------------------------------------------
-- Búsqueda genérica de inconsistencia
-- ---------------------------------------------------------------------

/-- `buscaInconsistencia resolventesDe soporte usables` satura el
    conjunto de soporte usando la estrategia de resolventes indicada. -/
partial def buscaInconsistencia
    (resolventesDe : Clausula -> List Clausula -> List Clausula)
    (soporte usables : List Clausula) : Bool :=
  if soporte.isEmpty then false
  else if Logica.member [] soporte then true
  else
    let actual := soporte.head!
    let usables' := Logica.union [actual] usables
    let nuevas := (resolventesDe actual usables').filter
      (fun c => !esTautologia c &&
                !Logica.member c soporte &&
                !Logica.member c usables')
    let soporte' := Logica.union soporte.tail! nuevas
    buscaInconsistencia resolventesDe soporte' usables'

-- ---------------------------------------------------------------------
-- Resolución positiva
-- ---------------------------------------------------------------------

/-- `positivo l` se verifica si el literal `l` es positivo. -/
def positivo : Literal -> Bool
  | Atom _ => true
  | _ => false

/-- `positiva c` se verifica si todos los literales de `c` son
    positivos. -/
def positiva (c : Clausula) : Bool :=
  c.all positivo

/-- `resPosClausulaConjunto c cs` es el conjunto de las resolventes
    positivas de `c` con las cláusulas de `cs`. -/
def resPosClausulaConjunto (c : Clausula) (cs : List Clausula) :
    List Clausula :=
  if positiva c then
    resolventesClausulaConjunto c cs
  else
    unionGeneral ((cs.filter positiva).map (fun c1 => resolventes c c1))

/-- `esInconsistentePorResolucionPositiva cs` decide la inconsistencia
    de `cs` por resolución positiva. -/
def esInconsistentePorResolucionPositiva (cs : List Clausula) : Bool :=
  buscaInconsistencia resPosClausulaConjunto cs []

/-- `esValidaPorResolucionPositiva f` se verifica si `f` es válida por
    resolución positiva. -/
def esValidaPorResolucionPositiva (f : Formula) : Bool :=
  esInconsistentePorResolucionPositiva
    (eliminaTautologias (clausulas (Formula.Neg f)))

/-- `esConsecuenciaPorResolucionPositiva fs f` se verifica si `f` es
    consecuencia de `fs` por resolución positiva. -/
def esConsecuenciaPorResolucionPositiva (fs : List Formula)
    (f : Formula) : Bool :=
  esInconsistentePorResolucionPositiva
    (eliminaTautologias (clausulasConjunto (Formula.Neg f :: fs)))

-- ---------------------------------------------------------------------
-- Resolución negativa
-- ---------------------------------------------------------------------

/-- `negativo l` se verifica si el literal `l` es negativo. -/
def negativo : Literal -> Bool
  | Formula.Neg (Atom _) => true
  | _ => false

/-- `negativa c` se verifica si todos los literales de `c` son
    negativos. -/
def negativa (c : Clausula) : Bool :=
  c.all negativo

/-- `resNegClausulaConjunto c cs` es el conjunto de las resolventes
    negativas de `c` con las cláusulas de `cs`. -/
def resNegClausulaConjunto (c : Clausula) (cs : List Clausula) :
    List Clausula :=
  if negativa c then
    resolventesClausulaConjunto c cs
  else
    unionGeneral ((cs.filter negativa).map (fun c1 => resolventes c c1))

/-- `esInconsistentePorResolucionNegativa cs` decide la inconsistencia
    de `cs` por resolución negativa. -/
def esInconsistentePorResolucionNegativa (cs : List Clausula) : Bool :=
  buscaInconsistencia resNegClausulaConjunto cs []

/-- `esValidaPorResolucionNegativa f` se verifica si `f` es válida por
    resolución negativa. -/
def esValidaPorResolucionNegativa (f : Formula) : Bool :=
  esInconsistentePorResolucionNegativa
    (eliminaTautologias (clausulas (Formula.Neg f)))

/-- `esConsecuenciaPorResolucionNegativa fs f` se verifica si `f` es
    consecuencia de `fs` por resolución negativa. -/
def esConsecuenciaPorResolucionNegativa (fs : List Formula)
    (f : Formula) : Bool :=
  esInconsistentePorResolucionNegativa
    (eliminaTautologias (clausulasConjunto (Formula.Neg f :: fs)))

-- ---------------------------------------------------------------------
-- Resolución unitaria
-- ---------------------------------------------------------------------

/-- `unitaria c` se verifica si la cláusula `c` es unitaria. -/
def unitaria (c : Clausula) : Bool :=
  c.length == 1

/-- `resUniClausulaConjunto c cs` es el conjunto de las resolventes
    unitarias de `c` con las cláusulas de `cs`. -/
def resUniClausulaConjunto (c : Clausula) (cs : List Clausula) :
    List Clausula :=
  if unitaria c then
    resolventesClausulaConjunto c cs
  else
    unionGeneral ((cs.filter unitaria).map (fun c1 => resolventes c c1))

/-- `esInconsistentePorResolucionUnidad cs` decide la inconsistencia de
    `cs` por resolución unitaria. -/
def esInconsistentePorResolucionUnidad (cs : List Clausula) : Bool :=
  buscaInconsistencia resUniClausulaConjunto cs []

/-- `esValidaPorResolucionUnidad f` se verifica si `f` es válida por
    resolución unitaria. -/
def esValidaPorResolucionUnidad (f : Formula) : Bool :=
  esInconsistentePorResolucionUnidad
    (eliminaTautologias (clausulas (Formula.Neg f)))

/-- `esConsecuenciaPorResolucionUnidad fs f` se verifica si `f` es
    consecuencia de `fs` por resolución unitaria. -/
def esConsecuenciaPorResolucionUnidad (fs : List Formula)
    (f : Formula) : Bool :=
  esInconsistentePorResolucionUnidad
    (clausulasConjunto (Formula.Neg f :: fs))

-- ---------------------------------------------------------------------
-- Resolución por entrada
-- ---------------------------------------------------------------------

/-- `resEntClausulaConjunto ent c cs` es el conjunto de las resolventes
    por entrada de `c` con `cs`, siendo `ent` el conjunto de entrada. -/
def resEntClausulaConjunto (ent : List Clausula) (c : Clausula)
    (cs : List Clausula) : List Clausula :=
  if Logica.member c ent then
    resolventesClausulaConjunto c cs
  else
    unionGeneral ((cs.filter (fun c1 => Logica.member c1 ent)).map
      (fun c1 => resolventes c c1))

/-- `esInconsistentePorResolucionEntrada ent cs` decide la
    inconsistencia de `cs` por resolución por entrada con conjunto de
    entrada `ent`. -/
def esInconsistentePorResolucionEntrada (ent cs : List Clausula) : Bool :=
  buscaInconsistencia (resEntClausulaConjunto ent) cs []

/-- `esValidaPorResolucionEntrada f` se verifica si `f` es válida por
    resolución por entrada. -/
def esValidaPorResolucionEntrada (f : Formula) : Bool :=
  let cs := eliminaTautologias (clausulas (Formula.Neg f))
  esInconsistentePorResolucionEntrada cs cs

/-- `esConsecuenciaPorResolucionEntrada fs f` se verifica si `f` es
    consecuencia de `fs` por resolución por entrada. -/
def esConsecuenciaPorResolucionEntrada (fs : List Formula)
    (f : Formula) : Bool :=
  let cs := eliminaTautologias (clausulasConjunto (Formula.Neg f :: fs))
  esInconsistentePorResolucionEntrada cs cs

-- ---------------------------------------------------------------------
-- Resolución lineal
-- ---------------------------------------------------------------------

/-- `esInconsistentePorResolucionLineal cs c` se verifica si `cs` es
    inconsistente por resolución lineal a partir de `c`. -/
partial def esInconsistentePorResolucionLineal (cs : List Clausula)
    (c : Clausula) : Bool :=
  if cs.isEmpty then false
  else if c.isEmpty then true
  else
    (resolventesClausulaConjunto c cs).any (fun c1 =>
      !Logica.member c1 (c :: cs) &&
      esInconsistentePorResolucionLineal (c :: cs) c1)

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosRefinamientosResolucion : List Verificacion.Check :=
  [ Verificacion.check "positivo ej 1" (positivo p == true),
    Verificacion.check "positivo ej 2" (positivo (no p) == false),
    Verificacion.check "positiva ej 1" (positiva [p, q] == true),
    Verificacion.check "positiva ej 2" (positiva [p, no q] == false),
    Verificacion.check "resPosClausulaConjunto ej 1"
      (resPosClausulaConjunto [no p, q] [[p, q], [p, r], [no q, s]] ==
        [[q], [q, r]]),
    Verificacion.check "esInconsistentePorResolucionPositiva ej 1"
      (esInconsistentePorResolucionPositiva [[p], [no p, q], [no q]] ==
        true),
    Verificacion.check "esInconsistentePorResolucionPositiva ej 2"
      (esInconsistentePorResolucionPositiva [[p], [no p, q]] == false),
    Verificacion.check "esInconsistentePorResolucionPositiva ej 3"
      (esInconsistentePorResolucionPositiva
        [[p, q], [p, r], [no q, no r], [no p]] == true),
    Verificacion.check "esValidaPorResolucionPositiva ej 1"
      (esValidaPorResolucionPositiva (p ==> p) == true),
    Verificacion.check "esValidaPorResolucionPositiva ej 2"
      (esValidaPorResolucionPositiva ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esValidaPorResolucionPositiva ej 3"
      (esValidaPorResolucionPositiva (p ==> q) == false),
    Verificacion.check "esConsecuenciaPorResolucionPositiva ej 1"
      (esConsecuenciaPorResolucionPositiva [p ==> q, q ==> r] (p ==> r) ==
        true),
    Verificacion.check "esConsecuenciaPorResolucionPositiva ej 2"
      (esConsecuenciaPorResolucionPositiva [p ==> q, q ==> r] (p <--> r) ==
        false),
    Verificacion.check "negativo ej 1" (negativo p == false),
    Verificacion.check "negativo ej 2" (negativo (no p) == true),
    Verificacion.check "negativa ej 1" (negativa [no p, no q] == true),
    Verificacion.check "negativa ej 2" (negativa [p, no q] == false),
    Verificacion.check "resNegClausulaConjunto ej 1"
      (resNegClausulaConjunto [no p, q] [[p, q], [p, r], [no q, s]] == []),
    Verificacion.check "resNegClausulaConjunto ej 2"
      (resNegClausulaConjunto [no p, q] [[p, q], [p, r], [no q, no s]] ==
        [[no p, no s]]),
    Verificacion.check "esInconsistentePorResolucionNegativa ej 1"
      (esInconsistentePorResolucionNegativa [[p], [no p, q], [no q]] ==
        true),
    Verificacion.check "esInconsistentePorResolucionNegativa ej 2"
      (esInconsistentePorResolucionNegativa [[p], [no p, q]] == false),
    Verificacion.check "esInconsistentePorResolucionNegativa ej 3"
      (esInconsistentePorResolucionNegativa
        [[p, q], [p, r], [no q, no r], [no p]] == true),
    Verificacion.check "esValidaPorResolucionNegativa ej 1"
      (esValidaPorResolucionNegativa (p ==> p) == true),
    Verificacion.check "esValidaPorResolucionNegativa ej 2"
      (esValidaPorResolucionNegativa ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esValidaPorResolucionNegativa ej 3"
      (esValidaPorResolucionNegativa (p ==> q) == false),
    Verificacion.check "esConsecuenciaPorResolucionNegativa ej 1"
      (esConsecuenciaPorResolucionNegativa [p ==> q, q ==> r] (p ==> r) ==
        true),
    Verificacion.check "unitaria ej 1" (unitaria [p] == true),
    Verificacion.check "unitaria ej 2" (unitaria [no p] == true),
    Verificacion.check "unitaria ej 3" (unitaria [p, q] == false),
    Verificacion.check "resUniClausulaConjunto ej 1"
      (resUniClausulaConjunto [no p, q] [[p, q], [p, r], [no q, s]] == []),
    Verificacion.check "resUniClausulaConjunto ej 2"
      (resUniClausulaConjunto [no p, q] [[p, q], [p, r], [no q]] ==
        [[no p]]),
    Verificacion.check "esInconsistentePorResolucionUnidad ej 1"
      (esInconsistentePorResolucionUnidad [[p], [no p, q], [no q]] == true),
    Verificacion.check "esInconsistentePorResolucionUnidad ej 2"
      (esInconsistentePorResolucionUnidad [[p], [no p, q]] == false),
    Verificacion.check "esInconsistentePorResolucionUnidad ej 3"
      (esInconsistentePorResolucionUnidad
        [[p, q], [p, r], [no q, no r], [no p]] == true),
    Verificacion.check "esValidaPorResolucionUnidad ej 1"
      (esValidaPorResolucionUnidad (p ==> p) == true),
    Verificacion.check "esValidaPorResolucionUnidad ej 2"
      (esValidaPorResolucionUnidad ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esValidaPorResolucionUnidad ej 3"
      (esValidaPorResolucionUnidad (p ==> q) == false),
    Verificacion.check "esConsecuenciaPorResolucionUnidad ej 1"
      (esConsecuenciaPorResolucionUnidad [p ==> q, q ==> r] (p ==> r) ==
        true),
    Verificacion.check "resEntClausulaConjunto ej 1"
      (resEntClausulaConjunto [] [no p, q] [[p, q], [p, r], [no q, s]] ==
        []),
    Verificacion.check "resEntClausulaConjunto ej 2"
      (resEntClausulaConjunto [[p, r]] [no p, q]
        [[p, q], [p, r], [no q, s]] == [[q, r]]),
    Verificacion.check "esInconsistentePorResolucionEntrada ej 1"
      (esInconsistentePorResolucionEntrada [] [[p], [no p, q], [no q]] ==
        false),
    Verificacion.check "esInconsistentePorResolucionEntrada ej 2"
      (esInconsistentePorResolucionEntrada [[p], [no p, q], [no q]]
        [[p], [no p, q], [no q]] == true),
    Verificacion.check "esInconsistentePorResolucionEntrada ej 3"
      (esInconsistentePorResolucionEntrada [[p], [no p, q]]
        [[p], [no p, q]] == false),
    Verificacion.check "esValidaPorResolucionEntrada ej 1"
      (esValidaPorResolucionEntrada (p ==> p) == true),
    Verificacion.check "esValidaPorResolucionEntrada ej 2"
      (esValidaPorResolucionEntrada ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esValidaPorResolucionEntrada ej 3"
      (esValidaPorResolucionEntrada (p ==> q) == false),
    Verificacion.check "esConsecuenciaPorResolucionEntrada ej 1"
      (esConsecuenciaPorResolucionEntrada [p ==> q, q ==> r] (p ==> r) ==
        true),
    Verificacion.check "esInconsistentePorResolucionLineal ej 1"
      (esInconsistentePorResolucionLineal
        [[no p, q], [p, no q], [no p, no q]] [p, q] == true) ]

def verificaRefinamientosResolucion : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosRefinamientosResolucion

end RefinamientosResolucion
