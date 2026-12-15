-- ResolucionProposicional.lean
-- Resolución proposicional.
-- Adaptación a Lean 4 del capítulo 7 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Clausulas
import LogicaEnLean.DavisPutnam
import LogicaEnLean.Verificacion

/-!
# Capítulo 7. Resolución proposicional

Se define la resolvente de dos cláusulas respecto de un literal y el
método de resolución para decidir la inconsistencia de un conjunto de
cláusulas.  A partir de él se deciden la validez de fórmulas y la
consecuencia lógica.
-/

open SintaxisSemantica
open SintaxisSemantica.Formula
open FormasNormales
open Clausulas
open DavisPutnam

namespace ResolucionProposicional

-- ---------------------------------------------------------------------
-- Resolventes
-- ---------------------------------------------------------------------

/-- `resolvente c1 c2 l` es la resolvente de las cláusulas `c1` y `c2`
    respecto del literal `l`. -/
def resolvente (c1 c2 : Clausula) (l : Literal) : Clausula :=
  Logica.union (Logica.deleteFirst l c1)
              (Logica.deleteFirst (complementario l) c2)

/-- `resolventes c1 c2` es la lista de resolventes de `c1` y `c2`. -/
def resolventes (c1 c2 : Clausula) : List Clausula :=
  c1.filterMap (fun l =>
    if Logica.member (complementario l) c2 then
      some (resolvente c1 c2 l)
    else none)

/-- `resolventesClausulaConjunto c cs` es el conjunto de resolventes de
    `c` con las cláusulas de `cs`. -/
def resolventesClausulaConjunto (c : Clausula) (cs : List Clausula) :
    List Clausula :=
  unionGeneral (cs.map (fun c1 => resolventes c c1))

-- ---------------------------------------------------------------------
-- Decisión de inconsistencia por resolución
-- ---------------------------------------------------------------------

/-- `esInconsistentePorResolucion' soporte usables` implementa la
    saturación por resolución. -/
partial def esInconsistentePorResolucion' (soporte usables : List Clausula) :
    Bool :=
  if soporte.isEmpty then false
  else if Logica.member [] soporte then true
  else
    let actual := soporte.head!
    let usables' := Logica.union [actual] usables
    let nuevas := (resolventesClausulaConjunto actual usables').filter
      (fun c => !esTautologia c &&
                !Logica.member c soporte &&
                !Logica.member c usables')
    let soporte' := Logica.union soporte.tail! nuevas
    esInconsistentePorResolucion' soporte' usables'

/-- `esInconsistentePorResolucion cs` se verifica si `cs` es
    inconsistente mediante resolución. -/
def esInconsistentePorResolucion (cs : List Clausula) : Bool :=
  esInconsistentePorResolucion' cs []

-- ---------------------------------------------------------------------
-- Validez y consecuencia mediante resolución
-- ---------------------------------------------------------------------

/-- `esValidaPorResolucion f` se verifica si `f` es válida mediante
    resolución. -/
def esValidaPorResolucion (f : Formula) : Bool :=
  esInconsistentePorResolucion
    (eliminaTautologias (clausulas (Formula.Neg f)))

/-- `esConsecuenciaPorResolucion fs f` se verifica si `f` es
    consecuencia de `fs` mediante resolución. -/
def esConsecuenciaPorResolucion (fs : List Formula) (f : Formula) : Bool :=
  esInconsistentePorResolucion
    (eliminaTautologias (clausulasConjunto (Formula.Neg f :: fs)))

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosResolucionProposicional : List Verificacion.Check :=
  [ Verificacion.check "resolvente ej 1"
      (resolvente [no p, q] [no q, r] q == [no p, r]),
    Verificacion.check "resolvente ej 2"
      (resolvente [no p, no q] [q, r] (no q) == [no p, r]),
    Verificacion.check "resolvente ej 3"
      (resolvente [no p, q] [no p, no q] q == [no p]),
    Verificacion.check "resolventes ej 1"
      (resolventes [no p, q] [p, no q] == [[q, no q], [no p, p]]),
    Verificacion.check "resolventes ej 2"
      (resolventes [no p, q] [p, q] == [[q]]),
    Verificacion.check "resolventesClausulaConjunto ej 1"
      (resolventesClausulaConjunto [no p, q]
        [[p, q], [p, r], [no q, s]] == [[q], [q, r], [no p, s]]),
    Verificacion.check "esInconsistentePorResolucion ej 1"
      (esInconsistentePorResolucion [[p], [no p, q], [no q]] == true),
    Verificacion.check "esInconsistentePorResolucion ej 2"
      (esInconsistentePorResolucion [[p], [no p, q]] == false),
    Verificacion.check "esInconsistentePorResolucion ej 3"
      (esInconsistentePorResolucion
        [[p, q], [no p, q], [p, no q], [no p, no q]] == true),
    Verificacion.check "esInconsistentePorResolucion ej 4"
      (esInconsistentePorResolucion
        [[p, q], [p, r], [no q, no r], [no p]] == true),
    Verificacion.check "esValidaPorResolucion ej 1"
      (esValidaPorResolucion (p ==> p) == true),
    Verificacion.check "esValidaPorResolucion ej 2"
      (esValidaPorResolucion ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esValidaPorResolucion ej 3"
      (esValidaPorResolucion (p ==> q) == false),
    Verificacion.check "esConsecuenciaPorResolucion ej 1"
      (esConsecuenciaPorResolucion [p ==> q, q ==> r] (p ==> r) == true),
    Verificacion.check "esConsecuenciaPorResolucion ej 2"
      (esConsecuenciaPorResolucion [p ==> q, q ==> r] (p <--> r) == false) ]

def verificaResolucionProposicional : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosResolucionProposicional

end ResolucionProposicional
