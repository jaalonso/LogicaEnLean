-- DavisPutnam.lean
-- El procedimiento de Davis y Putnam.
-- Adaptación a Lean 4 del capítulo 6 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Clausulas
import LogicaEnLean.Verificacion

/-!
# Capítulo 6. El procedimiento de Davis y Putnam

Se implementa el procedimiento de decisión de inconsistencia de
Davis-Putnam para conjuntos de cláusulas: eliminación de tautologías,
propagación de cláusulas unitarias, eliminación de literales puros y
bifurcación.
-/

open SintaxisSemantica
open SintaxisSemantica.Formula
open FormasNormales
open Clausulas

namespace DavisPutnam

-- ---------------------------------------------------------------------
-- Eliminación de tautologías
-- ---------------------------------------------------------------------

/-- `esTautologia c` se verifica si la cláusula `c` contiene un literal
    y su complementario. -/
def esTautologia (c : Clausula) : Bool :=
  c.any (fun l => Logica.member (complementario l) c)

/-- `eliminaTautologias cs` elimina las cláusulas tautológicas de `cs`. -/
def eliminaTautologias (cs : List Clausula) : List Clausula :=
  cs.filter (fun c => !esTautologia c)

-- ---------------------------------------------------------------------
-- Eliminación de cláusulas unitarias
-- ---------------------------------------------------------------------

/-- `esUnitaria c` se verifica si la cláusula `c` es unitaria. -/
def esUnitaria (c : Clausula) : Bool :=
  c.length == 1

/-- `eliminaClausulaUnitaria l cs` reduce `cs` usando la cláusula
    unitaria `[l]`: se eliminan las cláusulas que contienen `l` y se
    borra el literal complementario en las demás. -/
def eliminaClausulaUnitaria (l : Literal) (cs : List Clausula) :
    List Clausula :=
  cs.filterMap (fun c =>
    if Logica.member l c then none
    else some (Logica.deleteFirst (complementario l) c))

/-- `clausulaUnitaria cs` es la primera cláusula unitaria de `cs`, si
    existe. -/
def clausulaUnitaria : List Clausula -> Option Literal
  | [] => none
  | c :: cs => if esUnitaria c then some c.head! else clausulaUnitaria cs

/-- `eliminaClausulasUnitarias cs` aplica repetidamente la eliminación
    de cláusulas unitarias a `cs`. -/
partial def eliminaClausulasUnitarias (cs : List Clausula) :
    List Clausula :=
  if Logica.member [] cs then cs
  else
    match clausulaUnitaria cs with
    | none => cs
    | some l => eliminaClausulasUnitarias (eliminaClausulaUnitaria l cs)

-- ---------------------------------------------------------------------
-- Eliminación de literales puros
-- ---------------------------------------------------------------------

/-- `literales cs` es el conjunto de los literales que aparecen en `cs`. -/
def literales (cs : List Clausula) : List Literal :=
  unionGeneral cs

/-- `esLiteralPuro l cs` se verifica si `l` es un literal puro en `cs`:
    su complementario no aparece en ninguna cláusula. -/
def esLiteralPuro (l : Literal) (cs : List Clausula) : Bool :=
  cs.all (fun c => !Logica.member (complementario l) c)

/-- `eliminaLiteralPuro l cs` elimina las cláusulas que contienen `l`. -/
def eliminaLiteralPuro (l : Literal) (cs : List Clausula) :
    List Clausula :=
  cs.filter (fun c => !Logica.member l c)

/-- `literalesPuros cs` es la lista de los literales puros de `cs`. -/
def literalesPuros (cs : List Clausula) : List Literal :=
  (literales cs).filter (fun l => esLiteralPuro l cs)

/-- `eliminaLiteralesPuros cs` elimina repetidamente literales puros de
    `cs`. -/
partial def eliminaLiteralesPuros (cs : List Clausula) :
    List Clausula :=
  let lp := literalesPuros cs
  if lp.isEmpty then cs
  else eliminaLiteralesPuros (eliminaLiteralPuro lp.head! cs)

-- ---------------------------------------------------------------------
-- Bifurcación
-- ---------------------------------------------------------------------

/-- `bifurcacion cs l` bifurca `cs` según el literal `l`. -/
def bifurcacion (cs : List Clausula) (l : Literal) :
    Prod (List Clausula) (List Clausula) :=
  let l' := complementario l
  let sin := cs.filter (fun c => !Logica.member l c && !Logica.member l' c)
  let izq := (cs.filterMap (fun c =>
    if Logica.member l c then some (Logica.deleteFirst l c) else none)) ++ sin
  let der := (cs.filterMap (fun c =>
    if Logica.member l' c then some (Logica.deleteFirst l' c) else none)) ++ sin
  (izq, der)

-- ---------------------------------------------------------------------
-- Algoritmo de inconsistencia de Davis y Putnam
-- ---------------------------------------------------------------------

/-- `tieneClausulasUnitarias cs` se verifica si `cs` tiene alguna
    cláusula unitaria. -/
def tieneClausulasUnitarias (cs : List Clausula) : Bool :=
  (clausulaUnitaria cs).isSome

/-- `tieneLiteralesPuros cs` se verifica si `cs` tiene algún literal
    puro. -/
def tieneLiteralesPuros (cs : List Clausula) : Bool :=
  !(literalesPuros cs).isEmpty

/-- `esInconsistentePorDP' cs` decide la inconsistencia de `cs` mediante
    el procedimiento de Davis y Putnam. -/
partial def esInconsistentePorDP' (cs : List Clausula) : Bool :=
  if cs.isEmpty then false
  else if Logica.member [] cs then true
  else if tieneClausulasUnitarias cs then
    esInconsistentePorDP' (eliminaClausulasUnitarias cs)
  else if tieneLiteralesPuros cs then
    esInconsistentePorDP' (eliminaLiteralesPuros cs)
  else
    let l := cs.head!.head!
    let (s1, s2) := bifurcacion cs l
    esInconsistentePorDP' s1 && esInconsistentePorDP' s2

/-- `esInconsistentePorDP cs` decide la inconsistencia de `cs` eliminando
    primero las tautologías. -/
def esInconsistentePorDP (cs : List Clausula) : Bool :=
  esInconsistentePorDP' (eliminaTautologias cs)

-- ---------------------------------------------------------------------
-- Decisión de validez y de consecuencia
-- ---------------------------------------------------------------------

/-- `esValidaPorDP f` se verifica si `f` es válida mediante el
    procedimiento de Davis y Putnam. -/
def esValidaPorDP (f : Formula) : Bool :=
  esInconsistentePorDP (clausulas (Formula.Neg f))

/-- `esConsecuenciaPorDP fs f` se verifica si `f` es consecuencia de
    `fs` mediante el procedimiento de Davis y Putnam. -/
def esConsecuenciaPorDP (fs : List Formula) (f : Formula) : Bool :=
  esInconsistentePorDP (clausulasConjunto (Formula.Neg f :: fs))

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosDavisPutnam : List Verificacion.Check :=
  [ Verificacion.check "esTautologia ej 1"
      (esTautologia [p, q, no p] == true),
    Verificacion.check "esTautologia ej 2"
      (esTautologia [p, q, no r] == false),
    Verificacion.check "esTautologia ej 3"
      (esTautologia [] == false),
    Verificacion.check "eliminaTautologias ej 1"
      (eliminaTautologias [[p, q], [p, q, no p]] == [[p, q]]),
    Verificacion.check "esUnitaria ej 1" (esUnitaria [p] == true),
    Verificacion.check "esUnitaria ej 2" (esUnitaria [no p] == true),
    Verificacion.check "esUnitaria ej 3" (esUnitaria [p, q] == false),
    Verificacion.check "eliminaClausulaUnitaria ej 1"
      (eliminaClausulaUnitaria (no p)
        [[p, q, no r], [p, no q], [no p], [r]] ==
        [[q, no r], [no q], [r]]),
    Verificacion.check "eliminaClausulaUnitaria ej 2"
      (eliminaClausulaUnitaria (no q) [[q, no r], [no q], [r]] ==
        [[no r], [r]]),
    Verificacion.check "eliminaClausulaUnitaria ej 3"
      (eliminaClausulaUnitaria (no r) [[no r], [r], [p]] ==
        [[], [p]]),
    Verificacion.check "clausulaUnitaria ej 1"
      (clausulaUnitaria [[p, q], [p], [no q]] == some p),
    Verificacion.check "clausulaUnitaria ej 2"
      (clausulaUnitaria [[p, q], [p, no q]] == none),
    Verificacion.check "eliminaClausulasUnitarias ej 1"
      (eliminaClausulasUnitarias [[p, q, no r], [p, no q], [no p],
        [r], [u]] == [[], [u]]),
    Verificacion.check "eliminaClausulasUnitarias ej 2"
      (eliminaClausulasUnitarias [[p, q], [no q], [no p, q, no r]] == []),
    Verificacion.check "eliminaClausulasUnitarias ej 3"
      (eliminaClausulasUnitarias [[no p, q], [p], [r, u]] == [[r, u]]),
    Verificacion.check "literales ej 1"
      (literales [[p, q], [p, q, no p]] == [p, q, no p]),
    Verificacion.check "esLiteralPuro ej 1"
      (esLiteralPuro p [[p, q], [p, no q], [r, q], [r, no q]] == true),
    Verificacion.check "esLiteralPuro ej 2"
      (esLiteralPuro q [[p, q], [p, no q], [r, q], [r, no q]] == false),
    Verificacion.check "eliminaLiteralPuro ej 1"
      (eliminaLiteralPuro p [[p, q], [p, no q], [r, q], [r, no q]] ==
        [[r, q], [r, no q]]),
    Verificacion.check "eliminaLiteralPuro ej 2"
      (eliminaLiteralPuro r [[r, q], [r, no q]] == []),
    Verificacion.check "literalesPuros ej 1"
      (literalesPuros [[p, q], [p, no q], [r, q], [r, no q]] == [p, r]),
    Verificacion.check "eliminaLiteralesPuros ej 1"
      (eliminaLiteralesPuros [[p, q], [p, no q], [r, q], [r, no q]] ==
        []),
    Verificacion.check "eliminaLiteralesPuros ej 2"
      (eliminaLiteralesPuros [[p, q], [r, no s], [no r, s]] ==
        [[r, no s], [no r, s]]),
    Verificacion.check "bifurcacion ej 1"
      (bifurcacion [[p, no q], [no p, q], [q, no r], [no q, no r]] p ==
        ([[no q], [q, no r], [no q, no r]],
         [[q], [q, no r], [no q, no r]])),
    Verificacion.check "tieneClausulasUnitarias ej 1"
      (tieneClausulasUnitarias [[p, q], [p], [no q]] == true),
    Verificacion.check "tieneClausulasUnitarias ej 2"
      (tieneClausulasUnitarias [[p, q], [p, no q]] == false),
    Verificacion.check "tieneLiteralesPuros ej 1"
      (tieneLiteralesPuros [[p, q], [p, no q], [r, q], [r, no q]] == true),
    Verificacion.check "tieneLiteralesPuros ej 2"
      (tieneLiteralesPuros [[p, q], [no p, no q], [no r, q], [r, no q]] ==
        false),
    Verificacion.check "esInconsistentePorDP ej 1"
      (esInconsistentePorDP [[p, q], [p, q, no p]] == false),
    Verificacion.check "esInconsistentePorDP ej 2"
      (esInconsistentePorDP [[p, q, no r], [p, no q], [no p], [r], [u]] ==
        true),
    Verificacion.check "esInconsistentePorDP ej 3"
      (esInconsistentePorDP [[p, q], [no q], [no p, q, no r]] == false),
    Verificacion.check "esInconsistentePorDP ej 4"
      (esInconsistentePorDP [[no p, q], [p], [r, u]] == false),
    Verificacion.check "esInconsistentePorDP ej 5"
      (esInconsistentePorDP [[p, q], [p, no q], [r, q], [r, no q]] ==
        false),
    Verificacion.check "esInconsistentePorDP ej 6"
      (esInconsistentePorDP [[p, q], [r, no s], [no r, s]] == false),
    Verificacion.check "esInconsistentePorDP ej 7"
      (esInconsistentePorDP [[p, no q], [no p, q], [q, no r], [no q, no r]] ==
        false),
    Verificacion.check "esValidaPorDP ej 1"
      (esValidaPorDP (p ==> p) == true),
    Verificacion.check "esValidaPorDP ej 2"
      (esValidaPorDP ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esValidaPorDP ej 3"
      (esValidaPorDP (p ==> q) == false),
    Verificacion.check "esConsecuenciaPorDP ej 1"
      (esConsecuenciaPorDP [p ==> q, q ==> r] (p ==> r) == true),
    Verificacion.check "esConsecuenciaPorDP ej 2"
      (esConsecuenciaPorDP [p] (p /\ q) == false) ]

def verificaDavisPutnam : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosDavisPutnam

end DavisPutnam
