-- TablerosSemanticos.lean
-- Tableros semánticos proposicionales.
-- Adaptación a Lean 4 del capítulo 4 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Verificacion

/-!
# Capítulo 4. Tableros semánticos proposicionales

Se implementa el método de los tableros semánticos.  Las fórmulas se
clasifican en dobles negaciones, fórmulas alfa (no ramifican) y
fórmulas beta (ramifican).  A partir de ellas se calculan los modelos
de un conjunto de fórmulas y se decide la validez y la consecuencia
lógica.
-/

open SintaxisSemantica
open SintaxisSemantica.Formula
open FormasNormales

namespace TablerosSemanticos

-- ---------------------------------------------------------------------
-- Notación uniforme
-- ---------------------------------------------------------------------

/-- `dobleNegacion f` se verifica si `f` es una doble negación. -/
def dobleNegacion : Formula -> Bool
  | Formula.Neg (Formula.Neg _) => true
  | _ => false

/-- `alfa f` se verifica si `f` es una fórmula alfa (no ramifica). -/
def alfa : Formula -> Bool
  | Conj _ _ => true
  | Formula.Neg (Impl _ _) => true
  | Formula.Neg (Disj _ _) => true
  | _ => false

/-- `beta f` se verifica si `f` es una fórmula beta (ramifica). -/
def beta : Formula -> Bool
  | Disj _ _ => true
  | Impl _ _ => true
  | Formula.Neg (Conj _ _) => true
  | Equi _ _ => true
  | Formula.Neg (Equi _ _) => true
  | _ => false

/-- `componentes f` es la lista de componentes de la fórmula `f`. -/
def componentes : Formula -> List Formula
  | Formula.Neg (Formula.Neg f) => [f]
  | Conj f g => [f, g]
  | Formula.Neg (Impl f g) => [f, Formula.Neg g]
  | Formula.Neg (Disj f g) => [Formula.Neg f, Formula.Neg g]
  | Disj f g => [f, g]
  | Impl f g => [Formula.Neg f, g]
  | Formula.Neg (Conj f g) => [Formula.Neg f, Formula.Neg g]
  | Equi f g => [Conj f g, Conj (Formula.Neg f) (Formula.Neg g)]
  | Formula.Neg (Equi f g) =>
      [Conj f (Formula.Neg g), Conj (Formula.Neg f) g]
  | _ => panic! "Imposible: componentes"

-- ---------------------------------------------------------------------
-- Modelos mediante tableros
-- ---------------------------------------------------------------------

/-- `conjuntoDeLiterales fs` se verifica si `fs` es un conjunto de
    literales. -/
def conjuntoDeLiterales (fs : List Formula) : Bool :=
  fs.all literal

/-- `tieneContradiccion fs` se verifica si `fs` contiene una fórmula y
    su negación. -/
def tieneContradiccion (fs : List Formula) : Bool :=
  fs.any (fun f => Logica.member (Formula.Neg f) fs)

/-- `expansionDN fs f` expande `fs` mediante la doble negación `f`. -/
def expansionDN (fs : List Formula) (f : Formula) : List (List Formula) :=
  [Logica.union (componentes f) (Logica.deleteFirst f fs)]

/-- `expansionAlfa fs f` expande `fs` mediante la fórmula alfa `f`. -/
def expansionAlfa (fs : List Formula) (f : Formula) :
    List (List Formula) :=
  [Logica.union (componentes f) (Logica.deleteFirst f fs)]

/-- `expansionBeta fs f` expande `fs` mediante la fórmula beta `f`. -/
def expansionBeta (fs : List Formula) (f : Formula) :
    List (List Formula) :=
  (componentes f).map
    (fun g => Logica.union [g] (Logica.deleteFirst f fs))

/-- `sucesores fs` es la lista de sucesores de `fs`. -/
partial def sucesores (fs : List Formula) : List (List Formula) :=
  let dns := fs.filter dobleNegacion
  if !dns.isEmpty then
    expansionDN fs dns.head!
  else
    let alfas := fs.filter alfa
    if !alfas.isEmpty then
      expansionAlfa fs alfas.head!
    else
      let betas := fs.filter beta
      if !betas.isEmpty then
        expansionBeta fs betas.head!
      else
        panic! "Imposible: sucesores"

/-- `modelosTab fs` es el conjunto de los modelos de `fs` calculados
    mediante el método de tableros semánticos. -/
partial def modelosTab (fs : List Formula) : List (List Formula) :=
  if tieneContradiccion fs then []
  else if conjuntoDeLiterales fs then [fs]
  else unionGeneral ((sucesores fs).map modelosTab)

/-- `subconjunto xs ys` se verifica si `xs` es subconjunto de `ys`. -/
def subconjunto {X : Type} [DecidableEq X] (xs ys : List X) : Bool :=
  xs.all (fun x => Logica.member x ys)

/-- `modelosGenerales fs` es el conjunto de los modelos generales de
    `fs` calculados mediante tableros semánticos. -/
def modelosGenerales (fs : List Formula) : List (List Formula) :=
  let modelos := modelosTab fs
  modelos.filter (fun gs =>
    ((Logica.deleteFirst gs modelos).filter
      (fun hs => subconjunto hs gs)).isEmpty)

-- ---------------------------------------------------------------------
-- Teoremas y consecuencia por tableros
-- ---------------------------------------------------------------------

/-- `esTeoremaPorTableros f` se verifica si `f` es un teorema según el
    método de tableros semánticos. -/
def esTeoremaPorTableros (f : Formula) : Bool :=
  (modelosTab [Formula.Neg f]).isEmpty

/-- `esDeduciblePorTableros fs f` se verifica si `f` es consecuencia de
    `fs` según el método de tableros semánticos. -/
def esDeduciblePorTableros (fs : List Formula) (f : Formula) : Bool :=
  (modelosTab (Formula.Neg f :: fs)).isEmpty

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosTablerosSemanticos : List Verificacion.Check :=
  [ Verificacion.check "dobleNegacion ej 1"
      (dobleNegacion (no (no p)) == true),
    Verificacion.check "dobleNegacion ej 2"
      (dobleNegacion (no (p ==> q)) == false),
    Verificacion.check "componentes ej 1"
      (componentes (p /\ q ==> r) == [no (p /\ q), r]),
    Verificacion.check "componentes ej 2"
      (componentes (no (p /\ q ==> r)) == [(p /\ q), no r]),
    Verificacion.check "conjuntoDeLiterales ej 1"
      (conjuntoDeLiterales [p ==> q, no r, r /\ s, p] == false),
    Verificacion.check "conjuntoDeLiterales ej 2"
      (conjuntoDeLiterales [p, no q, r] == true),
    Verificacion.check "tieneContradiccion ej 1"
      (tieneContradiccion [r, p /\ q, s, no (p /\ q)] == true),
    Verificacion.check "expansionDN ej 1"
      (expansionDN [p, no (no q), r] (no (no q)) == [[q, p, r]]),
    Verificacion.check "expansionAlfa ej 1"
      (expansionAlfa [q, (p1 /\ p2), r] (p1 /\ p2) ==
        [[p1, p2, q, r]]),
    Verificacion.check "expansionBeta ej 1"
      (expansionBeta [q, (p1 \/ p2), r] (p1 \/ p2) ==
        [[p1, q, r], [p2, q, r]]),
    Verificacion.check "sucesores ej 1"
      (sucesores [q \/ s, no (no r), p1 /\ p2] ==
        [[r, (q \/ s), (p1 /\ p2)]]),
    Verificacion.check "sucesores ej 2"
      (sucesores [r, (q \/ s), (p1 /\ p2)] ==
        [[p1, p2, r, (q \/ s)]]),
    Verificacion.check "sucesores ej 3"
      (sucesores [p1, p2, r, (q \/ s)] ==
        [[q, p1, p2, r], [s, p1, p2, r]]),
    Verificacion.check "modelosTab ej 1"
      (modelosTab [p ==> q, no (q ==> p)] ==
        [[no p, q], [q, no p]]),
    Verificacion.check "modelosTab ej 2"
      (modelosTab [p ==> q, no q ==> no p] ==
        [[q, no p], [no p], [q], [no p, q]]),
    Verificacion.check "subconjunto ej 1"
      (subconjunto [1, 3] [3, 2, 1] == true),
    Verificacion.check "subconjunto ej 2"
      (subconjunto [1, 3, 5] [3, 2, 1] == false),
    Verificacion.check "modelosGenerales ej 1"
      (modelosGenerales [p ==> q, no q ==> no p] == [[no p], [q]]),
    Verificacion.check "esTeoremaPorTableros ej 1"
      (esTeoremaPorTableros (p ==> p) == true),
    Verificacion.check "esTeoremaPorTableros ej 2"
      (esTeoremaPorTableros (p ==> q) == false),
    Verificacion.check "esDeduciblePorTableros ej 1"
      (esDeduciblePorTableros [p ==> q, q ==> r] (p ==> r) == true),
    Verificacion.check "esDeduciblePorTableros ej 2"
      (esDeduciblePorTableros [p ==> q, q ==> r] (p <--> r) == false) ]

def verificaTablerosSemanticos : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosTablerosSemanticos

end TablerosSemanticos
