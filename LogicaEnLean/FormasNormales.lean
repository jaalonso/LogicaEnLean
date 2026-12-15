-- FormasNormales.lean
-- Formas normales de fórmulas proposicionales.
-- Adaptación a Lean 4 del capítulo 2 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.Verificacion

/-!
# Capítulo 2. Formas normales y cláusulas

En este módulo se calculan formas equivalentes de una fórmula
proposicional: forma normal negativa (FNN), forma normal conjuntiva
(FNC) y forma normal disyuntiva (FND).

Observación sobre la traducción: en Haskell la implicación se escribe
`-->`, pero en Lean 4 la secuencia `--` comienza un comentario de línea.
Por eso en el código Lean la implicación se representa con el operador
`==>` y la equivalencia con `<-->`.
-/

open SintaxisSemantica
open SintaxisSemantica.Formula

namespace FormasNormales

-- ---------------------------------------------------------------------
-- Equivalencia lógica
-- ---------------------------------------------------------------------

/-- `esEquivalente f g` se verifica si `f` y `g` son lógicamente
    equivalentes. -/
def esEquivalente (f g : Formula) : Bool :=
  esValida (f <--> g)

-- ---------------------------------------------------------------------
-- Transformación a forma normal negativa
-- ---------------------------------------------------------------------

/-- `eliminaEquivalencias f` elimina las equivalencias de `f`
    sustituyéndolas por conjunciones de implicaciones. -/
def eliminaEquivalencias : Formula -> Formula
  | Atom a => Atom a
  | Formula.Neg f => Formula.Neg (eliminaEquivalencias f)
  | Conj f g => Conj (eliminaEquivalencias f) (eliminaEquivalencias g)
  | Disj f g => Disj (eliminaEquivalencias f) (eliminaEquivalencias g)
  | Impl f g => Impl (eliminaEquivalencias f) (eliminaEquivalencias g)
  | Equi f g =>
      Conj (Impl (eliminaEquivalencias f) (eliminaEquivalencias g))
           (Impl (eliminaEquivalencias g) (eliminaEquivalencias f))

/-- `eliminaImplicaciones f` elimina las implicaciones de `f`.
    Se supone que `f` no tiene equivalencias. -/
def eliminaImplicaciones : Formula -> Formula
  | Atom a => Atom a
  | Formula.Neg f => Formula.Neg (eliminaImplicaciones f)
  | Conj f g => Conj (eliminaImplicaciones f) (eliminaImplicaciones g)
  | Disj f g => Disj (eliminaImplicaciones f) (eliminaImplicaciones g)
  | Impl f g => Disj (Formula.Neg (eliminaImplicaciones f)) (eliminaImplicaciones g)
  | Equi _ _ => panic! "Imposible: eliminaImplicaciones"

mutual
  /-- `interiorizaNegacion f` lleva las negaciones hasta los átomos.
      Se supone que `f` no tiene equivalencias ni implicaciones. -/
  partial def interiorizaNegacion : Formula -> Formula
    | Atom a => Atom a
    | Formula.Neg f => interiorizaNegacionAux f
    | Conj f g => Conj (interiorizaNegacion f) (interiorizaNegacion g)
    | Disj f g => Disj (interiorizaNegacion f) (interiorizaNegacion g)
    | Impl _ _ => panic! "Imposible: interiorizaNegacion"
    | Equi _ _ => panic! "Imposible: interiorizaNegacion"

  /-- Caso auxiliar de `interiorizaNegacion` cuando la negación se aplica
      a una fórmula compuesta. -/
  partial def interiorizaNegacionAux : Formula -> Formula
    | Atom a => Formula.Neg (Atom a)
    | Formula.Neg f => interiorizaNegacion f
    | Conj f g =>
        Disj (interiorizaNegacionAux f) (interiorizaNegacionAux g)
    | Disj f g =>
        Conj (interiorizaNegacionAux f) (interiorizaNegacionAux g)
    | Impl _ _ => panic! "Imposible: interiorizaNegacionAux"
    | Equi _ _ => panic! "Imposible: interiorizaNegacionAux"
end

/-- `formaNormalNegativa f` es una fórmula equivalente a `f` en forma
    normal negativa. -/
def formaNormalNegativa (f : Formula) : Formula :=
  interiorizaNegacion (eliminaImplicaciones (eliminaEquivalencias f))

-- ---------------------------------------------------------------------
-- Literales
-- ---------------------------------------------------------------------

/-- `literal f` se verifica si `f` es un literal (un átomo o su
    negación). -/
def literal : Formula -> Bool
  | Atom _ => true
  | Formula.Neg (Atom _) => true
  | _ => false

/-- Un literal es simplemente una fórmula atómica o negada. -/
abbrev Literal := Formula

/-- `complementario l` es el literal complementario de `l`. -/
def complementario : Literal -> Literal
  | Atom a => Formula.Neg (Atom a)
  | Formula.Neg (Atom a) => Atom a
  | _ => panic! "Imposible: complementario"

/-- `literalesFormulaFNN f` es el conjunto de literales de la fórmula
    `f` en forma normal negativa. -/
def literalesFormulaFNN : Formula -> List Literal
  | Disj f g => Logica.union (literalesFormulaFNN f) (literalesFormulaFNN g)
  | Conj f g => Logica.union (literalesFormulaFNN f) (literalesFormulaFNN g)
  | f => [f]

-- ---------------------------------------------------------------------
-- Transformación a forma normal conjuntiva
-- ---------------------------------------------------------------------

/-- `tieneConj f` se verifica si `f` contiene alguna conjunción. -/
def tieneConj : Formula -> Bool
  | Conj _ _ => true
  | Disj f g => tieneConj f || tieneConj g
  | _ => false

/-- `interiorizaDisyuncion f` distribuye las disyunciones sobre las
    conjunciones. Se supone que `f` está en forma normal negativa. -/
partial def interiorizaDisyuncion : Formula -> Formula
  | Disj (Conj f1 f2) g =>
      interiorizaDisyuncion
        (Conj (Disj (interiorizaDisyuncion f1) (interiorizaDisyuncion g))
              (Disj (interiorizaDisyuncion f2) (interiorizaDisyuncion g)))
  | Disj f (Conj g1 g2) =>
      interiorizaDisyuncion
        (Conj (Disj (interiorizaDisyuncion f) (interiorizaDisyuncion g1))
              (Disj (interiorizaDisyuncion f) (interiorizaDisyuncion g2)))
  | Conj f g =>
      Conj (interiorizaDisyuncion f) (interiorizaDisyuncion g)
  | Disj f g =>
      if tieneConj (Disj f g) then
        interiorizaDisyuncion
          (Disj (interiorizaDisyuncion f) (interiorizaDisyuncion g))
      else Disj (interiorizaDisyuncion f) (interiorizaDisyuncion g)
  | f => f

/-- `formaNormalConjuntiva f` es una fórmula equivalente a `f` en forma
    normal conjuntiva. -/
def formaNormalConjuntiva (f : Formula) : Formula :=
  interiorizaDisyuncion (formaNormalNegativa f)

-- ---------------------------------------------------------------------
-- Transformación a forma normal disyuntiva
-- ---------------------------------------------------------------------

/-- `interiorizaConjuncion f` distribuye las conjunciones sobre las
    disyunciones. Se supone que `f` está en forma normal negativa. -/
partial def interiorizaConjuncion : Formula -> Formula
  | Conj (Disj f1 f2) g =>
      interiorizaConjuncion
        (Disj (Conj (interiorizaConjuncion f1) (interiorizaConjuncion g))
              (Conj (interiorizaConjuncion f2) (interiorizaConjuncion g)))
  | Conj f (Disj g1 g2) =>
      interiorizaConjuncion
        (Disj (Conj (interiorizaConjuncion f) (interiorizaConjuncion g1))
              (Conj (interiorizaConjuncion f) (interiorizaConjuncion g2)))
  | Disj f g =>
      Disj (interiorizaConjuncion f) (interiorizaConjuncion g)
  | f => f

/-- `formaNormalDisyuntiva f` es una fórmula equivalente a `f` en forma
    normal disyuntiva. -/
def formaNormalDisyuntiva (f : Formula) : Formula :=
  interiorizaConjuncion (formaNormalNegativa f)

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosFormasNormales : List Verificacion.Check :=
  [ Verificacion.check "esEquivalente ej 1"
      (esEquivalente (p <--> q) ((p ==> q) /\ (q ==> p)) == true),
    Verificacion.check "esEquivalente ej 2"
      (esEquivalente (p ==> q) ((no p) \/ q) == true),
    Verificacion.check "esEquivalente ej 3"
      (esEquivalente (p /\ q) (no ((no p) \/ (no q))) == true),
    Verificacion.check "esEquivalente ej 4"
      (esEquivalente (p \/ q) (no ((no p) /\ (no q))) == true),
    Verificacion.check "eliminaEquivalencias ej 1"
      (eliminaEquivalencias (p <--> q) == ((p ==> q) /\ (q ==> p))),
    Verificacion.check "eliminaEquivalencias ej 2"
      (eliminaEquivalencias ((p <--> q) /\ (q <--> r)) ==
        (((p ==> q) /\ (q ==> p)) /\ ((q ==> r) /\ (r ==> q)))),
    Verificacion.check "eliminaImplicaciones ej 1"
      (eliminaImplicaciones (p ==> q) == (no p \/ q)),
    Verificacion.check "eliminaImplicaciones ej 2"
      (eliminaImplicaciones (eliminaEquivalencias (p <--> q)) ==
        ((no p \/ q) /\ (no q \/ p))),
    Verificacion.check "interiorizaNegacion ej 1"
      (interiorizaNegacion (no (no p)) == p),
    Verificacion.check "interiorizaNegacion ej 2"
      (interiorizaNegacion (no (p /\ q)) == (no p \/ no q)),
    Verificacion.check "interiorizaNegacion ej 3"
      (interiorizaNegacion (no (p \/ q)) == (no p /\ no q)),
    Verificacion.check "interiorizaNegacion ej 4"
      (interiorizaNegacion (no (no (p \/ q))) == (p \/ q)),
    Verificacion.check "interiorizaNegacion ej 5"
      (interiorizaNegacion (no ((no p) \/ q)) == (p /\ no q)),
    Verificacion.check "formaNormalNegativa ej 1"
      (formaNormalNegativa (p <--> q) == ((no p \/ q) /\ (no q \/ p))),
    Verificacion.check "formaNormalNegativa ej 2"
      (formaNormalNegativa ((p \/ (no q)) ==> r) == ((no p /\ q) \/ r)),
    Verificacion.check "formaNormalNegativa ej 3"
      (formaNormalNegativa ((p /\ (q ==> r)) ==> s) ==
        ((no p \/ (q /\ no r)) \/ s)),
    Verificacion.check "literal ej 1" (literal p == true),
    Verificacion.check "literal ej 2" (literal (no p) == true),
    Verificacion.check "literal ej 3" (literal (no (p ==> q)) == false),
    Verificacion.check "complementario ej 1" (complementario p == no p),
    Verificacion.check "complementario ej 2" (complementario (no p) == p),
    Verificacion.check "literalesFormulaFNN ej 1"
      (literalesFormulaFNN (p \/ ((no q) \/ r)) == [p, no q, r]),
    Verificacion.check "literalesFormulaFNN ej 2"
      (literalesFormulaFNN p == [p]),
    Verificacion.check "literalesFormulaFNN ej 3"
      (literalesFormulaFNN (no p) == [no p]),
    Verificacion.check "interiorizaDisyuncion ej 1"
      (interiorizaDisyuncion (p \/ (q /\ r)) == ((p \/ q) /\ (p \/ r))),
    Verificacion.check "interiorizaDisyuncion ej 2"
      (interiorizaDisyuncion ((p /\ q) \/ r) == ((p \/ r) /\ (q \/ r))),
    Verificacion.check "formaNormalConjuntiva ej 1"
      (formaNormalConjuntiva (p /\ (q ==> r)) == (p /\ (no q \/ r))),
    Verificacion.check "formaNormalConjuntiva ej 2"
      (formaNormalConjuntiva (no (p /\ (q ==> r))) ==
        ((no p \/ q) /\ (no p \/ no r))),
    Verificacion.check "formaNormalConjuntiva ej 3"
      (formaNormalConjuntiva (no (p <--> r)) ==
        (((p \/ r) /\ (p \/ no p)) /\ ((no r \/ r) /\ (no r \/ no p)))),
    Verificacion.check "interiorizaConjuncion ej 1"
      (interiorizaConjuncion (p /\ (q \/ r)) == ((p /\ q) \/ (p /\ r))),
    Verificacion.check "interiorizaConjuncion ej 2"
      (interiorizaConjuncion ((p \/ q) /\ r) == ((p /\ r) \/ (q /\ r))),
    Verificacion.check "formaNormalDisyuntiva ej 1"
      (formaNormalDisyuntiva (p /\ (q ==> r)) ==
        ((p /\ no q) \/ (p /\ r))),
    Verificacion.check "formaNormalDisyuntiva ej 2"
      (formaNormalDisyuntiva (no (p /\ (q ==> r))) ==
        (no p \/ (q /\ no r))) ]

def verificaFormasNormales : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosFormasNormales

end FormasNormales
