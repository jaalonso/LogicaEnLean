-- SintaxisSemantica.lean
-- Lógica proposicional: sintaxis y semántica
-- Adaptación a Lean 4 del capítulo 1 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.Verificacion

/-!
# Capítulo 1. Sintaxis y semántica de la lógica proposicional

En este módulo se implementa la sintaxis y la semántica de las fórmulas
proposicionales.  La traducción a Lean 4 conserva la estructura de
ejercicios del libro original, pero usa las construcciones propias de
Lean: tipos inductivos, definiciones por patrones, instancias de
`ToString`, `DecidableEq` y `Ord`.

Una diferencia importante con Haskell: en Lean `Prop` es el nombre del
universo de proposiciones (el tipo de los enunciados que se pueden
demostrar).  Por eso el tipo de las fórmulas proposicionales se llama
aquí `Formula`.
-/

namespace SintaxisSemantica

-- ---------------------------------------------------------------------
-- Gramática de fórmulas proposicionales
-- ---------------------------------------------------------------------

/-- Un símbolo proposicional es una cadena de caracteres. -/
abbrev SimboloProposicional := String

/-- Fórmulas proposicionales: átomos, negación, conjunción,
    disyunción, implicación y equivalencia. -/
inductive Formula where
  | Atom : SimboloProposicional -> Formula
  | Neg  : Formula -> Formula
  | Conj : Formula -> Formula -> Formula
  | Disj : Formula -> Formula -> Formula
  | Impl : Formula -> Formula -> Formula
  | Equi : Formula -> Formula -> Formula
  deriving DecidableEq, BEq, Repr, Ord, Inhabited

/-- Representación textual de una fórmula, análoga a `Show` en Haskell. -/
def Formula.toString : Formula -> String
  | Formula.Atom p => p
  | Formula.Neg f => "no " ++ Formula.toString f
  | Formula.Conj f g =>
      "(" ++ Formula.toString f ++ " /\\ " ++ Formula.toString g ++ ")"
  | Formula.Disj f g =>
      "(" ++ Formula.toString f ++ " \\/ " ++ Formula.toString g ++ ")"
  | Formula.Impl f g =>
      "(" ++ Formula.toString f ++ " ==> " ++ Formula.toString g ++ ")"
  | Formula.Equi f g =>
      "(" ++ Formula.toString f ++ " <--> " ++ Formula.toString g ++ ")"

instance : ToString Formula := { toString := Formula.toString }

-- Fórmulas atómicas usadas en los ejemplos del libro.
def p  : Formula := Formula.Atom "p"
def p1 : Formula := Formula.Atom "p1"
def p2 : Formula := Formula.Atom "p2"
def q  : Formula := Formula.Atom "q"
def r  : Formula := Formula.Atom "r"
def s  : Formula := Formula.Atom "s"
def t  : Formula := Formula.Atom "t"
def u  : Formula := Formula.Atom "u"

/-- `no f` es la negación de `f`. -/
def no (f : Formula) : Formula := Formula.Neg f

-- Operadores con la misma precedencia que en el libro original.
infixr:5 " \\/ " => Formula.Disj
infixr:4 " /\\ " => Formula.Conj
infixr:3 " ==> " => Formula.Impl
infixr:2 " <--> " => Formula.Equi

-- ---------------------------------------------------------------------
-- Símbolos proposicionales de una fórmula
-- ---------------------------------------------------------------------

/-- `simbolosPropForm f` es el conjunto (lista sin repeticiones) de los
    símbolos proposicionales que aparecen en `f`. -/
def simbolosPropForm : Formula -> List Formula
  | Formula.Atom a => [Formula.Atom a]
  | Formula.Neg f => simbolosPropForm f
  | Formula.Conj f g => Logica.union (simbolosPropForm f) (simbolosPropForm g)
  | Formula.Disj f g => Logica.union (simbolosPropForm f) (simbolosPropForm g)
  | Formula.Impl f g => Logica.union (simbolosPropForm f) (simbolosPropForm g)
  | Formula.Equi f g => Logica.union (simbolosPropForm f) (simbolosPropForm g)

-- ---------------------------------------------------------------------
-- Interpretaciones y significado
-- ---------------------------------------------------------------------

/-- Una interpretación es una lista de fórmulas atómicas: las que se
    consideran verdaderas. -/
abbrev Interpretacion := List Formula

/-- `significado f i` es el valor de verdad de `f` en la interpretación
    `i`. -/
def significado : Formula -> Interpretacion -> Bool
  | Formula.Atom a, i => Logica.member (Formula.Atom a) i
  | Formula.Neg f, i => !(significado f i)
  | Formula.Conj f g, i => significado f i && significado g i
  | Formula.Disj f g, i => significado f i || significado g i
  | Formula.Impl f g, i => !(significado f i) || significado g i
  | Formula.Equi f g, i =>
      (!(significado f i) || significado g i) &&
      (!(significado g i) || significado f i)

/-- `subconjuntos xs` es la lista de todos los subconjuntos de `xs`. -/
def subconjuntos {X : Type} : List X -> List (List X) :=
  Logica.subconjuntos

/-- `interpretacionesForm f` es la lista de todas las interpretaciones
    de `f`. -/
def interpretacionesForm (f : Formula) : List Interpretacion :=
  subconjuntos (simbolosPropForm f)

/-- `esModeloFormula i f` se verifica si `i` es un modelo de `f`. -/
def esModeloFormula (i : Interpretacion) (f : Formula) : Bool :=
  significado f i

/-- `modelosFormula f` es la lista de los modelos de `f`. -/
def modelosFormula (f : Formula) : List Interpretacion :=
  (interpretacionesForm f).filter (fun i => esModeloFormula i f)

/-- `esValida f` se verifica si `f` es una fórmula válida. -/
def esValida (f : Formula) : Bool :=
  modelosFormula f == interpretacionesForm f

/-- `esInsatisfacible f` se verifica si `f` es insatisfacible. -/
def esInsatisfacible (f : Formula) : Bool :=
  (modelosFormula f).isEmpty

/-- `esSatisfacible f` se verifica si `f` es satisfacible. -/
def esSatisfacible (f : Formula) : Bool :=
  !(modelosFormula f).isEmpty

-- ---------------------------------------------------------------------
-- Conjuntos de fórmulas
-- ---------------------------------------------------------------------

/-- `unionGeneral xss` es la unión de una lista de listas. -/
def unionGeneral {X : Type} [DecidableEq X] : List (List X) -> List X
  | [] => []
  | x :: xs => Logica.union x (unionGeneral xs)

/-- `simbolosPropConj fs` es el conjunto de los símbolos proposicionales
    de las fórmulas de `fs`. -/
def simbolosPropConj (fs : List Formula) : List Formula :=
  unionGeneral (fs.map simbolosPropForm)

/-- `interpretacionesConjunto fs` es la lista de las interpretaciones de
    `fs`. -/
def interpretacionesConjunto (fs : List Formula) : List Interpretacion :=
  subconjuntos (simbolosPropConj fs)

/-- `esModeloConjunto i fs` se verifica si `i` es modelo de todas las
    fórmulas de `fs`. -/
def esModeloConjunto (i : Interpretacion) (fs : List Formula) : Bool :=
  fs.all (fun f => esModeloFormula i f)

/-- `modelosConjunto fs` es la lista de los modelos de `fs`. -/
def modelosConjunto (fs : List Formula) : List Interpretacion :=
  (interpretacionesConjunto fs).filter (fun i => esModeloConjunto i fs)

/-- `esConsistente fs` se verifica si `fs` tiene algún modelo. -/
def esConsistente (fs : List Formula) : Bool :=
  !(modelosConjunto fs).isEmpty

/-- `esInconsistente fs` se verifica si `fs` no tiene modelos. -/
def esInconsistente (fs : List Formula) : Bool :=
  (modelosConjunto fs).isEmpty

/-- `esConsecuencia fs f` se verifica si `f` es consecuencia lógica de
    `fs`. -/
def esConsecuencia (fs : List Formula) (f : Formula) : Bool :=
  ((interpretacionesConjunto (f :: fs)).filter
    (fun i => esModeloConjunto i fs && !(esModeloFormula i f))).isEmpty

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosSintaxisSemantica : List Verificacion.Check :=
  [ Verificacion.check "simbolosPropForm ej 1"
      (simbolosPropForm (p /\ q ==> p) == [p, q]),
    Verificacion.check "significado ej 1"
      (significado ((p \/ q) /\ ((no q) \/ r)) [r] == false),
    Verificacion.check "significado ej 2"
      (significado ((p \/ q) /\ ((no q) \/ r)) [p, r] == true),
    Verificacion.check "interpretacionesForm ej 1"
      (interpretacionesForm (p /\ q ==> p) == [[p, q], [p], [q], []]),
    Verificacion.check "esModeloFormula ej 1"
      (esModeloFormula [r] ((p \/ q) /\ ((no q) \/ r)) == false),
    Verificacion.check "esModeloFormula ej 2"
      (esModeloFormula [p, r] ((p \/ q) /\ ((no q) \/ r)) == true),
    Verificacion.check "modelosFormula ej 1"
      (modelosFormula ((p \/ q) /\ ((no q) \/ r)) ==
        [[p, q, r], [p, r], [p], [q, r]]),
    Verificacion.check "esValida ej 1"
      (esValida (p ==> p) == true),
    Verificacion.check "esValida ej 2"
      (esValida (p ==> q) == false),
    Verificacion.check "esValida ej 3"
      (esValida ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esInsatisfacible ej 1"
      (esInsatisfacible (p /\ (no p)) == true),
    Verificacion.check "esInsatisfacible ej 2"
      (esInsatisfacible ((p ==> q) /\ (q ==> r)) == false),
    Verificacion.check "esSatisfacible ej 1"
      (esSatisfacible (p /\ (no p)) == false),
    Verificacion.check "esSatisfacible ej 2"
      (esSatisfacible ((p ==> q) /\ (q ==> r)) == true),
    Verificacion.check "unionGeneral ej 1"
      (unionGeneral [[1]] == [1]),
    Verificacion.check "unionGeneral ej 2"
      (unionGeneral [[1], [1, 2], [2, 3]] == [1, 2, 3]),
    Verificacion.check "simbolosPropConj ej 1"
      (simbolosPropConj [p /\ q ==> r, p ==> s] == [p, q, r, s]),
    Verificacion.check "interpretacionesConjunto ej 1"
      (interpretacionesConjunto [p ==> q, q ==> r] ==
        [[p, q, r], [p, q], [p, r], [p], [q, r], [q], [r], []]),
    Verificacion.check "esModeloConjunto ej 1"
      (esModeloConjunto [p, r] [(p \/ q) /\ ((no q) \/ r), q ==> r] == true),
    Verificacion.check "esModeloConjunto ej 2"
      (esModeloConjunto [p, r] [(p \/ q) /\ ((no q) \/ r), r ==> q] == false),
    Verificacion.check "modelosConjunto ej 1"
      (modelosConjunto [(p \/ q) /\ ((no q) \/ r), q ==> r] ==
        [[p, q, r], [p, r], [p], [q, r]]),
    Verificacion.check "modelosConjunto ej 2"
      (modelosConjunto [(p \/ q) /\ ((no q) \/ r), r ==> q] ==
        [[p, q, r], [p], [q, r]]),
    Verificacion.check "esConsistente ej 1"
      (esConsistente [(p \/ q) /\ ((no q) \/ r), p ==> r] == true),
    Verificacion.check "esConsistente ej 2"
      (esConsistente [(p \/ q) /\ ((no q) \/ r), p ==> r, no r] == false),
    Verificacion.check "esInconsistente ej 1"
      (esInconsistente [(p \/ q) /\ ((no q) \/ r), p ==> r] == false),
    Verificacion.check "esInconsistente ej 2"
      (esInconsistente [(p \/ q) /\ ((no q) \/ r), p ==> r, no r] == true),
    Verificacion.check "esConsecuencia ej 1"
      (esConsecuencia [p ==> q, q ==> r] (p ==> r) == true),
    Verificacion.check "esConsecuencia ej 2"
      (esConsecuencia [p] (p /\ q) == false) ]

def verificaSintaxisSemantica : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosSintaxisSemantica

end SintaxisSemantica
