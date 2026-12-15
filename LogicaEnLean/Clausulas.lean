-- Clausulas.lean
-- Cláusulas proposicionales: sintaxis y semántica.
-- Adaptación a Lean 4 del capítulo 3 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.FormasNormales
import LogicaEnLean.Verificacion

/-!
# Capítulo 3. Cláusulas

Una cláusula es una disyunción de literales representada como una lista
de literales.  En este módulo se estudian las cláusulas obtenidas a
partir de la forma normal conjuntiva de una fórmula, sus modelos, su
validez y la noción de consecuencia entre conjuntos de cláusulas.

Para mantener el mismo orden que en Haskell se usan las utilidades de
`Logica` (`union`, `sortList`, `subconjuntos`, etc.).
-/

open SintaxisSemantica
open SintaxisSemantica.Formula
open FormasNormales

namespace Clausulas

-- ---------------------------------------------------------------------
-- Cláusulas
-- ---------------------------------------------------------------------

/-- Una cláusula es una lista de literales. -/
abbrev Clausula := List Literal

/-- `clausula f` es la cláusula correspondiente a la fórmula clausal
    `f` (un literal o una disyunción de literales). -/
def clausula : Formula -> Clausula
  | Atom a => [Atom a]
  | Formula.Neg (Atom a) => [Formula.Neg (Atom a)]
  | Disj f g =>
      Logica.sortList (Logica.union (clausula f) (clausula g))
  | _ => panic! "Imposible: clausula"

/-- `clausulasFNC f` es el conjunto de cláusulas de la fórmula en forma
    normal conjuntiva `f`. -/
def clausulasFNC : Formula -> List Clausula
  | Conj f g =>
      Logica.union (clausulasFNC f) (clausulasFNC g)
  | f => [clausula f]

/-- `clausulas f` es un conjunto de cláusulas equivalente a `f`. -/
def clausulas (f : Formula) : List Clausula :=
  clausulasFNC (formaNormalConjuntiva f)

/-- `clausulasConjunto fs` es un conjunto de cláusulas equivalente al
    conjunto de fórmulas `fs`. -/
def clausulasConjunto (fs : List Formula) : List Clausula :=
  unionGeneral (fs.map clausulas)

-- ---------------------------------------------------------------------
-- Símbolos proposicionales e interpretaciones
-- ---------------------------------------------------------------------

/-- `simbolosProposicionalesClausula c` es el conjunto de los símbolos
    proposicionales de la cláusula `c`. -/
def simbolosProposicionalesClausula (c : Clausula) : List Formula :=
  simbolosPropConj c

/-- `simbolosProposicionalesConjuntoClausula cs` es el conjunto de los
    símbolos proposicionales de `cs`. -/
def simbolosProposicionalesConjuntoClausula (cs : List Clausula) :
    List Formula :=
  unionGeneral (cs.map simbolosProposicionalesClausula)

/-- `interpretacionesClausula c` es el conjunto de interpretaciones de
    la cláusula `c`. -/
def interpretacionesClausula (c : Clausula) : List Interpretacion :=
  subconjuntos (simbolosProposicionalesClausula c)

/-- `interpretacionesConjuntoClausula cs` es el conjunto de
    interpretaciones de `cs`. -/
def interpretacionesConjuntoClausula (cs : List Clausula) :
    List Interpretacion :=
  subconjuntos (simbolosProposicionalesConjuntoClausula cs)

-- ---------------------------------------------------------------------
-- Modelos de cláusulas
-- ---------------------------------------------------------------------

/-- `esModeloLiteral i l` se verifica si la interpretación `i` hace
    verdadero el literal `l`. -/
def esModeloLiteral (i : Interpretacion) : Literal -> Bool
  | Atom a => Logica.member (Atom a) i
  | Formula.Neg (Atom a) => !(Logica.member (Atom a) i)
  | l => significado l i

/-- `esModeloClausula i c` se verifica si `i` es modelo de la cláusula
    `c`. -/
def esModeloClausula (i : Interpretacion) (c : Clausula) : Bool :=
  c.any (fun l => esModeloLiteral i l)

/-- `modelosClausula c` es la lista de los modelos de la cláusula `c`. -/
def modelosClausula (c : Clausula) : List Interpretacion :=
  (interpretacionesClausula c).filter (fun i => esModeloClausula i c)

/-- `esModeloConjuntoClausulas i cs` se verifica si `i` es modelo de
    todas las cláusulas de `cs`. -/
def esModeloConjuntoClausulas (i : Interpretacion)
    (cs : List Clausula) : Bool :=
  cs.all (fun c => esModeloClausula i c)

/-- `modelosConjuntoClausulas cs` es la lista de los modelos de `cs`. -/
def modelosConjuntoClausulas (cs : List Clausula) : List Interpretacion :=
  (interpretacionesConjuntoClausula cs).filter
    (fun i => esModeloConjuntoClausulas i cs)

-- ---------------------------------------------------------------------
-- Cláusulas válidas, satisfacibles e insatisfacibles
-- ---------------------------------------------------------------------

/-- `esClausulaValida c` se verifica si la cláusula `c` es válida. -/
def esClausulaValida (c : Clausula) : Bool :=
  (interpretacionesClausula c).all (fun i => esModeloClausula i c)

/-- `esClausulaInsatisfacible c` se verifica si `c` es insatisfacible. -/
def esClausulaInsatisfacible (c : Clausula) : Bool :=
  (interpretacionesClausula c).all (fun i => !(esModeloClausula i c))

/-- `esClausulaSatisfacible c` se verifica si `c` es satisfacible. -/
def esClausulaSatisfacible (c : Clausula) : Bool :=
  (interpretacionesClausula c).any (fun i => esModeloClausula i c)

-- ---------------------------------------------------------------------
-- Conjuntos de cláusulas
-- ---------------------------------------------------------------------

/-- `esConjuntoValidoDeClausulas cs` se verifica si todas las cláusulas
    de `cs` son válidas. -/
def esConjuntoValidoDeClausulas (cs : List Clausula) : Bool :=
  cs.all esClausulaValida

/-- `esConjuntoConsistenteDeClausulas cs` se verifica si `cs` tiene
    algún modelo. -/
def esConjuntoConsistenteDeClausulas (cs : List Clausula) : Bool :=
  !(modelosConjuntoClausulas cs).isEmpty

/-- `esConjuntoInconsistenteDeClausulas cs` se verifica si `cs` no
    tiene modelos. -/
def esConjuntoInconsistenteDeClausulas (cs : List Clausula) : Bool :=
  (modelosConjuntoClausulas cs).isEmpty

/-- `esValidaPorClausulas f` se verifica si el conjunto de cláusulas de
    `f` es válido. -/
def esValidaPorClausulas (f : Formula) : Bool :=
  esConjuntoValidoDeClausulas (clausulas f)

-- ---------------------------------------------------------------------
-- Consecuencia mediante cláusulas
-- ---------------------------------------------------------------------

/-- `esConsecuenciaEntreClausulas s1 s2` se verifica si todos los
    modelos de `s1` son modelos de `s2`. -/
def esConsecuenciaEntreClausulas (s1 s2 : List Clausula) : Bool :=
  ((interpretacionesConjuntoClausula (s1 ++ s2)).filter
    (fun i => esModeloConjuntoClausulas i s1 &&
              !(esModeloConjuntoClausulas i s2))).isEmpty

/-- `esConsecuenciaPorClausulas fs f` se verifica si las cláusulas de
    `f` son consecuencias de las de `fs`. -/
def esConsecuenciaPorClausulas (fs : List Formula) (f : Formula) : Bool :=
  esConsecuenciaEntreClausulas (clausulasConjunto fs) (clausulas f)

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosClausulas : List Verificacion.Check :=
  [ Verificacion.check "clausula ej 1" (clausula p == [p]),
    Verificacion.check "clausula ej 2" (clausula (no p) == [no p]),
    Verificacion.check "clausula ej 3"
      (clausula (((no p) \/ r) \/ ((no p) \/ q)) == [q, r, no p]),
    Verificacion.check "clausulasFNC ej 1"
      (clausulasFNC (p /\ ((no q) \/ r)) == [[p], [r, no q]]),
    Verificacion.check "clausulasFNC ej 2"
      (clausulasFNC (((no p) \/ q) /\ ((no p) \/ (no r))) ==
        [[q, no p], [no p, no r]]),
    Verificacion.check "clausulas ej 1"
      (clausulas (p /\ (q ==> r)) == [[p], [r, no q]]),
    Verificacion.check "clausulas ej 2"
      (clausulas (no (p /\ (q ==> r))) == [[q, no p], [no p, no r]]),
    Verificacion.check "clausulas ej 3"
      (clausulas (no (p <--> r)) ==
        [[p, r], [p, no p], [r, no r], [no p, no r]]),
    Verificacion.check "clausulasConjunto ej 1"
      (clausulasConjunto [p ==> q, q ==> r] == [[q, no p], [r, no q]]),
    Verificacion.check "clausulasConjunto ej 2"
      (clausulasConjunto [p ==> q, q <--> p] == [[q, no p], [p, no q]]),
    Verificacion.check "simbolosProposicionalesClausula ej 1"
      (simbolosProposicionalesClausula [p, q, no p] == [p, q]),
    Verificacion.check "simbolosProposicionalesConjuntoClausula ej 1"
      (simbolosProposicionalesConjuntoClausula [[p, q], [no q, r]] ==
        [p, q, r]),
    Verificacion.check "interpretacionesClausula ej 1"
      (interpretacionesClausula [p, q, no p] == [[p, q], [p], [q], []]),
    Verificacion.check "interpretacionesClausula ej 2"
      (interpretacionesClausula [] == [[]]),
    Verificacion.check "interpretacionesConjuntoClausula ej 1"
      (interpretacionesConjuntoClausula [[p, no q], [no p, q]] ==
        [[p, q], [p], [q], []]),
    Verificacion.check "interpretacionesConjuntoClausula ej 2"
      (interpretacionesConjuntoClausula [] == [[]]),
    Verificacion.check "esModeloLiteral ej 1"
      (esModeloLiteral [p, r] p == true),
    Verificacion.check "esModeloLiteral ej 2"
      (esModeloLiteral [p, r] q == false),
    Verificacion.check "esModeloLiteral ej 3"
      (esModeloLiteral [p, r] (no p) == false),
    Verificacion.check "esModeloLiteral ej 4"
      (esModeloLiteral [p, r] (no q) == true),
    Verificacion.check "esModeloClausula ej 1"
      (esModeloClausula [p, r] [p, q] == true),
    Verificacion.check "esModeloClausula ej 2"
      (esModeloClausula [r] [p, no q] == true),
    Verificacion.check "esModeloClausula ej 3"
      (esModeloClausula [q, r] [p, no q] == false),
    Verificacion.check "esModeloClausula ej 4"
      (esModeloClausula [q, r] [] == false),
    Verificacion.check "modelosClausula ej 1"
      (modelosClausula [no p, q] == [[p, q], [q], []]),
    Verificacion.check "modelosClausula ej 2"
      (modelosClausula [no p, p] == [[p], []]),
    Verificacion.check "modelosClausula ej 3"
      (modelosClausula [] == []),
    Verificacion.check "esModeloConjuntoClausulas ej 1"
      (esModeloConjuntoClausulas [p, r] [[p, no q], [r]] == true),
    Verificacion.check "esModeloConjuntoClausulas ej 2"
      (esModeloConjuntoClausulas [p] [[p, no q], [r]] == false),
    Verificacion.check "esModeloConjuntoClausulas ej 3"
      (esModeloConjuntoClausulas [p] [] == true),
    Verificacion.check "modelosConjuntoClausulas ej 1"
      (modelosConjuntoClausulas [[no p, q], [no q, p]] == [[p, q], []]),
    Verificacion.check "modelosConjuntoClausulas ej 2"
      (modelosConjuntoClausulas [[no p, q], [p], [no q]] == []),
    Verificacion.check "modelosConjuntoClausulas ej 3"
      (modelosConjuntoClausulas [[p, no p, q]] ==
        [[p, q], [p], [q], []]),
    Verificacion.check "esClausulaValida ej 1"
      (esClausulaValida [p, q, no p] == true),
    Verificacion.check "esClausulaValida ej 2"
      (esClausulaValida [p, q, no r] == false),
    Verificacion.check "esClausulaValida ej 3"
      (esClausulaValida [] == false),
    Verificacion.check "esClausulaInsatisfacible ej 1"
      (esClausulaInsatisfacible [p, q, no p] == false),
    Verificacion.check "esClausulaInsatisfacible ej 2"
      (esClausulaInsatisfacible [p, q, no r] == false),
    Verificacion.check "esClausulaInsatisfacible ej 3"
      (esClausulaInsatisfacible [] == true),
    Verificacion.check "esClausulaSatisfacible ej 1"
      (esClausulaSatisfacible [p, q, no p] == true),
    Verificacion.check "esClausulaSatisfacible ej 2"
      (esClausulaSatisfacible [p, q, no r] == true),
    Verificacion.check "esClausulaSatisfacible ej 3"
      (esClausulaSatisfacible [] == false),
    Verificacion.check "esConjuntoValidoDeClausulas ej 1"
      (esConjuntoValidoDeClausulas [[no p, q], [no q, p]] == false),
    Verificacion.check "esConjuntoValidoDeClausulas ej 2"
      (esConjuntoValidoDeClausulas [[no p, p], [no q, q]] == true),
    Verificacion.check "esConjuntoValidoDeClausulas ej 3"
      (esConjuntoValidoDeClausulas [] == true),
    Verificacion.check "esConjuntoConsistenteDeClausulas ej 1"
      (esConjuntoConsistenteDeClausulas [[no p, q], [no q, p]] == true),
    Verificacion.check "esConjuntoConsistenteDeClausulas ej 2"
      (esConjuntoConsistenteDeClausulas [[no p, p], [no q, q]] == true),
    Verificacion.check "esConjuntoConsistenteDeClausulas ej 3"
      (esConjuntoConsistenteDeClausulas [] == true),
    Verificacion.check "esConjuntoInconsistenteDeClausulas ej 1"
      (esConjuntoInconsistenteDeClausulas [[no p, q], [no q, p]] == false),
    Verificacion.check "esConjuntoInconsistenteDeClausulas ej 2"
      (esConjuntoInconsistenteDeClausulas [[no p], [p]] == true),
    Verificacion.check "esValidaPorClausulas ej 1"
      (esValidaPorClausulas (p ==> q) == false),
    Verificacion.check "esValidaPorClausulas ej 2"
      (esValidaPorClausulas (p ==> p) == true),
    Verificacion.check "esValidaPorClausulas ej 3"
      (esValidaPorClausulas ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esConsecuenciaEntreClausulas ej 1"
      (esConsecuenciaEntreClausulas [[no p, q], [no q, r]]
        [[no p, r]] == true),
    Verificacion.check "esConsecuenciaEntreClausulas ej 2"
      (esConsecuenciaEntreClausulas [[p]] [[p], [q]] == false),
    Verificacion.check "esConsecuenciaPorClausulas ej 1"
      (esConsecuenciaPorClausulas [p ==> q, q ==> r] (p ==> r) == true),
    Verificacion.check "esConsecuenciaPorClausulas ej 2"
      (esConsecuenciaPorClausulas [p] (p /\ q) == false) ]

def verificaClausulas : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosClausulas

end Clausulas
