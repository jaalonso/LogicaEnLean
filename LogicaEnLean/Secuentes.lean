-- Secuentes.lean
-- Cálculo de secuentes proposicionales.
-- Adaptación a Lean 4 del capítulo 5 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.SintaxisSemantica
import LogicaEnLean.Verificacion

/-!
# Capítulo 5. Cálculo de secuentes proposicionales

Un secuente `(i, d)` representa la fórmula
`(F1 /\ ... /\ Fn) ==> (G1 \/ ... \/ Gm)`, donde `i = [F1,...,Fn]` es
el antecedente y `d = [G1,...,Gm]` el consecuente.  Se implementan las
reglas de introducción a izquierda y derecha, la noción de axioma y el
procedimiento de búsqueda de demostración.
-/

open SintaxisSemantica
open SintaxisSemantica.Formula

namespace Secuentes

-- ---------------------------------------------------------------------
-- Secuentes
-- ---------------------------------------------------------------------

/-- Un secuente es un par de listas de fórmulas: antecedente y
    consecuente. -/
abbrev Secuente := Prod (List Formula) (List Formula)

-- ---------------------------------------------------------------------
-- Axiomas y reglas de secuentes
-- ---------------------------------------------------------------------

/-- `esAxioma s` se verifica si el secuente `s` es un axioma: alguna
    fórmula del consecuente aparece también en el antecedente. -/
def esAxioma (s : Secuente) : Bool :=
  s.1.any (fun f => Logica.member f s.2)

/-- `reglaIzquierda f s` es la lista de secuentes obtenidos aplicando a
    `s` la regla izquierda correspondiente a la fórmula `f`. -/
def reglaIzquierda (f : Formula) (s : Secuente) : List Secuente :=
  let (i, d) := s
  match f with
  | Formula.Neg f1 => [(Logica.deleteFirst f i, f1 :: d)]
  | Conj f1 f2 => [(f1 :: f2 :: Logica.deleteFirst f i, d)]
  | Disj f1 f2 =>
      [(f1 :: Logica.deleteFirst f i, d),
       (f2 :: Logica.deleteFirst f i, d)]
  | Impl f1 f2 =>
      [(Logica.deleteFirst f i, f1 :: d),
       (f2 :: Logica.deleteFirst f i, d)]
  | Equi f1 f2 =>
      [(f1 :: f2 :: Logica.deleteFirst f i, d),
       (Logica.deleteFirst f i, f1 :: f2 :: d)]
  | Atom _ => panic! "Imposible: reglaIzquierda"

/-- `reglaDerecha f s` es la lista de secuentes obtenidos aplicando a
    `s` la regla derecha correspondiente a la fórmula `f`. -/
def reglaDerecha (f : Formula) (s : Secuente) : List Secuente :=
  let (i, d) := s
  match f with
  | Formula.Neg f1 => [(f1 :: i, Logica.deleteFirst f d)]
  | Conj f1 f2 =>
      [(i, f1 :: Logica.deleteFirst f d),
       (i, f2 :: Logica.deleteFirst f d)]
  | Disj f1 f2 => [(i, f1 :: f2 :: Logica.deleteFirst f d)]
  | Impl f1 f2 => [(f1 :: i, f2 :: Logica.deleteFirst f d)]
  | Equi f1 f2 =>
      [(f1 :: i, f2 :: Logica.deleteFirst f d),
       (f2 :: i, f1 :: Logica.deleteFirst f d)]
  | Atom _ => panic! "Imposible: reglaDerecha"

/-- `esAtomica f` se verifica si `f` es una fórmula atómica. -/
def esAtomica : Formula -> Bool
  | Atom _ => true
  | _ => false

/-- `compuestasIzquierda s` es la lista de las fórmulas compuestas del
    antecedente de `s`. -/
def compuestasIzquierda (s : Secuente) : List Formula :=
  s.1.filter (fun f => !esAtomica f)

/-- `compuestasDerecha s` es la lista de las fórmulas compuestas del
    consecuente de `s`. -/
def compuestasDerecha (s : Secuente) : List Formula :=
  s.2.filter (fun f => !esAtomica f)

-- ---------------------------------------------------------------------
-- Demostrabilidad por secuentes
-- ---------------------------------------------------------------------

/-- `esProbablePorSecuentes' s` se verifica si `s` es probable por
    secuentes. -/
partial def esProbablePorSecuentes' (sec : Secuente) : Bool :=
  if esAxioma sec then true
  else
    let ci := compuestasIzquierda sec
    if !ci.isEmpty then
      (reglaIzquierda ci.head! sec).all esProbablePorSecuentes'
    else
      let cd := compuestasDerecha sec
      if !cd.isEmpty then
        (reglaDerecha cd.head! sec).all esProbablePorSecuentes'
      else false

/-- `sonProbablesPorSecuentes ss` se verifica si todos los secuentes
    de `ss` son probables. -/
def sonProbablesPorSecuentes (ss : List Secuente) : Bool :=
  ss.all esProbablePorSecuentes'

/-- `esProbablePorSecuentes f` se verifica si la fórmula `f` es
    probable mediante secuentes. -/
def esProbablePorSecuentes (f : Formula) : Bool :=
  esProbablePorSecuentes' ([], [f])

-- ---------------------------------------------------------------------
-- Prueba por secuentes
-- ---------------------------------------------------------------------

/-- `marcas n` es la cadena correspondiente a `n` marcas verticales. -/
def marcas (n : Nat) : String :=
  " " ++ String.join (List.replicate n "|") ++ " "

/-- Representación textual de una lista de fórmulas. -/
def mostrarFormulas (fs : List Formula) : String :=
  "[" ++ String.intercalate "," (fs.map toString) ++ "]"

/-- Representación textual de un secuente. -/
def mostrarSecuente (s : Secuente) : String :=
  mostrarFormulas s.1 ++ " ==> " ++ mostrarFormulas s.2

mutual
  /-- `pruebaPorSecuentes' s n` escribe la prueba por secuentes de `s`
      con nivel de indentación `n` y devuelve `true` si se encuentra. -/
  partial def pruebaPorSecuentes' (sec : Secuente) (n : Nat) :
      IO Bool := do
    IO.println (marcas n ++ mostrarSecuente sec)
    if esAxioma sec then pure true
    else
      let ci := compuestasIzquierda sec
      if !ci.isEmpty then
        pruebasPorSecuentes' (reglaIzquierda ci.head! sec) n
      else
        let cd := compuestasDerecha sec
        if !cd.isEmpty then
          pruebasPorSecuentes' (reglaDerecha cd.head! sec) n
        else pure false

  /-- `pruebasPorSecuentes' ss n` escribe las pruebas de una lista de
      secuentes. -/
  partial def pruebasPorSecuentes' : List Secuente -> Nat -> IO Bool
    | [sec], n => pruebaPorSecuentes' sec n
    | ss, n => do
        let rs <- ss.mapM (fun sec => pruebaPorSecuentes' sec (n + 1))
        pure (rs.all id)
end

/-- `pruebaPorSecuentes f` escribe una prueba por secuentes de `f`. -/
def pruebaPorSecuentes (f : Formula) : IO Bool :=
  pruebaPorSecuentes' ([], [f]) 1

/-- `esDeduciblePorSecuentes fs f` se verifica si `f` es deducible por
    secuentes a partir de `fs`. -/
def esDeduciblePorSecuentes (fs : List Formula) (f : Formula) : Bool :=
  esProbablePorSecuentes' (fs, [f])

/-- `deduccionPorSecuentes fs f` escribe la deducción por secuentes de
    `f` a partir de `fs`. -/
def deduccionPorSecuentes (fs : List Formula) (f : Formula) : IO Bool :=
  pruebaPorSecuentes' (fs, [f]) 1

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosSecuentes : List Verificacion.Check :=
  [ Verificacion.check "esAxioma ej 1"
      (esAxioma ([p /\ q, r], [r ==> q, p /\ q]) == true),
    Verificacion.check "esAxioma ej 2"
      (esAxioma ([p /\ q, r], [r ==> q, p, q]) == false),
    Verificacion.check "reglaIzquierda ej 1"
      (reglaIzquierda (no p) ([no p, q], [r]) == [([q], [p, r])]),
    Verificacion.check "reglaIzquierda ej 2"
      (reglaIzquierda (p /\ q) ([r, p /\ q], [s]) ==
        [([p, q, r], [s])]),
    Verificacion.check "reglaIzquierda ej 3"
      (reglaIzquierda (p \/ q) ([r, p \/ q], [s]) ==
        [([p, r], [s]), ([q, r], [s])]),
    Verificacion.check "reglaIzquierda ej 4"
      (reglaIzquierda (p ==> q) ([r, p ==> q], [s]) ==
        [([r], [p, s]), ([q, r], [s])]),
    Verificacion.check "reglaIzquierda ej 5"
      (reglaIzquierda (p <--> q) ([r, p <--> q], [s]) ==
        [([p, q, r], [s]), ([r], [p, q, s])]),
    Verificacion.check "reglaDerecha ej 1"
      (reglaDerecha (no p) ([q], [no p, r]) == [([p, q], [r])]),
    Verificacion.check "reglaDerecha ej 2"
      (reglaDerecha (p /\ q) ([s], [p /\ q, r]) ==
        [([s], [p, r]), ([s], [q, r])]),
    Verificacion.check "reglaDerecha ej 3"
      (reglaDerecha (p \/ q) ([s], [p \/ q, r]) ==
        [([s], [p, q, r])]),
    Verificacion.check "reglaDerecha ej 4"
      (reglaDerecha (p ==> q) ([s], [p ==> q, r]) ==
        [([p, s], [q, r])]),
    Verificacion.check "reglaDerecha ej 5"
      (reglaDerecha (p <--> q) ([s], [p <--> q, r]) ==
        [([p, s], [q, r]), ([q, s], [p, r])]),
    Verificacion.check "esAtomica ej 1" (esAtomica p == true),
    Verificacion.check "esAtomica ej 2" (esAtomica (p /\ q) == false),
    Verificacion.check "compuestasIzquierda ej 1"
      (compuestasIzquierda ([no p, q, r /\ s], [no q]) ==
        [no p, r /\ s]),
    Verificacion.check "compuestasDerecha ej 1"
      (compuestasDerecha ([no p, q, r /\ s], [no q, s ==> p, r]) ==
        [no q, s ==> p]),
    Verificacion.check "esProbablePorSecuentes' ej 1"
      (esProbablePorSecuentes' ([p ==> q, q ==> r], [p ==> r]) == true),
    Verificacion.check "esProbablePorSecuentes' ej 2"
      (esProbablePorSecuentes' ([p ==> q, q ==> r], [p <--> r]) == false),
    Verificacion.check "esProbablePorSecuentes' ej 3"
      (esProbablePorSecuentes' ([], [p ==> p]) == true),
    Verificacion.check "esProbablePorSecuentes' ej 4"
      (esProbablePorSecuentes' ([p /\ no p], []) == true),
    Verificacion.check "sonProbablesPorSecuentes ej 1"
      (sonProbablesPorSecuentes
        [([], [q, p, p ==> r]), ([r], [p, p ==> r])] == true),
    Verificacion.check "esProbablePorSecuentes ej 1"
      (esProbablePorSecuentes ((p ==> q) \/ (q ==> p)) == true),
    Verificacion.check "esProbablePorSecuentes ej 2"
      (esProbablePorSecuentes (p ==> q) == false),
    Verificacion.check "marcas ej 1" (marcas 3 == " ||| "),
    Verificacion.check "esDeduciblePorSecuentes ej 1"
      (esDeduciblePorSecuentes [p ==> q, q ==> r] (p ==> r) == true),
    Verificacion.check "esDeduciblePorSecuentes ej 2"
      (esDeduciblePorSecuentes [p ==> q, q ==> r] (p <--> r) == false) ]

def verificaSecuentes : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosSecuentes

end Secuentes
