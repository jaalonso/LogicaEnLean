-- Unificacion.lean
-- Unificación de términos de primer orden.
-- Adaptación a Lean 4 del capítulo 10 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.Verificacion

/-!
# Capítulo 10. Unificación de términos de primer orden

Se representan términos y átomos, sustituciones, y se implementa el
algoritmo de unificación con comprobación de ocurrencia.  En Haskell un
símbolo de función como `f` se usa con notación de listas `f[x,y]`; en
Lean 4 se define `f := T "f"`, que es una función de `List Termino` en
`Termino`, y se escribe `f [x, y]`.  Es la misma idea con sintaxis
funcional de Lean.
-/

namespace Unificacion

-- ---------------------------------------------------------------------
-- Variables, términos y átomos
-- ---------------------------------------------------------------------

abbrev Nombre := String

/-- Términos de primer orden: variables y términos compuestos. -/
inductive Termino where
  | V : Nombre -> Termino
  | T : Nombre -> List Termino -> Termino

mutual
  /-- Igualdad estructural de términos. -/
  def terminoBEq : Termino -> Termino -> Bool
    | Termino.V a, Termino.V b => a == b
    | Termino.T n1 ts1, Termino.T n2 ts2 =>
        n1 == n2 && listaTerminosBEq ts1 ts2
    | _, _ => false

  /-- Igualdad estructural de listas de términos. -/
  def listaTerminosBEq : List Termino -> List Termino -> Bool
    | [], [] => true
    | t :: ts, r :: rs => terminoBEq t r && listaTerminosBEq ts rs
    | _, _ => false
end

instance : BEq Termino := { beq := terminoBEq }
instance : Inhabited Termino := { default := Termino.V "" }

/-- Representación textual de un término. -/
def Termino.toString : Termino -> String
  | Termino.V nombre => nombre
  | Termino.T nombre [] => nombre
  | Termino.T nombre ts =>
      nombre ++ "[" ++
      String.intercalate "," (ts.map Termino.toString) ++ "]"

instance : ToString Termino := { toString := Termino.toString }

/-- Átomos: un símbolo de predicado aplicado a una lista de términos. -/
inductive Atomo where
  | A : Nombre -> List Termino -> Atomo

/-- Igualdad estructural de átomos. -/
def atomoBEq : Atomo -> Atomo -> Bool
  | Atomo.A n1 ts1, Atomo.A n2 ts2 =>
      n1 == n2 && listaTerminosBEq ts1 ts2

instance : BEq Atomo := { beq := atomoBEq }
instance : Inhabited Atomo := { default := Atomo.A "" [] }

/-- Representación textual de un átomo. -/
def Atomo.toString : Atomo -> String
  | Atomo.A nombre [] => nombre
  | Atomo.A nombre ts =>
      nombre ++ "[" ++
      String.intercalate "," (ts.map Termino.toString) ++ "]"

instance : ToString Atomo := { toString := Atomo.toString }

/-- Una variable es un término (usaremos variables de la forma `V n`). -/
abbrev Variable := Termino

-- Ejemplos de variables.
def x : Termino := Termino.V "x"
def y : Termino := Termino.V "y"
def z : Termino := Termino.V "z"
def u : Termino := Termino.V "u"
def w : Termino := Termino.V "w"

-- Ejemplos de constantes.
def a : Termino := Termino.T "a" []
def b : Termino := Termino.T "b" []
def c : Termino := Termino.T "c" []

-- Ejemplos de símbolos de función (funciones de listas de términos).
def f : List Termino -> Termino := Termino.T "f"
def g : List Termino -> Termino := Termino.T "g"
def h : List Termino -> Termino := Termino.T "h"

-- Ejemplo de símbolo de predicado.
def p : List Termino -> Atomo := Atomo.A "p"

-- ---------------------------------------------------------------------
-- Variables de un término
-- ---------------------------------------------------------------------

/-- `esVariable t` se verifica si `t` es una variable. -/
def esVariable : Termino -> Bool
  | Termino.V _ => true
  | _ => false

mutual
  /-- `variables t` es la lista de variables de `t` sin repeticiones. -/
  partial def variables : Termino -> List Variable
    | Termino.V v => [Termino.V v]
    | Termino.T _ ts => variablesEnLista ts

  /-- `variablesEnLista ts` es la lista de variables de `ts` sin
      repeticiones. -/
  partial def variablesEnLista (ts : List Termino) : List Variable :=
    Logica.nub (ts.flatMap (fun t => variables t))
end

-- ---------------------------------------------------------------------
-- Sustituciones
-- ---------------------------------------------------------------------

/-- Una sustitución es una lista de pares (variable, término). -/
abbrev Sustitucion := List (Prod Variable Termino)

def sigma1 : Sustitucion := [(x, a), (z, f [x, y])]
def sigma2 : Sustitucion := [(x, z), (y, u)]
def sigma3 : Sustitucion := [(z, x), (x, b), (u, c)]
def sigma4 : Sustitucion := [(u, f [x]), (y, a)]
def sigma5 : Sustitucion := [(x, h [z]), (y, g [b])]

/-- `epsilon` es la sustitución identidad. -/
def epsilon : Sustitucion := []

/-- `dominio s` es el dominio de la sustitución `s`. -/
def dominio (s : Sustitucion) : List Variable :=
  s.map Prod.fst

/-- `aplicaVar s v` es el resultado de aplicar `s` a la variable `v`. -/
def aplicaVar (s : Sustitucion) (v : Variable) : Termino :=
  match v with
  | Termino.V vy =>
      match s.find? (fun par => par.1 == Termino.V vy) with
      | some (_, t) => t
      | none => Termino.V vy
  | t => t

/-- `aplicaT s t` es el resultado de aplicar `s` al término `t`. -/
partial def aplicaT (s : Sustitucion) : Termino -> Termino
  | Termino.V vx => aplicaVar s (Termino.V vx)
  | Termino.T n ts => Termino.T n (ts.map (fun t => aplicaT s t))

/-- `reduce s` elimina de `s` los pares `(x, t)` con `x = t`. -/
def reduce (s : Sustitucion) : Sustitucion :=
  s.filter (fun par => par.1 != par.2)

/-- `composicion s1 s2` es la composición de `s1` y `s2`. -/
def composicion (s1 s2 : Sustitucion) : Sustitucion :=
  reduce (s1.map (fun par => (par.1, aplicaT s2 par.2))) ++
  s2.filter (fun par => !Logica.member par.1 (dominio s1))

-- ---------------------------------------------------------------------
-- Unificación
-- ---------------------------------------------------------------------

mutual
  /-- `unifica t1 t2` es la lista con un unificador de máxima generalidad
      de `t1` y `t2`, si existe, y vacía en caso contrario. -/
  partial def unifica : Termino -> Termino -> List Sustitucion
    | Termino.V vx, Termino.V vy =>
        if vx = vy then [epsilon] else [[(Termino.V vx, Termino.V vy)]]
    | Termino.V vx, t2 =>
        if !Logica.member (Termino.V vx) (variables t2) then
          [[(Termino.V vx, t2)]]
        else []
    | t1, Termino.V vy =>
        if !Logica.member (Termino.V vy) (variables t1) then
          [[(Termino.V vy, t1)]]
        else []
    | Termino.T n1 ts, Termino.T n2 rs =>
        if n1 = n2 then unificaListas ts rs else []

  /-- `unificaListas ts rs` unifica las listas de términos `ts` y `rs`. -/
  partial def unificaListas : List Termino -> List Termino -> List Sustitucion
    | [], [] => [epsilon]
    | [], _ :: _ => []
    | _ :: _, [] => []
    | t :: ts, r :: rs =>
        (unifica t r).flatMap (fun sigma1 =>
          let ts' := ts.map (fun t' => aplicaT sigma1 t')
          let rs' := rs.map (fun r' => aplicaT sigma1 r')
          (unificaListas ts' rs').map (fun sigma2 =>
            composicion sigma2 sigma1))
end

/-- `unificaA a1 a2` es la lista con un unificador de máxima generalidad
    de los átomos `a1` y `a2`, si existe. -/
def unificaA : Atomo -> Atomo -> List Sustitucion
  | Atomo.A n1 ts1, Atomo.A n2 ts2 =>
      if n1 = n2 then unificaListas ts1 ts2 else []

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosUnificacion : List Verificacion.Check :=
  [ Verificacion.check "esVariable ej 1" (esVariable x == true),
    Verificacion.check "esVariable ej 2" (esVariable a == false),
    Verificacion.check "variables ej 1"
      (variables (g [f [x, y], z]) == [x, y, z]),
    Verificacion.check "variablesEnLista ej 1"
      (variablesEnLista [f [x, y], g [f [x, y], z]] == [x, y, z]),
    Verificacion.check "dominio ej 1" (dominio sigma1 == [x, z]),
    Verificacion.check "aplicaVar ej 1" (aplicaVar sigma1 x == a),
    Verificacion.check "aplicaVar ej 2" (aplicaVar sigma1 y == y),
    Verificacion.check "aplicaVar ej 3"
      (aplicaVar sigma1 z == f [x, y]),
    Verificacion.check "aplicaT ej 1"
      (aplicaT sigma1 (g [f [x, y], z]) == g [f [a, y], f [x, y]]),
    Verificacion.check "reduce ej 1"
      (reduce [(x, a), (y, y), (z, f [x, y])] == [(x, a), (z, f [x, y])]),
    Verificacion.check "composicion ej 1"
      (composicion sigma2 sigma3 == [(y, c), (z, x), (u, c)]),
    Verificacion.check "composicion ej 2"
      (composicion sigma4 sigma5 ==
        [(u, f [h [z]]), (y, a), (x, h [z])]),
    Verificacion.check "unifica ej 1" (unifica a a == [[]]),
    Verificacion.check "unifica ej 2" (unifica x a == [[(x, a)]]),
    Verificacion.check "unifica ej 3" (unifica x (f [y]) == [[(x, f [y])]]),
    Verificacion.check "unifica ej 4" (unifica x (f [x]) == []),
    Verificacion.check "unifica ej 5" (unifica (f [y]) x == [[(x, f [y])]]),
    Verificacion.check "unifica ej 6" (unifica (f [x]) x == []),
    Verificacion.check "unifica ej 7" (unifica a b == []),
    Verificacion.check "unifica ej 8"
      (unifica (f [x, b]) (f [a, y]) == [[(y, b), (x, a)]]),
    Verificacion.check "unifica ej 9" (unifica (f [x, x]) (f [a, b]) == []),
    Verificacion.check "unifica ej 10"
      (unifica (f [x, g [y]]) (f [y, x]) == []),
    Verificacion.check "unificaListas ej 1"
      (unificaListas [x, f [x], y] [a, y, z] ==
        [[(z, f [a]), (y, f [a]), (x, a)]]),
    Verificacion.check "unificaListas ej 2"
      (unificaListas [x, f [x]] [y, y] == []),
    Verificacion.check "unificaA ej 1"
      (unificaA (p [w, a, h [w]]) (p [f [x, y], x, z]) ==
        [[(z, h [f [a, y]]), (x, a), (w, f [x, y])]]),
    Verificacion.check "unificaA ej 2"
      (unificaA (p [w, a, h [w]]) (p [f [x, y], x, y]) == []) ]

def verificaUnificacion : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosUnificacion

end Unificacion
