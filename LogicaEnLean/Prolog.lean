-- Prolog.lean
-- Implementación de Prolog.
-- Adaptación a Lean 4 del capítulo 11 de "Lógica en Haskell"
-- de José A. Alonso Jiménez.
-- =====================================================================

import LogicaEnLean.Basicos
import LogicaEnLean.Unificacion
import LogicaEnLean.Verificacion

/-!
# Capítulo 11. Implementación de Prolog

Se implementa un pequeño intérprete de Prolog proposicional y de
primer orden: cláusulas, objetivos, renombrado de variables, resolución
SLD con unificación, cálculo de respuestas y escritura de las mismas.

En Lean 4 las funciones de entrada/salida viven en `IO`; por eso las
funciones de escritura de respuestas tienen tipo `IO Unit`.
-/

open Unificacion

namespace Prolog

-- ---------------------------------------------------------------------
-- Cláusulas, objetivos y programas
-- ---------------------------------------------------------------------

/-- Una cláusula es un par formado por un átomo (cabeza) y una lista de
    átomos (cuerpo). -/
abbrev Clausula := Prod Atomo (List Atomo)

/-- Un objetivo es una lista de átomos. -/
abbrev Objetivo := List Atomo

/-- Un programa es una lista de cláusulas. -/
abbrev Programa := List Clausula

/-- Nivel para el renombrado de variables. -/
abbrev Nivel := Nat

-- Ejemplos de átomos y términos usados en los programas.
def q : List Termino -> Atomo := Atomo.A "q"
def r : List Termino -> Atomo := Atomo.A "r"
def suma : List Termino -> Atomo := Atomo.A "suma"
def s : List Termino -> Termino := Termino.T "s"
def o : Termino := Termino.T "o" []

def programa1 : Programa :=
  [(p [x], [q [x]]), (q [x], [])]

def programa2 : Programa :=
  [(suma [o, x, x], []),
   (suma [s [x], y, s [z]], [suma [x, y, z]])]

-- ---------------------------------------------------------------------
-- Cabeza y cuerpo de una cláusula
-- ---------------------------------------------------------------------

/-- `cabeza c` es la cabeza de la cláusula `c`. -/
def cabeza (c : Clausula) : Atomo := c.1

/-- `cuerpo c` es el cuerpo de la cláusula `c`. -/
def cuerpo (c : Clausula) : List Atomo := c.2

-- ---------------------------------------------------------------------
-- Renombrado de variables
-- ---------------------------------------------------------------------

/-- `renombraT t n` añade el subíndice `n` a las variables de `t`. -/
partial def renombraT : Termino -> Nivel -> Termino
  | Termino.V nombre, n => Termino.V (nombre ++ "_" ++ toString n)
  | Termino.T nombre ts, n =>
      Termino.T nombre (ts.map (fun t => renombraT t n))

/-- `renombraA a n` añade el subíndice `n` a las variables del átomo
    `a`. -/
def renombraA (a : Atomo) (n : Nivel) : Atomo :=
  match a with
  | Atomo.A nombre ts => Atomo.A nombre (ts.map (fun t => renombraT t n))

/-- `renombra as n` añade el subíndice `n` a las variables de los átomos
    de `as`. -/
def renombra (as : List Atomo) (n : Nivel) : List Atomo :=
  as.map (fun a => renombraA a n)

-- ---------------------------------------------------------------------
-- Resolución SLD con unificación
-- ---------------------------------------------------------------------

/-- `resolvente o c n` es la resolvente del objetivo `o` con la
    cláusula `c` en el nivel `n`. -/
def resolvente (o : Objetivo) (c : Clausula) (n : Nivel) : Objetivo :=
  renombra (cuerpo c) n ++ o.tail!

/-- `aplicaA s a` aplica la sustitución `s` al átomo `a`. -/
def aplicaA (sust : Sustitucion) (a : Atomo) : Atomo :=
  match a with
  | Atomo.A nombre ts =>
      Atomo.A nombre (ts.map (fun t => aplicaT sust t))

/-- `aplica s o` aplica la sustitución `s` al objetivo `o`. -/
def aplica (sust : Sustitucion) (o : Objetivo) : Objetivo :=
  o.map (fun a => aplicaA sust a)

mutual
  /-- `respuestas' p o n s` calcula las sustituciones respuesta para el
      objetivo `o` en el nivel `n` con sustitución acumulada `s`.  El
      resultado es una lista perezosa porque un objetivo puede tener
      infinitas respuestas (como en Haskell, que es perezoso). -/
  partial def respuestas' (prog : Programa) (o : Objetivo) (n : Nivel)
      (sust : Sustitucion) : Logica.LazyList Sustitucion :=
    if o.isEmpty then
      Logica.LazyList.cons sust (Thunk.mk fun _ => Logica.LazyList.nil)
    else
      Logica.LazyList.concatMap
        (respuestasClausula prog o n sust) prog

  /-- `respuestasClausula p o n s c` calcula las respuestas obtenidas
      usando la cláusula `c` para el objetivo `o`. -/
  partial def respuestasClausula (prog : Programa) (o : Objetivo)
      (n : Nivel) (sust : Sustitucion) (c : Clausula) :
      Logica.LazyList Sustitucion :=
    let us := unificaA (renombraA (cabeza c) n) o.head!
    if us.isEmpty then Logica.LazyList.nil
    else
      let u := us.head!
      respuestas' prog (aplica u (resolvente o c n)) (n + 1)
        (composicion sust u)
end

/-- `respuestas p o` es la lista perezosa de respuestas al objetivo `o`
    mediante el programa `p`. -/
def respuestas (prog : Programa) (o : Objetivo) :
    Logica.LazyList Sustitucion :=
  respuestas' prog o 0 []

-- ---------------------------------------------------------------------
-- Respuestas reducidas
-- ---------------------------------------------------------------------

/-- `unionGeneral xss` es la unión de una lista de listas. -/
def unionGeneral {X : Type} [BEq X] : List (List X) -> List X
  | [] => []
  | xs :: xss => Logica.union xs (unionGeneral xss)

/-- `variablesAtomo a` es la lista de variables del átomo `a`. -/
def variablesAtomo (a : Atomo) : List Variable :=
  match a with
  | Atomo.A _ ts => variablesEnLista ts

/-- `variablesObjetivo o` es la lista de variables del objetivo `o`. -/
def variablesObjetivo (o : Objetivo) : List Variable :=
  unionGeneral (o.map variablesAtomo)

/-- `valor t s` es el valor del término `t` mediante la sustitución
    `s`, aplicando la sustitución repetidamente. -/
partial def valor : Termino -> Sustitucion -> Termino
  | Termino.V vx, sust =>
      match sust.find? (fun par => par.1 == Termino.V vx) with
      | some (_, t) => valor t sust
      | none => Termino.V vx
  | Termino.T nombre ts, sust =>
      Termino.T nombre (ts.map (fun t => valor t sust))

/-- `calculaRespuesta xs s` es la lista de valores de las variables de
    `xs` según la sustitución `s`. -/
def calculaRespuesta (xs : List Variable) (sust : Sustitucion) :
    Sustitucion :=
  xs.map (fun vx => (vx, valor vx sust))

/-- `respuestasReducidas p o` es la lista perezosa de respuestas
    reducidas al objetivo `o` mediante el programa `p`. -/
def respuestasReducidas (prog : Programa) (o : Objetivo) :
    Logica.LazyList Sustitucion :=
  let vars := variablesObjetivo o
  Logica.LazyList.map (fun sust => calculaRespuesta vars sust)
    (respuestas prog o)

-- ---------------------------------------------------------------------
-- Escritura de respuestas
-- ---------------------------------------------------------------------

/-- `escribeLigadura (x, t)` escribe la ligadura `x = t`. -/
def escribeLigadura (lig : Prod Variable Termino) : IO Unit := do
  IO.println s!"{toString lig.1} = {toString lig.2}"

/-- `escribeSustitucion s` escribe las ligaduras de `s`. -/
partial def escribeSustitucion : Sustitucion -> IO Unit
  | [] => IO.println ""
  | lig :: ligs => do
      escribeLigadura lig
      escribeSustitucion ligs

/-- `escribeRespuestaAux n rs` escribe las respuestas numeradas a partir
    de `n`. -/
partial def escribeRespuestaAux : Nat -> Logica.LazyList Sustitucion ->
    IO Unit
  | _, Logica.LazyList.nil => IO.println "No hay más respuestas."
  | n, Logica.LazyList.cons sust susts => do
      IO.println s!"Respuesta {n}:"
      escribeSustitucion sust
      escribeRespuestaAux (n + 1) (Thunk.get susts)

/-- `escribeRespuesta rs` escribe la lista perezosa de respuestas `rs`. -/
def escribeRespuesta (rs : Logica.LazyList Sustitucion) : IO Unit :=
  escribeRespuestaAux 1 rs

/-- `prolog p o` escribe las respuestas reducidas al objetivo `o`
    mediante el programa `p`. -/
def prolog (prog : Programa) (o : Objetivo) : IO Unit := do
  let res := respuestasReducidas prog o
  match res with
  | Logica.LazyList.nil => IO.println "No hay respuesta."
  | _ => escribeRespuesta res

-- ---------------------------------------------------------------------
-- Verificación de los ejemplos del capítulo
-- ---------------------------------------------------------------------

def ejemplosProlog : List Verificacion.Check :=
  [ Verificacion.check "cabeza ej 1"
      (cabeza (p [x], [q [x], r [x]]) == p [x]),
    Verificacion.check "cuerpo ej 1"
      (cuerpo (p [x], [q [x], r [x]]) == [q [x], r [x]]),
    Verificacion.check "renombraT ej 1"
      (renombraT x 3 == Termino.V "x_3"),
    Verificacion.check "renombraT ej 2"
      (renombraT (f [x, y]) 3 == f [Termino.V "x_3", Termino.V "y_3"]),
    Verificacion.check "renombraA ej 1"
      (renombraA (p [x, y]) 3 == p [Termino.V "x_3", Termino.V "y_3"]),
    Verificacion.check "renombra ej 1"
      (renombra [p [x, y], q [f [x], z]] 3 ==
        [p [Termino.V "x_3", Termino.V "y_3"],
         q [f [Termino.V "x_3"], Termino.V "z_3"]]),
    Verificacion.check "resolvente ej 1"
      (resolvente [p [x], q [x]] (p [x], [r [x]]) 3 ==
        [r [Termino.V "x_3"], q [x]]),
    Verificacion.check "aplicaA ej 1"
      (aplicaA [(x, z), (z, f [x, y])] (p [g [x], y]) ==
        p [g [z], y]),
    Verificacion.check "aplica ej 1"
      (aplica [(x, z), (z, f [x, y])] [p [g [x], y], p [z]] ==
        [p [g [z], y], p [f [x, y]]]),
    Verificacion.check "respuestas ej 1"
      (Logica.LazyList.toList (respuestas programa1 [p [x]]) ==
        [[(Termino.V "x_0", Termino.V "x"),
          (Termino.V "x_1", Termino.V "x")]]),
    Verificacion.check "unionGeneral ej 1"
      (unionGeneral [[1]] == [1]),
    Verificacion.check "unionGeneral ej 2"
      (unionGeneral [[1], [1, 2], [2, 3]] == [1, 2, 3]),
    Verificacion.check "variablesAtomo ej 1"
      (variablesAtomo (p [x, f [y, x]]) == [x, y]),
    Verificacion.check "variablesObjetivo ej 1"
      (variablesObjetivo [p [z, f [x, y]], q [y, a, z]] == [z, x, y]),
    Verificacion.check "valor ej 1"
      (valor (f [x]) [(x, g [y]), (y, a)] == f [g [a]]),
    Verificacion.check "calculaRespuesta ej 1"
      (calculaRespuesta [x, z] [(x, g [y]), (y, a), (z, f [x])] ==
        [(x, g [a]), (z, f [g [a]])]),
    Verificacion.check "respuestasReducidas ej 1"
      (Logica.LazyList.toList
        (respuestasReducidas programa2 [suma [x, y, s [o]]]) ==
        [[(x, o), (y, s [o])], [(x, s [o]), (y, o)]]),
    Verificacion.check "respuestasReducidas ej 2"
      (Logica.LazyList.take 3
        (respuestasReducidas programa2 [suma [x, y, z]]) ==
        [[(x, o), (y, z), (z, z)],
         [(x, s [o]), (y, Termino.V "z_0"),
          (z, s [Termino.V "z_0"])],
         [(x, s [s [o]]), (y, Termino.V "z_1"),
          (z, s [s [Termino.V "z_1"]])]]) ]

def verificaProlog : IO (Prod Nat Nat) :=
  Verificacion.verifica ejemplosProlog

end Prolog
