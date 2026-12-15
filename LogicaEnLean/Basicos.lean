-- Basicos.lean
-- Utilidades generales sobre listas usadas en los demás módulos.
-- Traducción a Lean 4 de las funciones de Data.List usadas en el libro
-- original "Lógica en Haskell" de José A. Alonso Jiménez.
-- =====================================================================

/-!
Este módulo reúne pequeñas utilidades sobre listas que en Haskell
proceden de `Data.List` y que, para que el comportamiento de los
algoritmos sea exactamente el mismo que en el libro original, se
definen aquí de forma explícita.

En Lean 4 la igualdad sobre un tipo arbitrario se obtiene mediante una
instancia de `BEq` y el orden mediante `Ord`.  Por eso las
funciones de este módulo reciben esos parámetros implícitos.
-/

namespace Logica

-- ---------------------------------------------------------------------
-- Pertenencia y eliminación de la primera ocurrencia
-- ---------------------------------------------------------------------

/-- `member x xs` se verifica si `x` pertenece a `xs`. -/
def member {X : Type} [BEq X] (x : X) (xs : List X) : Bool :=
  xs.any (fun y => x == y)

/-- `deleteFirst x xs` elimina la primera ocurrencia de `x` en `xs`. -/
def deleteFirst {X : Type} [BEq X] (x : X) : List X -> List X
  | [] => []
  | y :: ys => if x == y then ys else y :: deleteFirst x ys

-- ---------------------------------------------------------------------
-- Unión, intersección y eliminación de repeticiones
-- ---------------------------------------------------------------------

/-- `union xs ys` es la unión de `xs` e `ys`.  Los elementos de `xs`
    aparecen primero y se conservan las repeticiones de `xs`. -/
def union {X : Type} [BEq X] (xs ys : List X) : List X :=
  xs ++ xs.foldl (fun acc x => deleteFirst x acc) ys

/-- `intersect xs ys` es la intersección de `xs` e `ys`; conserva el
    orden (y las posibles repeticiones) de `xs`. -/
def intersect {X : Type} [BEq X] (xs ys : List X) : List X :=
  xs.filter (fun x => member x ys)

/-- `nubAux xs vistos` elimina de `xs` los elementos que ya aparecen en
    `vistos`, conservando la primera aparición. -/
def nubAux {X : Type} [BEq X] : List X -> List X -> List X
  | [], _ => []
  | x :: xs, vistos =>
      if member x vistos then nubAux xs vistos
      else x :: nubAux xs (x :: vistos)

/-- `nub xs` elimina las repeticiones de elementos de `xs`. -/
def nub {X : Type} [BEq X] (xs : List X) : List X :=
  nubAux xs []

/-- `unionGeneral xss` es la unión de la lista de conjuntos `xss`. -/
def unionGeneral {X : Type} [BEq X] : List (List X) -> List X
  | [] => []
  | x :: xs => union x (unionGeneral xs)

-- ---------------------------------------------------------------------
-- Ordenación y subconjuntos
-- ---------------------------------------------------------------------

/-- `sortList xs` ordena `xs` de menor a mayor según `Ord`. -/
def sortList {X : Type} [Ord X] (xs : List X) : List X :=
  xs.mergeSort (fun a b => compare a b != Ordering.gt)

/-- `subconjuntos xs` es la lista de todos los subconjuntos de `xs`.
    Por ejemplo, `subconjuntos [1,2,3]` produce
    `[[1,2,3],[1,2],[1,3],[1],[2,3],[2],[3],[]]`. -/
def subconjuntos {X : Type} : List X -> List (List X)
  | [] => [[]]
  | x :: xs =>
      let xss := subconjuntos xs
      xss.map (fun ys => x :: ys) ++ xss

end Logica

namespace Logica

-- ---------------------------------------------------------------------
-- Listas perezosas
-- ---------------------------------------------------------------------

/-- `LazyList X` es una lista potencialmente infinita con cola
    perezosa.  Se usa para reproducir la evaluación perezosa de Haskell
    en el cálculo de respuestas de Prolog: un objetivo puede tener
    infinitas respuestas y sólo se piden las primeras. -/
inductive LazyList (X : Type) where
  | nil : LazyList X
  | cons : X -> Thunk (LazyList X) -> LazyList X

instance {X : Type} : Inhabited (LazyList X) := { default := LazyList.nil }
instance {X : Type} : Nonempty (LazyList X) := Nonempty.intro LazyList.nil

namespace LazyList

/-- `append xs ys` concatena la lista perezosa `xs` con `ys`, sin
    evaluar `ys` hasta que haga falta. -/
partial def append {X : Type} (xs : LazyList X) (ys : Thunk (LazyList X)) :
    LazyList X :=
  match xs with
  | LazyList.nil => Thunk.get ys
  | LazyList.cons x xt =>
      LazyList.cons x (Thunk.mk fun _ => append (Thunk.get xt) ys)

/-- `concatMap f xs` aplica `f` a cada elemento de `xs` y concatena los
    resultados de forma perezosa. -/
partial def concatMap {X Y : Type} (f : X -> LazyList Y) (xs : List X) :
    LazyList Y :=
  match xs with
  | [] => LazyList.nil
  | a :: rest =>
      append (f a) (Thunk.mk fun _ => concatMap f rest)

/-- `map f xs` aplica `f` a cada elemento de la lista perezosa `xs`. -/
partial def map {X Y : Type} (f : X -> Y) (xs : LazyList X) : LazyList Y :=
  match xs with
  | LazyList.nil => LazyList.nil
  | LazyList.cons x xt =>
      LazyList.cons (f x) (Thunk.mk fun _ => map f (Thunk.get xt))

/-- `take n xs` toma los primeros `n` elementos de la lista perezosa. -/
partial def take {X : Type} : Nat -> LazyList X -> List X
  | 0, _ => []
  | _, LazyList.nil => []
  | n + 1, LazyList.cons x xt => x :: take n (Thunk.get xt)

/-- `toList xs` convierte en lista una lista perezosa finita. -/
partial def toList {X : Type} : LazyList X -> List X
  | LazyList.nil => []
  | LazyList.cons x xt => x :: toList (Thunk.get xt)

end LazyList

end Logica
