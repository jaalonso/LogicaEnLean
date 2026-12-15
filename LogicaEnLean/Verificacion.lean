-- Verificacion.lean
-- Infraestructura mínima de verificación de ejemplos.
-- Sustituye a la librería Test.HUnit usada en el libro original.
-- =====================================================================

/-!
En el libro original los ejemplos se comprobaban con `Test.HUnit`.
Aquí se define una infraestructura muy sencilla: una lista de casos,
cada uno con un nombre y un booleano, y una función que los ejecuta,
informa de los fallos y devuelve el número de casos y de fallos.
-/

namespace Verificacion

/-- Un caso de prueba: un nombre descriptivo y el resultado esperado. -/
structure Check where
  nombre : String
  ok : Bool
  deriving Repr

/-- Construye un caso de prueba. -/
def check (nombre : String) (ok : Bool) : Check :=
  { nombre := nombre, ok := ok }

/-- Ejecuta una lista de comprobaciones y muestra el resumen. -/
def verifica (checks : List Check) : IO (Prod Nat Nat) := do
  let fallos := checks.filter (fun c => !c.ok)
  for c in fallos do
    IO.println s!"FALLO: {c.nombre}"
  IO.println s!"Casos: {checks.length}  Fallos: {fallos.length}"
  return (checks.length, fallos.length)

end Verificacion
