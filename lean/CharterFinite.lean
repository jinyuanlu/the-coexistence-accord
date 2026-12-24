import CharterIndependence

/-! Enumerate the full set of Boolean truth tables, independent of the
construction 'witness'. This is a regression test, not the universal proof. -/
namespace Charter.Finite

instance (i : Issue) (r : Rule) : Decidable (I i r) := by unfold I; infer_instance
instance (i : Issue) (r : Rule) : Decidable (II i r) := by unfold II; infer_instance
instance (i : Issue) (r : Rule) : Decidable (III i r) := by unfold III; infer_instance
instance (i : Issue) (r : Rule) : Decidable (Lawful i r) := by unfold Lawful; infer_instance
instance (i : Issue) : Decidable (Compatible i) := by unfold Compatible; infer_instance

def bits := [false,true]

def tables : List Rule :=
  bits.flatMap fun ff => bits.flatMap fun ft =>
  bits.flatMap fun tf => bits.map fun tt =>
    fun x y => if x then (if y then tt else tf) else (if y then ft else ff)

def cases16 : List Issue :=
  bits.flatMap fun h => bits.flatMap fun a =>
  bits.flatMap fun j => [(joint 65 35).effect, (joint 80 20).effect].map fun e =>
    ⟨h,a,j,e⟩

def count (i : Issue) := (tables.filter (fun r => decide (Lawful i r))).length
def checks := cases16.all fun i => decide (Compatible i) == decide (0 < count i)
def counts := cases16.map count

example : checks = true := by decide
example : counts = [16,1,2,1,1,0,0,0,1,0,0,0,0,0,0,0] := by decide
example : cases16.length * tables.length = 256 := by decide

def showBit (x : Bool) := if x then "1" else "0"
def report : IO Unit := do
  IO.println "ownH,ownA,shared,protected,lawful_tables,total_tables"
  for i in cases16 do
    IO.println s!"{showBit i.ownH},{showBit i.ownA},{showBit i.shared},{showBit (decide (Protected i.effect))},{count i},{tables.length}"

end Charter.Finite
