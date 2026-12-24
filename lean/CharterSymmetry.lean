import CharterCore

/-! Does relabeling the civilizations change which institutions are lawful? -/
namespace Charter

def Pair.flip (p : Pair) : Pair := ⟨p.a,p.h⟩
def Effect.flip (e : Effect) : Effect :=
  ⟨e.floor.flip, e.prior.flip, e.result.flip⟩
def Issue.flip (i : Issue) : Issue := ⟨i.ownA,i.ownH,i.shared,i.effect.flip⟩
def reverseRule (r : Rule) : Rule := fun h a => r a h

theorem protection_flip (e : Effect) : Protected e.flip ↔ Protected e := by
  simp only [Protected, Effect.flip, Pair.flip, Pair.total]
  rw [Nat.add_comm e.floor.a e.floor.h, Nat.add_comm e.prior.a e.prior.h]
  constructor <;> intro h k <;> exact (h k).symm

theorem lawful_flip_one {i : Issue} {r : Rule} (law : Lawful i r) :
    Lawful i.flip (reverseRule r) := by
  obtain ⟨survive, ⟨hh, ha⟩, joint⟩ := law
  refine ⟨fun x y yes => (protection_flip i.effect).mpr (survive y x yes),
     ⟨fun a x y => ha a y x, fun a x y => hh a y x⟩, ?_⟩
  intro shared x y yes
  exact (joint shared y x yes).symm

theorem exchange_symmetry (i : Issue) (r : Rule) :
    Lawful i.flip (reverseRule r) ↔ Lawful i r :=
  ⟨fun h => lawful_flip_one h, fun h => lawful_flip_one h⟩

/-- An allocation witness need not be egalitarian or hostage to vetoes over
unrelated local choices. Every feasible split can be ratified in this model. -/
theorem every_safe_joint_allocation (m old new : Pair)
    (physical : old.total = new.total) (enough : Meets m new) :
    Step m old new := by
  let i : Issue := ⟨false,false,true,⟨m,old,new⟩⟩
  have safe : Protected i.effect := fun _ => ⟨fun _ => enough.1, fun _ => enough.2⟩
  exact ⟨i, witness i, true, true, rfl, physical,
    sufficient (by simp [Compatible, i]), witness_accepts safe⟩

/-- Exact reachability, assuming the parties are free to agree on any safe
allocation. An existence claim about possible choices, not an obligation. -/
theorem permitted_iff {m old new : Pair} (init : Meets m old) :
    Step m old new ↔ old.total = new.total ∧ Meets m new := by
  constructor
  · rintro ⟨i,r,h,a,eq,phys,law,yes⟩
    have safe := law.1 h a yes
    rw [eq] at phys safe
    exact ⟨phys, floors_preserved (e := ⟨_,_,_⟩) init safe⟩
  · rintro ⟨phys,live⟩
    exact every_safe_joint_allocation _ _ _ phys live

theorem distinct_splits :
    let m := Pair.mk 35 35
    let old := Pair.mk 50 50
    Step m old ⟨65,35⟩ ∧ Step m old ⟨35,65⟩ := by
  exact ⟨every_safe_joint_allocation _ _ _ rfl (by decide),
         every_safe_joint_allocation _ _ _ rfl (by decide)⟩

end Charter
