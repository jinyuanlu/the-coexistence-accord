import CharterCore

/-! For a fixed classified, binding yes/no proposal, where may TWO lawful
rules disagree? This does not fix which proposals may be put on the agenda. -/
namespace Charter

def Classified (i : Issue) :=
  i.ownH = true ∨ i.ownA = true ∨ i.shared = true

/-- On covered acts the constructive witness allows every authorization
possible under any lawful rule. It need not be compulsory. -/
theorem widest {i : Issue} {r : Rule} {h a : Bool}
    (known : Classified i) (law : Lawful i r) (yes : r h a = true) :
    witness i h a = true := by
  have safe := law.1 h a yes
  by_cases hh : i.ownH = true
  · have x : h = true := (law.2.1.1 hh h a).symm.trans yes
    simp [witness, safe, hh, x]
  by_cases ha : i.ownA = true
  · have y : a = true := (law.2.1.2 ha h a).symm.trans yes
    simp [witness, safe, hh, ha, y]
  have joint := (known.resolve_left hh).resolve_left ha
  have v := law.2.2 joint h a yes
  simp [witness, safe, v.1, v.2]

/-- Exact residual freedom under the necessary-only reading of consent. -/
theorem discretion_iff {i : Issue} (known : Classified i)
    (ok : Compatible i) (h a : Bool) :
    (∃ r s, Lawful i r ∧ Lawful i s ∧ r h a ≠ s h a) ↔
    i.shared = true ∧ Protected i.effect ∧ h = true ∧ a = true := by
  constructor
  · rintro ⟨r,s,hr,hs,ne⟩
    have j : i.shared = true := by
      rcases known with owner | owner | j
      · exact False.elim (ne ((hr.2.1.1 owner h a).trans (hs.2.1.1 owner h a).symm))
      · exact False.elim (ne ((hr.2.1.2 owner h a).trans (hs.2.1.2 owner h a).symm))
      · exact j
    cases x : r h a with
    | true => exact ⟨j,hr.1 h a x,hr.2.2 j h a x⟩
    | false =>
      have y : s h a = true := by
        cases e : s h a with
        | true => rfl
        | false => exact False.elim (ne (x.trans e.symm))
      exact ⟨j,hs.1 h a y,hs.2.2 j h a y⟩
  · rintro ⟨j,safe,rfl,rfl⟩
    have noH : i.ownH ≠ true := fun hh => Bool.noConfusion (j.symm.trans (ok.1 hh).2.1)
    have noA : i.ownA ≠ true := fun ha => Bool.noConfusion (j.symm.trans (ok.2 ha).2.1)
    have stop : Lawful i (fun _ _ => false) := by
      simp [Lawful, I, II, III, noH, noA]
    refine ⟨witness i, fun _ _ => false, sufficient ok, stop, ?_⟩
    simp [witness_accepts safe]

/-- Alternative reading: ratification suffices for authorization of
a protected shared motion. This says nothing about physical execution. -/
def Binding (i : Issue) (r : Rule) : Prop :=
  i.shared = true → Protected i.effect → r true true = true

theorem witness_binding (i : Issue) : Binding i (witness i) :=
  fun _ safe => witness_accepts safe

theorem binding_unique {i : Issue} (known : Classified i) (ok : Compatible i) :
    ∃ r, Lawful i r ∧ Binding i r ∧
      ∀ s, Lawful i s → Binding i s → ∀ h a, s h a = r h a := by
  have law := sufficient ok
  refine ⟨witness i, law, witness_binding i, ?_⟩
  intro s ls bs h a
  apply Decidable.byContradiction
  intro ne
  obtain ⟨j, safe, rfl, rfl⟩ := (discretion_iff known ok h a).mp
    ⟨s, witness i, ls, law, ne⟩
  exact ne ((bs j safe).trans (witness_accepts safe).symm)

end Charter
