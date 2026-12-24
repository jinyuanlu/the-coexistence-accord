import CharterCore

/-! Drop one article at a time, keeping the SAME domain of institutions.
The agenda below includes private choices by both parties, a beneficial
or neutral shared act, a lopsided yet safe act, and a harmful transfer. -/
namespace Charter

def domesticH : Issue := ⟨true,false,false,⟨⟨35,35⟩,⟨50,50⟩,⟨50,50⟩⟩⟩
def domesticA : Issue := {domesticH with ownH := false, ownA := true}
def joint (x y : Nat) : Issue :=
  ⟨false,false,true,⟨⟨35,35⟩,⟨50,50⟩,⟨x,y⟩⟩⟩

inductive Question where
  | hGoal | aGoal | equal | surplus | deprivation
  deriving Repr, DecidableEq

def item : Question → Issue
  | .hGoal => domesticH
  | .aGoal => domesticA
  | .equal => joint 50 50
  | .surplus => joint 65 35
  | .deprivation => joint 80 20

theorem physical_agenda (x : Question) : Conserved (item x).effect := by
  cases x <;> unfold Conserved <;> decide

theorem agenda_compatible (x : Question) : Compatible (item x) := by
  cases x <;> unfold Compatible <;> decide

theorem jointly_consistent :
    ∃ rules : Question → Rule, ∀ x, Lawful (item x) (rules x) :=
  (agenda_iff item).mpr agenda_compatible

/-- A non-vacuous witness accepts each side's private goal under dissent,
permits a consensual unequal split, and rejects an agreed deprivation. -/
theorem nontrivial :
    witness domesticH true false = true ∧
    witness domesticA false true = true ∧
    witness (joint 65 35) true true = true ∧
    witness (joint 65 35) true false = false ∧
    witness (joint 80 20) true true = false := by decide

abbrev Institution := Question → Rule
def Upholds (P : Issue → Rule → Prop) (inst : Institution) :=
  ∀ x, P (item x) (inst x)

def withoutI : Institution
  | .deprivation => fun h a => h && a
  | x => witness (item x)

def withoutII : Institution
  | .hGoal => fun h a => h && a
  | x => witness (item x)

def withoutIII : Institution
  | .surplus => fun h _ => h
  | x => witness (item x)

theorem I_independent :
    ∃ inst, Upholds II inst ∧ Upholds III inst ∧ ¬ Upholds I inst := by
  refine ⟨withoutI, ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [II, withoutI, item, domesticA, domesticH, joint, witness, Protected, Pair.total]
  · intro x
    cases x <;> simp [III, withoutI, item, domesticA, domesticH, joint, witness, Protected, Pair.total]
  · intro h
    have bad := h .deprivation true true rfl
    exact (by decide : ¬ Protected (item .deprivation).effect) bad

theorem II_independent :
    ∃ inst, Upholds I inst ∧ Upholds III inst ∧ ¬ Upholds II inst := by
  refine ⟨withoutII, ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [I, withoutII, item, domesticA, domesticH, joint, witness, Protected, Pair.total]
  · intro x
    cases x <;> simp [III, withoutII, item, domesticA, domesticH, joint, witness, Protected, Pair.total]
  · intro h
    have bad := (h .hGoal).1 rfl true false
    exact Bool.noConfusion bad

theorem III_independent :
    ∃ inst, Upholds I inst ∧ Upholds II inst ∧ ¬ Upholds III inst := by
  refine ⟨withoutIII, ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [I, withoutIII, item, domesticA, domesticH, joint, witness, Protected, Pair.total]
  · intro x
    cases x <;> simp [II, withoutIII, item, domesticA, domesticH, joint, witness, Protected, Pair.total]
  · intro h
    have bad := (h .surplus rfl true false rfl).2
    exact Bool.noConfusion bad

/-- A live consent rule can still remain blocked forever under persistent
dissent. No strategic claim about how the votes arose is made. -/
theorem persistent_dissent {i : Issue} (j : i.shared = true)
    (rules : Nat → Rule) (obeys : ∀ t, III i (rules t))
    (h a : Nat → Bool) (disagree : ∀ t, h t ≠ a t) :
    ¬ ∃ t, rules t (h t) (a t) = true := by
  rintro ⟨t, yes⟩
  have votes := obeys t j (h t) (a t) yes
  exact disagree t (votes.1.trans votes.2.symm)

/-- Even unanimous support is not in itself a duty to enact a proposal. -/
theorem agreement_not_liveness :
    ∃ r, Lawful (joint 65 35) r ∧ r true true = false := by
  exact ⟨fun _ _ => false, by simp [Lawful, I, II, III, joint], rfl⟩

/-- Article I in its negative reading does not require restoration. -/
theorem no_automatic_rescue :
    let e : Effect := ⟨⟨35,35⟩,⟨80,20⟩,⟨80,20⟩⟩
    Protected e ∧ ¬ Meets e.floor e.result ∧ e.floor.total ≤ e.prior.total := by decide

def conflict : Issue := {domesticH with shared := true}
theorem overlap_impossible : ¬ ∃ r, Lawful conflict r :=
  conflict_H_joint rfl rfl

/-- A safe internal goal need not impose a joint duty to supply resources. -/
theorem separated_choices :
    Lawful domesticH (witness domesticH) ∧
    Lawful (joint 65 35) (witness (joint 65 35)) ∧
    witness domesticH true false = true ∧ witness (joint 65 35) true false = false :=
  ⟨sufficient (agenda_compatible .hGoal), sufficient (agenda_compatible .surplus),
    by decide, by decide⟩

end Charter
