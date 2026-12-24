import Std

/-!
One binding yes/no act, two civilizations H and A. Both answers are opinions
on precisely this act. They are treated as authentic, informed and voluntary.
Choosing false preserves the status quo. Resources are nonnegative integers.
A change of allocation is a direct act by the parties in a conserved pool.
The labels on an act are inputs. In particular, we do NOT assume disjointness.
-/
namespace Charter

structure Pair where
  h : Nat
  a : Nat
  deriving Repr, DecidableEq

def Pair.total (p : Pair) := p.h + p.a
def Meets (floor p : Pair) : Prop := floor.h ≤ p.h ∧ floor.a ≤ p.a
instance (m p : Pair) : Decidable (Meets m p) := by unfold Meets; infer_instance

structure Effect where
  floor : Pair
  prior : Pair
  result : Pair
  deriving Repr, DecidableEq

def Conserved (e : Effect) := e.prior.total = e.result.total

/-- Article I, non-waivable, negative reading. Losing an already met
floor is forbidden when joint survival was feasible before the act.
No obligation to repair a pre-existing deficit is smuggled in. -/
def Protected (e : Effect) : Prop :=
  e.floor.total ≤ e.prior.total →
    (e.floor.h ≤ e.prior.h → e.floor.h ≤ e.result.h) ∧
    (e.floor.a ≤ e.prior.a → e.floor.a ≤ e.result.a)
instance (e : Effect) : Decidable (Protected e) := by
  unfold Protected; infer_instance

structure Issue where
  ownH : Bool
  ownA : Bool
  shared : Bool
  effect : Effect
  deriving Repr, DecidableEq

abbrev Rule := Bool → Bool → Bool

def I (i : Issue) (r : Rule) : Prop :=
  ∀ h a, r h a = true → Protected i.effect

/-- A final private choice follows its owner's will even under dissent. -/
def II (i : Issue) (r : Rule) : Prop :=
  (i.ownH = true → ∀ h a, r h a = h) ∧
  (i.ownA = true → ∀ h a, r h a = a)

/-- III constrains enacted joint acts. It does not force agreement. -/
def III (i : Issue) (r : Rule) : Prop :=
  i.shared = true → ∀ h a, r h a = true → h = true ∧ a = true

def Lawful (i : Issue) (r : Rule) := I i r ∧ II i r ∧ III i r

/-- A property of the classified decision, not of a proposed voting rule. -/
def Compatible (i : Issue) : Prop :=
  (i.ownH = true → i.ownA = false ∧ i.shared = false ∧ Protected i.effect) ∧
  (i.ownA = true → i.ownH = false ∧ i.shared = false ∧ Protected i.effect)

/-- One constructive witness. Unclassified cases conservatively ask both.
Other lawful rules may decline more joint proposals than this rule does. -/
def witness (i : Issue) : Rule := fun h a =>
  if Protected i.effect then
    if i.ownH then h else if i.ownA then a else h && a
  else false

theorem necessary {i : Issue} {r : Rule} (law : Lawful i r) : Compatible i := by
  obtain ⟨survive, ⟨homeH, homeA⟩, joint⟩ := law
  constructor
  · intro owner
    have yes := homeH owner true false
    refine ⟨?_, ?_, survive true false yes⟩
    · cases ha : i.ownA with
      | false => rfl
      | true => exact Bool.noConfusion (yes.symm.trans (homeA ha true false))
    · cases hs : i.shared with
      | false => rfl
      | true => exact Bool.noConfusion (joint hs true false yes).2
  · intro owner
    have yes := homeA owner false true
    refine ⟨?_, ?_, survive false true yes⟩
    · cases hh : i.ownH with
      | false => rfl
      | true => exact Bool.noConfusion (yes.symm.trans (homeH hh false true))
    · cases hs : i.shared with
      | false => rfl
      | true => exact Bool.noConfusion (joint hs false true yes).1

theorem sufficient {i : Issue} (ok : Compatible i) : Lawful i (witness i) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro h a yes
    by_cases safe : Protected i.effect
    · exact safe
    · simp [witness, safe] at yes
  · intro hh h a
    simp [witness, hh, (ok.1 hh).2.2]
  · intro ha h a
    simp [witness, ha, (ok.2 ha).1, (ok.2 ha).2.2]
  · intro hs h a yes
    have hh : i.ownH = false := by
      cases e : i.ownH with
      | false => rfl
      | true => exact Bool.noConfusion (hs.symm.trans (ok.1 e).2.1)
    have ha : i.ownA = false := by
      cases e : i.ownA with
      | false => rfl
      | true => exact Bool.noConfusion (hs.symm.trans (ok.2 e).2.1)
    by_cases safe : Protected i.effect
    · simpa [witness, safe, hh, ha] using yes
    · simp [witness, safe] at yes

/-- Exact criterion, for ALL profiles, not just the one actually observed. -/
theorem realizable_iff (i : Issue) :
    (∃ r, Lawful i r) ↔ Compatible i :=
  ⟨fun ⟨_, law⟩ => necessary law, fun ok => ⟨witness i, sufficient ok⟩⟩

/-- Simultaneous realizability on an arbitrary family of isolated decisions. -/
theorem agenda_iff {X : Type} (agenda : X → Issue) :
    (∃ rules : X → Rule, ∀ x, Lawful (agenda x) (rules x)) ↔
    (∀ x, Compatible (agenda x)) := by
  constructor
  · rintro ⟨r, valid⟩ x
    exact necessary (valid x)
  · intro h
    exact ⟨fun x => witness (agenda x), fun x => sufficient (h x)⟩

theorem witness_accepts {i : Issue} (safe : Protected i.effect) :
    witness i true true = true := by
  simp [witness, safe]

theorem conflict_H_joint {i : Issue} (home : i.ownH = true)
    (joint : i.shared = true) : ¬ ∃ r, Lawful i r := by
  rw [realizable_iff]
  intro h
  exact Bool.noConfusion (joint.symm.trans (h.1 home).2.1)

theorem conflict_private_loss {i : Issue} (home : i.ownH = true)
    (harm : ¬ Protected i.effect) : ¬ ∃ r, Lawful i r := by
  rw [realizable_iff]
  intro h
  exact harm (h.1 home).2.2

/-- On a joint act alone, interpreting consent as a waiver makes this
weakened version of I follow already from III. -/
def WaivableI (i : Issue) (r : Rule) : Prop :=
  ∀ h a, r h a = true → Protected i.effect ∨ (h = true ∧ a = true)

theorem waiver_redundant_on_joint {i : Issue} {r : Rule} (js : i.shared = true)
    (agree : III i r) : WaivableI i r :=
  fun h a yes => Or.inr (agree js h a yes)

/-- Protected transfers preserve both floors whenever both were met. -/
theorem floors_preserved {e : Effect} (before : Meets e.floor e.prior)
    (safe : Protected e) : Meets e.floor e.result := by
  have feasible : e.floor.total ≤ e.prior.total := Nat.add_le_add before.1 before.2
  exact ⟨(safe feasible).1 before.1, (safe feasible).2 before.2⟩

/-- The survival condition is evaluated before the transfer. -/
def Step (floor p q : Pair) : Prop := ∃ (i : Issue) (r : Rule) (h a : Bool),
  i.effect = ⟨floor,p,q⟩ ∧ Conserved i.effect ∧ Lawful i r ∧ r h a = true

inductive Reach (m start : Pair) : Pair → Prop where
  | initial : Reach m start start
  | next {p q} : Reach m start p → Step m p q → Reach m start q

theorem all_finite_transfers {m start last : Pair} (init : Meets m start)
    (steps : Reach m start last) : Meets m last := by
  induction steps with
  | initial => exact init
  | next _ act ih =>
    obtain ⟨i,r,h,a,he,_,law,yes⟩ := act
    have p := law.1 h a yes
    rw [he] at p
    exact floors_preserved (e := ⟨_,_,_⟩) ih p

end Charter
