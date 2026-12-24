import CharterCore

/-!
Who decides who decides? Two distinct problems:
* Does a proposed classification have a finite justification?
* Can a particular act be resolved without settling its classification?

Article III alone does not say that every use of it needs a new vote on
its own jurisdiction. The review chain below tests that extra premise.
-/
namespace Charter.Jurisdiction

/-! A basis is accepted independently of this chain of reviews. A higher
question concerns authority to settle the present one. Consent records
agreement to the particular ruling, not merely agreement to hold a vote. -/
structure Chain (Q : Type) where
  higher : Q → Q
  basis : Q → Prop
  consent : Q → Prop

variable {Q : Type}

inductive Grounded (c : Chain Q) : Q → Prop
  | basic {q} : c.basis q → Grounded c q
  | review {q} : c.consent q → Grounded c (c.higher q) → Grounded c q

def level (c : Chain Q) (q : Q) : Nat → Q
  | 0 => q
  | n+1 => level c (c.higher q) n

/-- A finite chain to an accepted basis is necessary and sufficient.
No global upper bound on depth is assumed. -/
theorem finite_iff (c : Chain Q) (q : Q) :
    Grounded c q ↔ ∃ n, c.basis (level c q n) ∧
      ∀ k, k < n → c.consent (level c q k) := by
  constructor
  · intro proof
    induction proof with
    | basic h => exact ⟨0, h, fun k lt => (Nat.not_lt_zero k lt).elim⟩
    | review yes _ ih =>
      obtain ⟨n, root, prior⟩ := ih
      refine ⟨n+1, root, ?_⟩
      rintro (_ | k) lt
      · exact yes
      · exact prior k (Nat.lt_of_succ_lt_succ lt)
  · rintro ⟨n, root, prior⟩
    induction n generalizing q with
    | zero => exact .basic root
    | succ n ih =>
      exact .review (prior 0 (Nat.zero_lt_succ n))
        (ih (c.higher q) root (fun k lt => prior (k+1) (Nat.succ_lt_succ lt)))

/-- A preaccepted procedure can ground the next decision directly.
Whether the parties actually accept it is an input. -/
theorem one_review_iff {c : Chain Q} {q : Q}
    (fresh : ¬ c.basis q) (mandate : c.basis (c.higher q)) :
    Grounded c q ↔ c.consent q := by
  constructor
  · intro h
    cases h with
    | basic b => exact (fresh b).elim
    | review yes _ => exact yes
  · exact fun yes => .review yes (.basic mandate)

/-- Local equations for validity can have multiple solutions. -/
def Fixed (c : Chain Q) (v : Q → Prop) : Prop :=
  ∀ q, v q ↔ c.basis q ∨ (c.consent q ∧ v (c.higher q))

theorem grounded_fixed (c : Chain Q) : Fixed c (Grounded c) := by
  intro q
  constructor
  · intro proof
    cases proof with
    | basic b => exact .inl b
    | review yes h => exact .inr ⟨yes,h⟩
  · rintro (b | ⟨yes,h⟩)
    · exact .basic b
    · exact .review yes h

theorem grounded_least {c : Chain Q} {v : Q → Prop} (ok : Fixed c v)
    {q : Q} (proof : Grounded c q) : v q := by
  induction proof with
  | basic h => exact (ok _).mpr (.inl h)
  | review yes _ ih => exact (ok _).mpr (.inr ⟨yes,ih⟩)

def unanchored (higher : Q → Q) : Chain Q := ⟨higher, fun _ => False, fun _ => True⟩

/-- Covers an infinite ladder, a self-loop and cycles of any length.
Here every review has unanimous consent but no independent basis. -/
theorem no_finite_proof (higher : Q → Q) (q : Q) :
    ¬ Grounded (unanchored higher) q := by
  intro proof
  obtain ⟨_, impossible, _⟩ := (finite_iff ..).mp proof
  exact impossible

theorem self_reference (v : Q → Prop) : Fixed (unanchored id) v := by
  intro q
  simp [unanchored]

theorem ladder_ambiguous :
    Fixed (unanchored Nat.succ) (fun _ => True) ∧
    Fixed (unanchored Nat.succ) (fun _ => False) ∧
    ¬ Grounded (unanchored Nat.succ) 0 := by
  exact ⟨by intro q; simp [unanchored], by intro q; simp [unanchored], no_finite_proof _ _⟩

/-! Now hold the physical effect fixed. Each interpretation is individually
exclusive. Uncertainty between possible labels is different from imposing
incompatible labels on the same act. -/
inductive Scope where
  | localH | localA | joint
  deriving DecidableEq

def issue (e : Effect) : Scope → Issue
  | .localH => ⟨true, false, false, e⟩
  | .localA => ⟨false, true, false, e⟩
  | .joint => ⟨false, false, true, e⟩

def decideBy : Scope → Rule
  | .localH => fun h _ => h
  | .localA => fun _ a => a
  | .joint => fun h a => h && a

theorem classified_lawful {e : Effect} (safe : Protected e) (s : Scope) :
    Lawful (issue e s) (decideBy s) := by
  cases s <;> simp [Lawful, I, II, III, issue, decideBy, safe]

/-- Which rule is in force can be recovered from its two dissenting
ballots. These are tests of a rule, not extra votes required of anyone. -/
def decode (r : Rule) : Scope :=
  if r true false then .localH else if r false true then .localA else .joint

theorem decode_lawful {e : Effect} {s : Scope} {r : Rule}
    (law : Lawful (issue e s) r) : decode r = s := by
  cases s with
  | localH => simp [decode, law.2.1.1 rfl]
  | localA => simp [decode, law.2.1.2 rfl]
  | joint =>
    have noH : r true false ≠ true := fun yes => Bool.noConfusion (law.2.2 rfl _ _ yes).2
    have noA : r false true ≠ true := fun yes => Bool.noConfusion (law.2.2 rfl _ _ yes).1
    simp [decode, noH, noA]

/-- A procedure seeing only evidence about jurisdiction must handle every
possible ballot in each world. Evidence can include a prior mandate, a
public record, or an entire transcript available before the ballot. -/
theorem total_iff {World Signal : Type} (scope : World → Scope) (view : World → Signal)
    (effect : World → Effect) (safe : ∀ w, Protected (effect w)) :
    (∃ resolve : Signal → Rule, ∀ w, Lawful (issue (effect w) (scope w)) (resolve (view w))) ↔
    (∃ classify : Signal → Scope, ∀ w, classify (view w) = scope w) := by
  constructor
  · rintro ⟨resolve, ok⟩
    exact ⟨fun signal => decode (resolve signal), fun w => decode_lawful (ok w)⟩
  · rintro ⟨classify, ok⟩
    refine ⟨fun signal => decideBy (classify signal), ?_⟩
    intro w
    dsimp only
    rw [ok w]
    exact classified_lawful (safe w) (scope w)

theorem indistinguishable {World Signal : Type} {scope : World → Scope}
    {view : World → Signal} {effect : World → Effect} {x y : World}
    (same : view x = view y) (different : scope x ≠ scope y) :
    ¬ ∃ resolve : Signal → Rule, ∀ w, Lawful (issue (effect w) (scope w)) (resolve (view w)) := by
  rintro ⟨resolve, law⟩
  have eq := decode_lawful (law x)
  rw [same, decode_lawful (law y)] at eq
  exact different eq.symm

/-! For a single ballot, several classifications can permit the same
outcome. Feasibility is weaker than being mandated by every lawful rule. -/
def Permitted (e : Effect) (s : Scope) (h a d : Bool) : Prop :=
  ∃ r, Lawful (issue e s) r ∧ r h a = d

theorem localH_iff {e : Effect} (safe : Protected e) (h a d : Bool) :
    Permitted e .localH h a d ↔ d = h := by
  constructor
  · rintro ⟨r, law, rfl⟩
    exact law.2.1.1 rfl h a
  · rintro rfl
    exact ⟨_, classified_lawful safe .localH, rfl⟩

theorem joint_iff {e : Effect} (safe : Protected e) (h a d : Bool) :
    Permitted e .joint h a d ↔ (d = true → h = true ∧ a = true) := by
  constructor
  · rintro ⟨r, law, rfl⟩
    exact law.2.2 rfl h a
  · intro ok
    cases d with
    | false => exact ⟨fun _ _ => false, by simp [Lawful,I,II,III,issue], rfl⟩
    | true =>
      obtain ⟨rfl,rfl⟩ := ok rfl
      exact ⟨_, classified_lawful safe .joint, rfl⟩

/-- If the only possibilities are H's own decision or a shared one, the
sole unresolved ballot has H in favor and A opposed. None is an absence
of a common decision, not a new veto or an authorization to proceed. -/
def partialH (h a : Bool) : Option Bool :=
  if h && !a then none else some h

theorem partial_iff {e : Effect} (safe : Protected e) (h a d : Bool) :
    partialH h a = some d ↔
      Permitted e .localH h a d ∧ Permitted e .joint h a d := by
  rw [localH_iff safe, joint_iff safe]
  cases h <;> cases a <;> cases d <;> decide

/-- The same decision can be permissible under all three scopes exactly
when the parties agree on that decision. No agreement on title is needed
for this intersection test. -/
theorem all_scopes_iff {e : Effect} (safe : Protected e) (h a d : Bool) :
    (∀ s, Permitted e s h a d) ↔ d = h ∧ d = a := by
  constructor
  · intro all
    obtain ⟨r, law, out⟩ := all .localA
    exact ⟨(localH_iff safe h a d).mp (all .localH), out.symm.trans (law.2.1.2 rfl h a)⟩
  · rintro ⟨rfl, rfl⟩ s
    refine ⟨_, classified_lawful safe s, ?_⟩
    cases s <;> simp [decideBy]

theorem no_disputed_answer {e : Effect} (safe : Protected e) :
    ¬ ∃ d, Permitted e .localH true false d ∧ Permitted e .joint true false d := by
  rintro ⟨d, both⟩
  have impossible := (partial_iff safe true false d).mpr both
  cases impossible

/-- Time or a coin toss cannot settle that ballot while both scopes remain
possible and every returned answer must be allowed under both. A prior
mandate that changes the applicable rule would change these premises. -/
theorem still_unresolved {e : Effect} (safe : Protected e) {Signal : Type}
    (resolve : Signal → Option Bool)
    (ok : ∀ z d, resolve z = some d →
      Permitted e .localH true false d ∧ Permitted e .joint true false d) :
    ∀ z, resolve z = none := by
  intro z
  cases hz : resolve z with
  | none => rfl
  | some d => exact (no_disputed_answer safe ⟨d, ok z d hz⟩).elim

/-- Consent on the act cannot override an Article I violation. -/
theorem unsafe_rejected {e : Effect} (loss : ¬ Protected e) (s : Scope) (h a : Bool) :
    ¬ Permitted e s h a true := by
  rintro ⟨r, law, yes⟩
  have safety := law.1 h a yes
  cases s <;> exact loss safety

example : ¬ Grounded (unanchored id) 0 := no_finite_proof _ _
example (agree : Prop) :
    Grounded ⟨Nat.succ, fun i => i = 1, fun _ => agree⟩ 0 ↔ agree :=
  one_review_iff (by decide : (0 : Nat) ≠ 1) rfl
example : partialH false true = some false := rfl
example : partialH true true = some true := rfl
example : partialH true false = none := rfl

end Charter.Jurisdiction
