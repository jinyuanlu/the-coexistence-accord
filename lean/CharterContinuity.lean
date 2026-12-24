import CharterReview

/-!
A term may expire without the physical system holding its last output.
We distinguish the last pre-expiry flow, the no-deal flow, and any new grant.
Each accepted proposal concerns a joint allocation. The parties keep their
domestic powers. Rejection authorizes no new transfer.
-/
namespace Charter.Continuity

def jointIssue (m base p : Pair) : Issue :=
  ⟨false, false, true, ⟨m,base,p⟩⟩

def outcome (base p : Pair) (r : Rule) (h a : Bool) : Pair :=
  if r h a then p else base

/-- Article III fixes what happens to a fresh bid if either party withholds
consent. Returning 'base' is a physical assumption, not a grant of rights. -/
theorem no_deal {m base p : Pair} {r : Rule} (law : Lawful (jointIssue m base p) r)
    {h a : Bool} (veto : h = false ∨ a = false) :
    outcome base p r h a = base := by
  have no : r h a ≠ true := by
    intro yes
    have both := law.2.2 rfl h a yes
    rcases veto with x|x
    · exact Bool.noConfusion (x.symm.trans both.1)
    · exact Bool.noConfusion (x.symm.trans both.2)
  simp [outcome, no]

/-- Universal guarantee, including all dissenting ballots, for an arbitrary
lawful rule on a fixed fresh proposal. -/
theorem guaranteed_iff {m base p : Pair} {r : Rule}
    (law : Lawful (jointIssue m base p) r) :
    (∀ h a, Meets m (outcome base p r h a)) ↔ Meets m base := by
  constructor
  · intro all
    have onVeto := all true false
    rw [no_deal law (Or.inr rfl)] at onVeto
    exact onVeto
  · intro enough h a
    unfold outcome
    split
    · next yes => exact floors_preserved (e := ⟨m,base,p⟩) enough (law.1 h a yes)
    · exact enough

/-- There always is a lawful rule for this joint question. Hence the
previous equivalence is not vacuous. -/
theorem joint_witness (m base p : Pair) :
    Lawful (jointIssue m base p) (witness (jointIssue m base p)) :=
  sufficient (by simp [Compatible,jointIssue])

/-- Not even the choice of a different proposal or rule ensures both
floors against a veto when the default fails. Limit the proposal to supply. -/
theorem feasible_design_iff (m base : Pair) (supply : Nat)
    (physical : base.total ≤ supply) :
    (∃ p r, p.total ≤ supply ∧ Lawful (jointIssue m base p) r ∧
      ∀ h a, Meets m (outcome base p r h a)) ↔ Meets m base := by
  constructor
  · rintro ⟨p,r,_,law,all⟩
    exact (guaranteed_iff law).mp all
  · intro enough
    exact ⟨base, _, physical, joint_witness m base base,
      (guaranteed_iff (joint_witness m base base)).mpr enough⟩

/-- Alternative legal attribution: if a scheduled drop is itself a
controlled act, Article I applies at the boundary, even with consent. -/
theorem expiry_as_act_iff {m old : Pair} (safe : Meets m old) (base : Pair) :
    Protected ⟨m,old,base⟩ ↔ Meets m base := by
  constructor
  · exact floors_preserved (e := ⟨m,old,base⟩) safe
  · intro live _
    exact ⟨fun _ => live.1, fun _ => live.2⟩

theorem no_authorized_cut {m old base : Pair} (was : Meets m old)
    (loss : ¬ Meets m base) {r : Rule} (law : Lawful (jointIssue m old base) r) :
    ∀ h a, r h a ≠ true := by
  intro h a yes
  exact loss ((expiry_as_act_iff was base).mp (law.1 h a yes))

def add (b k : Pair) : Pair := ⟨b.h+k.h,b.a+k.a⟩
def gap (m b : Pair) : Pair := ⟨m.h-b.h,m.a-b.a⟩

/-- Natural-number subtraction saturates at zero. No taking from one party's
own supply is allowed in this supplement model. -/
theorem minimum_iff (m b k : Pair) :
    Meets m (add b k) ↔ Meets (gap m b) k := by
  simp only [Meets, add, gap, Nat.sub_le_iff_le_add']

theorem least_supplement (m b : Pair) :
    Meets m (add b (gap m b)) ∧ ∀ k, Meets m (add b k) → (gap m b).total ≤ k.total := by
  constructor
  · exact (minimum_iff _ _ _).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩
  · intro k hk
    have order := (minimum_iff _ _ _).mp hk
    exact Nat.add_le_add order.1 order.2

/-- A standing, pre-authorized common flow of at most 'pool' units can
guarantee both floors iff it covers the two deficits. A fresh vote on a
different arrangement may still be held. Stock or physical capacity on its
own does not establish that such prior authorization exists. -/
theorem standing_pool_iff (m b : Pair) (pool : Nat) :
    (∃ k : Pair, k.total ≤ pool ∧
       ∀ p r, Lawful (jointIssue m (add b k) p) r →
       ∀ h a, Meets m (outcome (add b k) p r h a)) ↔ (gap m b).total ≤ pool := by
  constructor
  · rintro ⟨k,budget,h⟩
    have law := joint_witness m (add b k) m
    have safe := (guaranteed_iff law).mp (h m _ law)
    exact Nat.le_trans ((least_supplement m b).2 k safe) budget
  · intro enough
    exact ⟨gap m b, enough, fun _ _ law =>
      (guaranteed_iff law).mpr (least_supplement m b).1⟩

/-- Recurrent flow b and a finite one-time stock. Each supplement is spent,
and no new contribution, replenishment or legal entitlement appears. -/
def Buffered (m b : Pair) (stock : Nat) : List Pair → Prop
  | [] => True
  | k :: ks => k.total ≤ stock ∧ Meets m (add b k) ∧ Buffered m b (stock - k.total) ks

theorem buffer_equiv (m b : Pair) (stock : Nat) (ks : List Pair) :
    Buffered m b stock ks ↔ Time.Viable (gap m b) stock ks := by
  induction ks generalizing stock with
  | nil => simp [Buffered,Time.Viable]
  | cons k ks ih => rw [Buffered, Time.Viable, minimum_iff, ih]

theorem buffer_iff (m b : Pair) (stock n : Nat) :
    (∃ ks, ks.length = n ∧ Buffered m b stock ks) ↔ n * (gap m b).total ≤ stock := by
  simp only [buffer_equiv]
  exact Time.horizon_iff _ _ _

theorem indefinite_iff (m b : Pair) (stock : Nat) :
    (∀ n : Nat, ∃ ks, ks.length = n ∧ Buffered m b stock ks) ↔ Meets m b := by
  constructor
  · intro all
    have bound := (buffer_iff m b stock (stock+1)).mp (all (stock+1))
    have zero : (gap m b).total = 0 := by
      apply Decidable.byContradiction
      intro nz
      have big := Nat.mul_le_mul_left (stock+1) (show 1 ≤ (gap m b).total by omega)
      rw [Nat.mul_one] at big
      omega
    simpa only [gap, Pair.total, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, Meets] using zero
  · intro live n
    apply (buffer_iff _ _ _ _).mpr
    have zero : (gap m b).total = 0 := by
      simpa only [gap, Pair.total, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, Meets] using live
    simp [zero]

/-! Concrete boundary case. Of 100 available units, 30 are unassigned.
The two flows below depend on *which* rights survive expiry. -/
def lastFlow : Pair := ⟨50,50⟩
def noDealFlow : Pair := ⟨50,20⟩
def topUp : Pair := ⟨0,15⟩

theorem consent_gap :
    let m := Time.needs
    let p := add noDealFlow topUp
    let r := witness (jointIssue m noDealFlow p)
    Lawful (jointIssue m noDealFlow p) r ∧
    p.total ≤ 100 ∧ Meets m (outcome noDealFlow p r true true) ∧
    ¬ Meets m (outcome noDealFlow p r true false) ∧
    ¬ Protected ⟨m,lastFlow,noDealFlow⟩ := by
  exact ⟨joint_witness _ _ _, by decide, by decide, by decide, by decide⟩

theorem reserve_limit (n : Nat) :
    (∃ ks, ks.length = n ∧ Buffered Time.needs noDealFlow 150 ks) ↔ n ≤ 10 := by
  rw [buffer_iff, show (gap Time.needs noDealFlow).total = 15 by rfl]
  change n * 15 ≤ 10 * 15 ↔ n ≤ 10
  exact ⟨fun le => Nat.le_of_mul_le_mul_right le (by decide), Nat.mul_le_mul_right 15⟩

example : gap Time.needs noDealFlow = topUp := rfl
example : Meets Time.needs (add noDealFlow topUp) := by decide
example : 100 - (add noDealFlow topUp).total = 15 := by decide

end Charter.Continuity
