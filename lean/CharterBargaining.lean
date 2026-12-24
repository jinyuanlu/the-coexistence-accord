import CharterContinuity

/-!
A single negotiation over a fresh joint operating agreement. Either party
may decline. We take the no-deal outcome as given, without classifying a
separate act that destroys access or breaches an existing commitment.
All quantities use a common unit of net output. More is preferred.
-/
namespace Charter.Bargaining
open Continuity

/-- A lost skill or a restart too late to help is an unavailable option.
The other alternative may be shutdown, imports or some other arrangement. -/
def fallback (other : Nat) : Option Nat → Nat
  | none => other
  | some restart => max other restart

theorem value_of_restart (other restart : Nat) :
    fallback other (some restart) - fallback other none = restart - other := by
  simp only [fallback]
  omega

structure Party where
  floor : Nat
  outside : Nat

def limit (p : Party) := max p.floor p.outside

/-- Only deals that meet both floors enter this game. That restriction is
stronger than the negative reading of Article I alone. -/
def Acceptable (h a : Party) (S : Nat) (p : Pair) : Prop :=
  p.total = S ∧ Meets ⟨h.floor, a.floor⟩ p ∧ Meets ⟨h.outside, a.outside⟩ p

theorem split_iff (h a : Party) (S x : Nat) :
    Acceptable h a S ⟨S-x, x⟩ ↔ limit a ≤ x ∧ x + limit h ≤ S := by
  simp only [Acceptable, Meets, Pair.total, limit]
  constructor
  · rintro ⟨eq, ⟨hf, af⟩, ho, ao⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨lo, hi⟩
    exact ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem deal_iff (h a : Party) (S : Nat) :
    (∃ p, Acceptable h a S p) ↔ limit h + limit a ≤ S := by
  constructor
  · rintro ⟨p, hp⟩
    simp only [Acceptable, Meets, Pair.total, limit] at *
    omega
  · intro ok
    exact ⟨_, (split_iff h a S (limit a)).mpr ⟨Nat.le_refl _, by omega⟩⟩

/-- The earlier constitutional model permits a joint rule with both vetoes
for each such proposal. It does not select a price or a proposer. -/
theorem vetoes {h a : Party} {S : Nat} {p : Pair} (ok : Acceptable h a S p) :
    let i := jointIssue ⟨h.floor, a.floor⟩ ⟨h.outside, a.outside⟩ p
    Lawful i (witness i) ∧ ∀ u v, witness i u v = (u && v) := by
  intro i
  have safe : Protected i.effect :=
    fun _ => ⟨fun _ => ok.2.1.1, fun _ => ok.2.1.2⟩
  refine ⟨joint_witness _ _ _, ?_⟩
  intro u v
  simp [witness, safe, show i.ownH = false from rfl, show i.ownA = false from rfl]

/-! Complete information. P may walk away or name a final offer of x to R.
Only valid splits reach R. A reply is optimal if it never chooses a strictly
worse payoff. We exhibit one equilibrium in which R accepts ties. -/
abbrev Reply := Nat → Bool

def Rational (R : Party) (reply : Reply) : Prop :=
  ∀ x, R.floor ≤ x → (reply x = true → R.outside ≤ x) ∧
    (reply x = false → x ≤ R.outside)

def willing (R : Party) : Reply := fun x => decide (R.outside ≤ x)

theorem willing_rational (R : Party) : Rational R (willing R) := by
  intro x _
  simp [willing]
  omega

/-- Offering x commits P to the deal if R agrees. Invalid proposals fail
and give the same payoff as walking away. -/
def payoff (P R : Party) (S : Nat) (reply : Reply) : Option Nat → Nat
  | none => P.outside
  | some x =>
    if x + P.floor ≤ S ∧ R.floor ≤ x ∧ reply x = true then S - x else P.outside

def Optimal (P R : Party) (S : Nat) (reply : Reply) (offer : Option Nat) : Prop :=
  ∀ alt, payoff P R S reply alt ≤ payoff P R S reply offer

theorem payoff_bound (P R : Party) (S : Nat) {reply : Reply}
    (rational : Rational R reply) (alt : Option Nat) :
    payoff P R S reply alt ≤ max P.outside (S - limit R) := by
  cases alt with
  | none => exact Nat.le_max_left _ _
  | some x =>
    rw [payoff]
    split
    · next yes =>
      have := (rational x yes.2.1).1 yes.2.2
      unfold limit
      omega
    · exact Nat.le_max_left _ _

theorem final_offer {P R : Party} {S : Nat} (room : limit P + limit R ≤ S) :
    Rational R (willing R) ∧ Optimal P R S (willing R) (some (limit R)) ∧
    payoff P R S (willing R) (some (limit R)) = S - limit R := by
  have valid : limit R + P.floor ≤ S := by unfold limit at *; omega
  have paid : payoff P R S (willing R) (some (limit R)) = S - limit R := by
    rw [payoff, if_pos ⟨valid, Nat.le_max_left _ _, decide_eq_true (Nat.le_max_right _ _)⟩]
  refine ⟨willing_rational R, ?_, paid⟩
  intro alt
  rw [paid]
  have bound := payoff_bound P R S (willing_rational R) alt
  unfold limit at *
  omega

/-- This bound does not rely on accepting ties. With one spare unit, P
can always offer R one more than its limit to ensure strict acceptance. -/
theorem tie_bound {P R : Party} {S : Nat} {reply : Reply} {offer : Option Nat}
    (room : limit P + limit R < S) (rational : Rational R reply)
    (optimal : Optimal P R S reply offer) :
    S - (limit R + 1) ≤ payoff P R S reply offer ∧
      payoff P R S reply offer ≤ S - limit R := by
  have eligible : R.floor ≤ limit R + 1 := by unfold limit; omega
  have yes : reply (limit R + 1) = true := by
    cases h : reply (limit R + 1) with
    | true => rfl
    | false =>
      have := (rational _ eligible).2 h
      unfold limit at *
      omega
  have fits : limit R + 1 + P.floor ≤ S := by unfold limit at *; omega
  have lower := optimal (some (limit R + 1))
  rw [payoff, if_pos ⟨fits, eligible, yes⟩] at lower
  refine ⟨lower, ?_⟩
  have upper := payoff_bound P R S rational offer
  unfold limit at *
  omega

theorem walk_away {P R : Party} {S : Nat} (tight : S < limit P + limit R)
    {reply : Reply} (rational : Rational R reply) :
    Optimal P R S reply none := by
  intro alt
  cases alt with
  | none => exact Nat.le_refl _
  | some x =>
    rw [payoff, payoff]
    split
    · next yes =>
      have := (rational x yes.2.1).1 yes.2.2
      unfold limit at tight
      omega
    · exact Nat.le_refl _

/-! Stage zero. H can retain the restart option for a fixed cost paid
before bargaining, sunk on either outcome. It is accounted for separately
from the operating budget and does not change physical floors. -/
def human (floor other : Nat) (restart : Option Nat) : Party :=
  ⟨floor, fallback other restart⟩

/-- When A makes the final offer, H receives its limit in the exhibited
equilibrium. Only the part of restart value above BOTH bounds matters. -/
theorem skill_premium (floor other restart : Nat) :
    limit (human floor other (some restart)) - limit (human floor other none) =
    restart - max floor other := by
  simp only [limit, human, fallback]
  omega

/-- Compare gross payoffs by adding the training cost to the alternative.
This avoids saturating subtraction when the cost exceeds gross output. -/
theorem retain_iff (floor other restart cost : Nat) :
    limit (human floor other none) + cost < limit (human floor other (some restart)) ↔
    cost < restart - max floor other := by
  rw [← skill_premium]
  constructor <;> intro h <;> omega

/-- With the same output and A's same alternatives, if H makes the final
offer and both deals remain feasible, the two gross payoffs coincide. -/
theorem proposer_invariant {kept lost a : Party} {S : Nat}
    (hk : limit kept + limit a ≤ S) (hl : limit lost + limit a ≤ S) :
    payoff kept a S (willing a) (some (limit a)) =
      payoff lost a S (willing a) (some (limit a)) :=
  (final_offer hk).2.2.trans (final_offer hl).2.2.symm

def trained := human 35 40 (some 60)
def untrained := human 35 40 none
def operatorA : Party := ⟨35,20⟩

/-- At a fixed 50/50 offer, every rational reply changes. The right to
refuse has stayed the same. Neither comparison is a tie. -/
theorem swing_vote {before after : Reply}
    (kept : Rational trained before) (lost : Rational untrained after) :
    before 50 = false ∧ after 50 = true := by
  constructor
  · cases h : before 50 with
    | false => rfl
    | true => exact ((by decide : ¬ trained.outside ≤ 50) ((kept 50 (by decide)).1 h)).elim
  · cases h : after 50 with
    | true => rfl
    | false => exact ((by decide : ¬ 50 ≤ untrained.outside) ((lost 50 (by decide)).2 h)).elim

/-- In (H,A) order, the accepted ranges and the four equilibrium splits
can be reproduced without assigning a monetary value to a civilization. -/
theorem bargaining_ranges (x : Nat) :
    (Acceptable trained operatorA 100 ⟨100-x,x⟩ ↔ 35 ≤ x ∧ x ≤ 40) ∧
    (Acceptable untrained operatorA 100 ⟨100-x,x⟩ ↔ 35 ≤ x ∧ x ≤ 60) := by
  rw [split_iff, split_iff]
  change (35 ≤ x ∧ x + 60 ≤ 100 ↔ _) ∧ (35 ≤ x ∧ x + 40 ≤ 100 ↔ _)
  constructor <;> constructor <;> rintro ⟨lo, hi⟩ <;> exact ⟨lo, by omega⟩

theorem skill_and_proposer :
    Optimal operatorA trained 100 (willing trained) (some 60) ∧
    Optimal operatorA untrained 100 (willing untrained) (some 40) ∧
    Optimal trained operatorA 100 (willing operatorA) (some 35) ∧
    Optimal untrained operatorA 100 (willing operatorA) (some 35) :=
  ⟨(final_offer (P := operatorA) (R := trained) (S := 100) (by decide)).2.1,
   (final_offer (P := operatorA) (R := untrained) (S := 100) (by decide)).2.1,
   (final_offer (P := trained) (R := operatorA) (S := 100) (by decide)).2.1,
   (final_offer (P := untrained) (R := operatorA) (S := 100) (by decide)).2.1⟩

example : limit untrained + 6 < limit trained := by decide
example : limit (human 35 65 (some 60)) = limit (human 35 65 none) := rfl
example : limit (human 35 20 (some 30)) = limit (human 35 20 none) := rfl

end Charter.Bargaining
