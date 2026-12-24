import CharterBargaining

/-!
A domestic decision about preserving an outside option. Two beneficiaries
share the bargaining gain within one civilization. This is not a vote
between civilizations. No article mandates training or cost sharing.

Time is finite and common knowledge. A funded period yields each beneficiary
the same net gain, including all costs, and leaves the skill available.
A lapse ends the opportunity for the rest of this horizon. Payoffs are
additive, undiscounted, relative to a lapse, with no terminal bonus.
-/
namespace Charter.Maintenance
open Bargaining

/-- Each party may sign or decline. Both shares settle together. A lone
signer may still incur an unrecoverable preparation cost. -/
def payoff (joint : Int) (friction : Nat) (own other : Bool) : Int :=
  if own then (if other then joint else -(friction : Int)) else 0

def Best (joint : Int) (friction : Nat) (own other : Bool) : Prop :=
  ∀ alt, payoff joint friction alt other ≤ payoff joint friction own other

inductive Timing where
  | simultaneous
  | sequential

/-- Simultaneous pure Nash versus sequential optimality at every decision.
The first signature cannot be withdrawn during the response window. In
the sequential game, y specifies the reply even to an off-path offer. -/
def Stable (mode : Timing) (joint : Int) (friction : Nat) (x y : Bool) : Prop :=
  Best joint friction x y ∧
  match mode with
  | .simultaneous => Best joint friction y x
  | .sequential => Best joint friction y true

theorem best_after_signature {v : Int} (positive : 0 < v) (f : Nat) (x : Bool) :
    Best v f x true ↔ x = true := by
  constructor
  · intro h
    cases x with
    | false => exact (Int.not_le.mpr positive (h true)).elim
    | true => rfl
  · rintro rfl alt
    cases alt
    · exact Int.le_of_lt positive
    · exact Int.le_refl _

theorem decline_without_partner (v : Int) (f : Nat) : Best v f false false := by
  intro alt
  cases alt <;> simp [payoff]

theorem simultaneous_iff {v : Int} (positive : 0 < v) (f : Nat) (x y : Bool) :
    Stable .simultaneous v f x y ↔ x = y := by
  cases x <;> cases y <;>
    simp [Stable, best_after_signature positive, decline_without_partner]

theorem sequential_iff {v : Int} (positive : 0 < v) (f : Nat) (x y : Bool) :
    Stable .sequential v f x y ↔ x = true ∧ y = true := by
  cases y <;> simp [Stable, best_after_signature positive]

/-- A zero-friction coordination failure is weak. Even a small cost of
preparing a failed bid makes declining against a decline strictly better. -/
theorem strict_failure_iff (v : Int) (f : Nat) :
    payoff v f true false < payoff v f false false ↔ 0 < f := by
  simp [payoff]

/-- If a deal is itself a loss, observation alone cannot rescue it. -/
theorem unprofitable {v : Int} (loss : v < 0) (f : Nat) (x y : Bool)
    (ok : Stable .sequential v f x y) : y = false := by
  have response : Best v f y true := ok.2
  cases y with
  | false => rfl
  | true => exact (Int.not_le.mpr loss (response false)).elim

/-! A public announcement before simultaneous signatures. Messages
themselves do not affect payoffs or bind actions. Both parties may
condition their signatures on the announced message. -/
def AnnouncementEq {M : Type} (v : Int) (f : Nat) (sent : M) (x y : M → Bool) : Prop :=
  (∀ m, Stable .simultaneous v f (x m) (y m)) ∧
  ∀ m alt, payoff v f alt (y m) ≤ payoff v f (x sent) (y sent)

/-- A costless message may help coordination, but no message space alone
eliminates the equilibrium where every message is ignored. -/
theorem talk_can_fail {M : Type} (sent : M) (v : Int) (f : Nat) :
    AnnouncementEq v f sent (fun _ => false) (fun _ => false) :=
  ⟨fun _ => ⟨decline_without_partner v f, decline_without_partner v f⟩,
   fun _ => decline_without_partner v f⟩

/-- With a binding signature, the first signer can do strictly better than
declining, given any optimal response to an actual offer. -/
theorem credible_offer {v : Int} {f : Nat} {y : Bool} (positive : 0 < v)
    (reply : Best v f y true) : payoff v f false y < payoff v f true y := by
  rw [(best_after_signature positive f y).mp reply]
  exact positive

/-- Equilibrium lengths of uninterrupted funding. At an active node the
successful branch has k future funded periods in a continuation equilibrium,
even when this branch is off path. Failure has no further decisions. -/
def Run (mode : Timing) (gain : Int) (f : Nat) : Nat → Nat → Prop
  | 0, t => t = 0
  | n+1, t => ∃ k x y, Run mode gain f n k ∧
      Stable mode (((k : Int) + 1) * gain) f x y ∧
      t = (if x && y then k+1 else 0)

theorem run_bound {mode : Timing} {gain : Int} {f n t : Nat}
    (h : Run mode gain f n t) : t ≤ n := by
  induction n generalizing t with
  | zero => exact Nat.le_of_eq h
  | succ n ih =>
    obtain ⟨k,x,y,tail,_,rfl⟩ := h
    split
    · exact Nat.succ_le_succ (ih tail)
    · exact Nat.zero_le _

theorem continue_value {gain : Int} (pos : 0 < gain) (k : Nat) :
    0 < ((k : Int) + 1) * gain :=
  Int.mul_pos (by omega) pos

/-- Simultaneous decisions can sustain every possible lapse date, including
immediate loss and full maintenance, even with forward-looking parties. -/
theorem simultaneous_runs {gain : Int} (pos : 0 < gain) (f n t : Nat) :
    Run .simultaneous gain f n t ↔ t ≤ n := by
  refine ⟨run_bound, ?_⟩
  induction n generalizing t with
  | zero => exact fun ht => Nat.eq_zero_of_le_zero ht
  | succ n ih =>
    intro ht
    cases t with
    | zero =>
      exact ⟨0, false, false, ih _ (Nat.zero_le _),
        (simultaneous_iff (continue_value pos 0) f _ _).mpr rfl, rfl⟩
    | succ t =>
      exact ⟨t, true, true, ih _ (Nat.le_of_succ_le_succ ht),
        (simultaneous_iff (continue_value pos t) f _ _).mpr rfl, rfl⟩

/-- The public, binding conditional offer removes early lapse as a pure
subgame-perfect outcome for any finite horizon with positive net gains. -/
theorem sequential_runs {gain : Int} (pos : 0 < gain) (f n t : Nat) :
    Run .sequential gain f n t ↔ t = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨k,x,y,tail,ok,eq⟩
      obtain ⟨rfl,rfl⟩ := (sequential_iff (continue_value pos k) f x y).mp ok
      rw [eq, (ih k).mp tail]
      rfl
    · rintro rfl
      exact ⟨n,true,true,(ih n).mpr rfl,
        (sequential_iff (continue_value pos n) f _ _).mpr ⟨rfl,rfl⟩,rfl⟩

/-- A concrete bridge to the previous game, in the equilibrium where A
makes the final offer and H accepts ties. Each domestic beneficiary gets
half the 20-unit gross improvement and spends 6 of it to retain the crew. -/
def premium : Nat := limit trained - limit untrained
def net : Int := ((premium / 2 : Nat) : Int) - 6

theorem maintenance_case (f n t : Nat) :
    (Run .simultaneous net f n t ↔ t ≤ n) ∧
    (Run .sequential net f n t ↔ t = n) :=
  ⟨simultaneous_runs (by decide : 0 < net) f n t,
   sequential_runs (by decide : 0 < net) f n t⟩

example : premium = 20 ∧ net = 4 := by decide
example : Run .simultaneous net 0 100 0 := (maintenance_case 0 100 0).1.mpr (by decide)
example : ¬ Run .sequential net 0 100 99 :=
  fun h => (by decide : 99 ≠ 100) ((maintenance_case 0 100 99).2.mp h)

end Charter.Maintenance
