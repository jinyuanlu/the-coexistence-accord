import CharterTime

/-!
A scheduled constitutional review and a finite reserve for talks.
Quantities are consumable, thresholds are fixed and there is no replenishment.
A reserve keeps an option open. It does not force a treaty or its renewal.
-/
namespace Charter.Review
open Charter.Time

def spend : List Pair → Nat
  | [] => 0
  | x :: xs => x.total + spend xs

/-- A particular plan can be followed by b additional viable periods. -/
def CanContinue (m : Pair) (stock : Nat) (plan : List Pair) (b : Nat) :=
  ∃ tail, tail.length = b ∧ Viable m stock (plan ++ tail)

theorem runway_iff (m : Pair) (stock : Nat) (plan : List Pair) (b : Nat) :
    CanContinue m stock plan b ↔
    Viable m stock plan ∧ spend plan + b * m.total ≤ stock := by
  induction plan generalizing stock with
  | nil =>
    simp only [CanContinue, List.nil_append, Viable, spend, Nat.zero_add,
      true_and, horizon_iff]
  | cons p ps ih =>
    constructor
    · rintro ⟨tail,len,ok⟩
      have hd : p.total ≤ stock ∧ Meets m p ∧
          Viable m (stock - p.total) (ps ++ tail) := ok
      obtain ⟨rest, cost⟩ := (ih (stock - p.total)).mp ⟨tail,len,hd.2.2⟩
      exact ⟨⟨hd.1,hd.2.1,rest⟩, by rw [spend]; omega⟩
    · rintro ⟨⟨budget,both,rest⟩,cost⟩
      rw [spend] at cost
      obtain ⟨tail,len,ok⟩ := (ih (stock - p.total)).mpr ⟨rest,by omega⟩
      exact ⟨tail,len,by rw [List.cons_append,Viable]; exact ⟨budget,both,ok⟩⟩

/-- A reserve must be feasible when the commitment is made. -/
theorem review_feasible_iff (m : Pair) (stock n b : Nat) :
    (∃ plan, plan.length = n ∧ CanContinue m stock plan b) ↔
    (n + b) * m.total ≤ stock := by
  constructor
  · rintro ⟨plan, rfl, tail, len, live⟩
    have h := stock_necessary live
    rwa [List.length_append, len] at h
  · intro h
    refine ⟨List.replicate n m, List.length_replicate,
      List.replicate b m, List.length_replicate, ?_⟩
    have concat : List.replicate n m ++ List.replicate b m =
        List.replicate (n+b) m := by
      clear h
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]
    rw [concat]
    exact stock_sufficient m stock (n+b) h

/-- Even one extra unit committed now can remove the first period after
review. k+1 is the current term. Initial stock covers k+2 minimal periods. -/
def extra (m : Pair) : Pair := ⟨m.h+1,m.a⟩

theorem any_term_cliff (m : Pair) (positive : 0 < m.total) (k : Nat) :
    let s := (k+2) * m.total
    let plan := extra m :: List.replicate k m
    plan.length = k+1 ∧ Viable m s plan ∧ Forward m s plan ∧
    (∃ other, other.length = k+1 ∧ CanContinue m s other 1) ∧
    ¬ ∃ tail, tail.length = k+1 ∧ Viable m s (extra m :: tail) := by
  dsimp only
  have draw : (extra m).total = m.total + 1 := by simp only [extra, Pair.total]; omega
  have cost : (k+2) * m.total = k * m.total + m.total + m.total := by
    rw [Nat.succ_mul, Nat.succ_mul]
  have ok : Viable m ((k+2) * m.total) (extra m :: List.replicate k m) := by
    rw [Viable]
    exact ⟨by omega, by simp [Meets,extra], stock_sufficient _ _ _ (by omega)⟩
  refine ⟨by simp, ok, forward_complete ok,
    (review_feasible_iff m _ (k+1) 1).mpr (Nat.le_refl _), ?_⟩
  rw [extension_iff]
  rintro ⟨_,h⟩
  rw [Nat.succ_mul] at h
  omega

/-- A scheduled review with the final b periods kept available for talks. -/
theorem early_review {m : Pair} {s b : Nat} {plan talks : List Pair}
    (len : talks.length = b) (safe : Viable m s (plan ++ talks)) :
    spend plan + b * m.total ≤ s :=
  ((runway_iff m s plan b).mp ⟨talks,len,safe⟩).2

/-- One example default for constitutional text. It does not create a
resource grant. Inputs refer to the exact same proposed revision. -/
def revise {Text : Type} (old draft : Text) (h a : Bool) : Text :=
  if h && a then draft else old

theorem no_unilateral_change {Text : Type} (old draft : Text) (h a : Bool)
    (no : h = false ∨ a = false) : revise old draft h a = old := by
  rcases no with x|x <;> simp [revise,x]

theorem unanimous_change {Text : Type} (old draft : Text) :
    revise old draft true true = draft := rfl

example : (100 + 1) * needs.total = 7070 := by decide
example : 7070 - ((extra needs).total + 99 * needs.total) = 69 := by decide
example : (90 + 10) * needs.total = 7000 := by decide

end Charter.Review
