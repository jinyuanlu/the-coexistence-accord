import CharterCore

/-!
Changing the physical model: a finite stock is consumed over time, with no
replenishment. This is NOT the conserved transfer trace in Core. A row records
the two actual draws. Any remainder stays in storage. Each shared proposal is
approved by both and has no effect on purely internal choices.
-/
namespace Charter.Time

/-- Baseline current entitlements equal the two floors when feasible.
If scarce, no joint floor is assumed. Unallocated stock is kept separate.
The reference pair is not the physical stock, which is accounted for below. -/
def period (m : Pair) (s : Nat) (p : Pair) : Issue :=
  ⟨false, false, true, ⟨m, if m.total ≤ s then m else ⟨0,0⟩, p⟩⟩

def Spot (m : Pair) (s : Nat) (p : Pair) : Prop :=
  p.total ≤ s ∧ (m.total ≤ s → Meets m p)
instance (m : Pair) (s : Nat) (p : Pair) : Decidable (Spot m s p) := by
  unfold Spot; infer_instance

theorem period_protection (m : Pair) (s : Nat) (p : Pair) :
    Protected (period m s p).effect ↔ (m.total ≤ s → Meets m p) := by
  by_cases live : m.total ≤ s
  · simp [period, live, Protected, Meets]
  · have pos : 0 < m.total := by omega
    simp [period, live, Protected, show (⟨0,0⟩ : Pair).total = 0 by rfl, Nat.not_le_of_gt pos]

/-- A spot draw is possible under the joint witness exactly when it is
affordable and meets the current floors whenever physically feasible. -/
theorem spot_semantics (m : Pair) (s : Nat) (p : Pair) :
    Spot m s p ↔ p.total ≤ s ∧ Lawful (period m s p) (witness (period m s p)) ∧
      witness (period m s p) true true = true := by
  constructor
  · rintro ⟨budget, ok⟩
    exact ⟨budget, sufficient (by simp [Compatible, period]),
      witness_accepts ((period_protection m s p).mpr ok)⟩
  · rintro ⟨budget, law, yes⟩
    exact ⟨budget, (period_protection m s p).mp (law.1 true true yes)⟩

def SpotTrace (m : Pair) (s : Nat) : List Pair → Prop
  | [] => True
  | p :: ps => Spot m s p ∧ SpotTrace m (s - p.total) ps

def Viable (m : Pair) (s : Nat) : List Pair → Prop
  | [] => True
  | p :: ps => p.total ≤ s ∧ Meets m p ∧ Viable m (s - p.total) ps

theorem viable_is_spot {m : Pair} {s : Nat} {ps : List Pair} :
    Viable m s ps → SpotTrace m s ps := by
  induction ps generalizing s with
  | nil => simp [SpotTrace]
  | cons p ps ih =>
    rintro ⟨budget, both, tail⟩
    exact ⟨⟨budget, fun _ => both⟩, ih tail⟩

theorem stock_necessary {m : Pair} {s : Nat} {ps : List Pair}
    (ok : Viable m s ps) : ps.length * m.total ≤ s := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨budget,both,tail⟩ := ok
    have stepCost : m.total ≤ p.total := Nat.add_le_add both.1 both.2
    have rest := ih tail
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem stock_sufficient (m : Pair) (s n : Nat) (enough : n * m.total ≤ s) :
    Viable m s (List.replicate n m) := by
  induction n generalizing s with
  | zero => simp [Viable]
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    rw [List.replicate_succ, Viable]
    exact ⟨by omega, ⟨Nat.le_refl _, Nat.le_refl _⟩, ih _ (by omega)⟩

theorem horizon_iff (m : Pair) (s n : Nat) :
    (∃ ps, ps.length = n ∧ Viable m s ps) ↔ n * m.total ≤ s := by
  constructor
  · rintro ⟨ps, rfl, valid⟩
    exact stock_necessary valid
  · intro enough
    exact ⟨List.replicate n m, List.length_replicate, stock_sufficient m s n enough⟩

/-- Exact, least restrictive condition for existence of at least ONE safe
continuation. It says nothing about agreement on such a continuation. -/
def PreservesOption (m : Pair) (s n : Nat) (p : Pair) : Prop :=
  Meets m p ∧ p.total + n * m.total ≤ s

theorem extension_iff (m : Pair) (s n : Nat) (p : Pair) :
    (∃ ps, ps.length = n ∧ Viable m s (p :: ps)) ↔ PreservesOption m s n p := by
  constructor
  · rintro ⟨ps, rfl, budget, both, tail⟩
    have bound := stock_necessary tail
    exact ⟨both, by omega⟩
  · rintro ⟨both, enough⟩
    obtain ⟨ps, len, valid⟩ := (horizon_iff m (s-p.total) n).mpr (by omega)
    exact ⟨ps, len, by rw [Viable]; exact ⟨by omega, both, valid⟩⟩

/-- The stronger, horizon-sensitive reading of I is conditional on actual
physical feasibility. It assigns no priority in a shortage. -/
def Forward (m : Pair) (s : Nat) : List Pair → Prop
  | [] => True
  | p :: ps =>
    Spot m s p ∧ ((ps.length + 1) * m.total ≤ s → PreservesOption m s ps.length p) ∧
    Forward m (s - p.total) ps

theorem forward_safety {m : Pair} {s : Nat} {ps : List Pair}
    (init : ps.length * m.total ≤ s) (ok : Forward m s ps) : Viable m s ps := by
  induction ps generalizing s with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨budget,check,rest⟩ := ok
    obtain ⟨both, room⟩ := check init
    exact ⟨budget.1, both, ih (by omega) rest⟩

theorem forward_complete {m : Pair} {s : Nat} {ps : List Pair}
    (valid : Viable m s ps) : Forward m s ps := by
  induction ps generalizing s with
  | nil => trivial
  | cons p ps ih =>
    have tail : Viable m (s - p.total) ps := valid.2.2
    exact ⟨⟨valid.1, fun _ => valid.2.1⟩, fun _ => (extension_iff m s ps.length p).mp ⟨ps,rfl,valid⟩, ih tail⟩

theorem forward_is_spot {m : Pair} {s : Nat} {ps : List Pair}
    (ok : Forward m s ps) : SpotTrace m s ps := by
  induction ps generalizing s with
  | nil => trivial
  | cons p ps ih => exact ⟨ok.1, ih ok.2.2⟩

theorem forward_iff_viable {m : Pair} {s : Nat} {ps : List Pair}
    (init : ps.length * m.total ≤ s) : Forward m s ps ↔ Viable m s ps :=
  ⟨forward_safety init, forward_complete⟩

def needs : Pair := ⟨35,35⟩
def overdraw : List Pair := [⟨65,35⟩, ⟨20,20⟩]
def prudent : List Pair := [⟨35,35⟩, ⟨35,35⟩]

theorem counterexample :
    SpotTrace needs 140 overdraw ∧ ¬ Viable needs 140 overdraw ∧
    Viable needs 140 prudent ∧ ¬ Forward needs 140 overdraw := by
  simp [overdraw, prudent, SpotTrace, Spot, Viable, Forward, PreservesOption,
    Meets, needs, Pair.total]

theorem no_recovery :
    ¬ ∃ ps, ps.length = 1 ∧ Viable needs 140 (⟨65,35⟩ :: ps) := by
  rw [extension_iff]
  simp [PreservesOption, needs, Pair.total]

end Charter.Time
