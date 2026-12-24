import CharterContinuity

/-!
Exit from a maintenance agreement. Time starts at 0. A term of length D
covers exactly 0,...,D-1. The fallback is what both parties can actually
obtain without the service or a fresh agreement. It may include other
sources. It is exogenous here: varying service does not change that path.
The service adds nonnegative flows. There is no hidden stock or rescue.
-/
namespace Charter.Exit
open Continuity

abbrev Path := Nat → Pair
abbrev Service := Nat → Bool

def flow (base extra : Path) (run : Service) (t : Nat) : Pair :=
  if run t then add (base t) (extra t) else base t

def Through (D : Nat) (run : Service) : Prop := ∀ t, t < D → run t = true

def Safe (m : Pair) (base extra : Path) (run : Service) : Prop :=
  ∀ t, Meets m (flow base extra run t)

def Robust (m : Pair) (base extra : Path) (D : Nat) : Prop :=
  ∀ run, Through D run → Safe m base extra run

def Ready (m : Pair) (base : Path) (D : Nat) : Prop :=
  ∀ t, D ≤ t → Meets m (base t)

def stop (D : Nat) : Service := fun t => decide (t < D)

/-- Voluntary extensions are allowed. The guarantee must include a provider
who stops at the first permitted period. -/
theorem robust_iff (m : Pair) (base extra : Path) (D : Nat) :
    Robust m base extra D ↔
    (∀ t, t < D → Meets m (add (base t) (extra t))) ∧ Ready m base D := by
  constructor
  · intro all
    have h := all (stop D) (fun t ht => decide_eq_true ht)
    constructor
    · intro t ht
      simpa [flow, stop, ht] using h t
    · intro t ht
      simpa [flow, stop, Nat.not_lt.mpr ht] using h t
  · rintro ⟨early, late⟩ run term t
    by_cases ht : t < D
    · simpa [flow, term t ht] using early t ht
    · have ok := late t (Nat.le_of_not_lt ht)
      unfold flow
      split
      · exact ⟨Nat.le_add_right_of_le ok.1, Nat.le_add_right_of_le ok.2⟩
      · exact ok

/-- Whenever continued service is feasible and sufficient, exactly the
independent tail matters. -/
theorem covered_iff {m : Pair} {base extra : Path}
    (covered : ∀ t, Meets m (add (base t) (extra t))) (D : Nat) :
    Robust m base extra D ↔ Ready m base D :=
  (robust_iff ..).trans ⟨And.right, fun h => ⟨fun t _ => covered t, h⟩⟩

/-- Even infinitely many isolated shortfalls suffice to defeat every term. -/
theorem no_finite_term {m : Pair} {base : Path}
    (recurs : ∀ D, ∃ t, D ≤ t ∧ ¬ Meets m (base t)) (extra : Path) :
    ¬ ∃ D, Robust m base extra D := by
  rintro ⟨D, ok⟩
  obtain ⟨t, ht, loss⟩ := recurs D
  exact loss (((robust_iff ..).mp ok).2 t ht)

/-- Necessity of actual service at a shortfall says nothing about consent. -/
theorem service_required {m : Pair} {base extra : Path} {run : Service}
    (ok : Safe m base extra run) (t : Nat) (loss : ¬ Meets m (base t)) :
    run t = true := by
  cases h : run t with
  | true => rfl
  | false => exact (loss (by simpa [flow, h] using ok t)).elim

/-- Interpret stopping as BOTH a private H decision and an attributable
change, comparing the two options in the same period. These classifications
are assumptions. The articles alone do not classify nonrenewal. -/
def privateExit (m on off : Pair) : Issue :=
  ⟨true, false, false, ⟨m, on, off⟩⟩

theorem private_exit_iff {m on : Pair} (enough : Meets m on) (off : Pair) :
    (∃ r, Lawful (privateExit m on off) r) ↔ Meets m off := by
  rw [realizable_iff]
  simpa [Compatible, privateExit] using expiry_as_act_iff enough off

/-! Concrete paths. The maintenance service can cover the entire shortfall
in every period. Even with both sources on, the total never exceeds 100. -/
def backup : Path := fun _ => topUp
def supplied : Pair := add noDealFlow topUp
def stranded : Path := fun _ => noDealFlow

theorem permanent_dependency :
    Safe Time.needs stranded backup (fun _ => true) ∧
    (∀ run, Safe Time.needs stranded backup run → ∀ t, run t = true) ∧
    ¬ ∃ D, Robust Time.needs stranded backup D := by
  refine ⟨fun _ => ?_, fun _ ok t => service_required ok t ?_, ?_⟩
  · exact (by decide : Meets Time.needs supplied)
  · exact (by decide : ¬ Meets Time.needs noDealFlow)
  · apply no_finite_term
    exact fun D => ⟨D, Nat.le_refl _, (by decide : ¬ Meets Time.needs noDealFlow)⟩

def delayed (k : Nat) : Path := fun t => if t < k then noDealFlow else supplied

theorem delayed_covered (k t : Nat) :
    Meets Time.needs (add (delayed k t) (backup t)) := by
  unfold delayed backup
  split <;> decide

theorem delayed_iff (k D : Nat) :
    Robust Time.needs (delayed k) backup D ↔ k ≤ D := by
  rw [covered_iff (delayed_covered k)]
  constructor
  · intro ok
    apply Nat.le_of_not_lt
    intro lt
    have h := ok D (Nat.le_refl _)
    rw [delayed, if_pos lt] at h
    exact (by decide : ¬ Meets Time.needs noDealFlow) h
  · intro le t ht
    rw [delayed, if_neg (Nat.not_lt.mpr (Nat.le_trans le ht))]
    decide

/-- No permanent dependence in this family. Recovery can still come one
period later than any proposed uniform deadline. -/
theorem no_uniform_deadline :
    (∀ k, ∃ D, Robust Time.needs (delayed k) backup D) ∧
    ¬ ∃ D, ∀ k, Robust Time.needs (delayed k) backup D := by
  refine ⟨fun k => ⟨k, (delayed_iff k k).mpr (Nat.le_refl _)⟩, ?_⟩
  rintro ⟨D, all⟩
  exact Nat.not_succ_le_self D ((delayed_iff _ _).mp (all (D+1)))

/-! Can the parties wait for evidence instead of picking a deadline?
An exit permission may use the fallback history through the current period.
An allowed exit is definitive: no future recall of the provider is assumed.
We study logical rules, without assuming the test is computable. -/
abbrev Worlds := Path → Prop
abbrev Permit := Path → Nat → Prop

def SameThrough (x y : Path) (D : Nat) : Prop := ∀ t, t ≤ D → x t = y t

def Causal (allow : Permit) : Prop :=
  ∀ x y D, SameThrough x y D → allow x D → allow y D

def Sound (W : Worlds) (m : Pair) (extra : Path) (allow : Permit) : Prop :=
  ∀ x, W x → ∀ D, allow x D → Robust m x extra D

def Live (W : Worlds) (allow : Permit) : Prop := ∀ x, W x → ∃ D, allow x D

/-- The observed prefix must exclude every still-possible unsafe continuation. -/
def Certifies (W : Worlds) (m : Pair) (extra : Path) : Permit :=
  fun x D => ∀ y, W y → SameThrough x y D → Robust m y extra D

theorem adaptive_iff (W : Worlds) (m : Pair) (extra : Path) :
    (∃ allow, Causal allow ∧ Sound W m extra allow ∧ Live W allow) ↔
    ∀ x, W x → ∃ D, Certifies W m extra x D := by
  constructor
  · rintro ⟨allow, past, safe, live⟩ x hx
    obtain ⟨D, yes⟩ := live x hx
    exact ⟨D, fun y hy same => safe y hy D (past x y D same yes)⟩
  · intro eventual
    refine ⟨Certifies W m extra, ?_, ?_, eventual⟩
    · intro x y D xy cert z hz yz
      exact cert z hz (fun t ht => (xy t ht).trans (yz t ht))
    · exact fun x hx _ cert => cert x hx (fun _ _ => rfl)

/-- Recovery takes place after finitely many periods in every world.
The old service could support both parties throughout. -/
def Recovers (m : Pair) (extra : Path) : Worlds :=
  fun x => (∀ t, Meets m (add (x t) (extra t))) ∧ ∃ D, Ready m x D

def steady : Path := fun _ => supplied
def dip (s : Nat) : Path := fun t => if t = s then noDealFlow else supplied

theorem dip_recovers (s : Nat) : Recovers Time.needs backup (dip s) := by
  constructor
  · intro t
    unfold dip backup
    split <;> decide
  · refine ⟨s+1, ?_⟩
    intro t ht
    rw [dip, if_neg (Nat.ne_of_gt ht)]
    decide

/-- A single possible one-period relapse beats every history-only rule,
even on an actual path that was sufficient from the very beginning. -/
theorem no_adaptive_exit :
    ¬ ∃ allow, Causal allow ∧ Sound (Recovers Time.needs backup) Time.needs backup allow ∧
      Live (Recovers Time.needs backup) allow := by
  intro existsRule
  have good : Recovers Time.needs backup steady :=
    ⟨fun _ => (by decide : Meets Time.needs (add supplied topUp)),
      0, fun _ _ => (by decide : Meets Time.needs supplied)⟩
  obtain ⟨D, cert⟩ := (adaptive_iff ..).mp existsRule steady good
  have same : SameThrough steady (dip (D+1)) D := by
    intro t ht
    rw [dip, if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le ht))]
    rfl
  have safe := cert _ (dip_recovers (D+1)) same
  have h := ((robust_iff ..).mp safe).2 (D+1) (Nat.le_succ _)
  rw [dip, if_pos rfl] at h
  exact (by decide : ¬ Meets Time.needs noDealFlow) h

/-- One sufficient extra premise: after the first sufficient period the
fallback cannot fall below either floor. Delays need no common bound. -/
def Lasting (m : Pair) (extra : Path) : Worlds :=
  fun x => Recovers m extra x ∧ ∀ t, Meets m (x t) → Ready m x t

def allowNow (m : Pair) : Permit := fun x t => Meets m (x t)

theorem lasting_exit (m : Pair) (extra : Path) :
    Causal (allowNow m) ∧ Sound (Lasting m extra) m extra (allowNow m) ∧
    Live (Lasting m extra) (allowNow m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y D same yes
    unfold allowNow at *
    rw [← same D (Nat.le_refl _)]
    exact yes
  · exact fun _ hx D yes => (covered_iff hx.1.1 D).mpr (hx.2 D yes)
  · intro x hx
    obtain ⟨D, ready⟩ := hx.1.2
    exact ⟨D, ready D (Nat.le_refl _)⟩

/-- The unbounded-delay family above meets the premise of lasting_exit. -/
theorem delayed_lasting (k : Nat) : Lasting Time.needs backup (delayed k) := by
  have tail := (covered_iff (delayed_covered k) k).mp
    ((delayed_iff k k).mpr (Nat.le_refl k))
  refine ⟨⟨delayed_covered k, k, tail⟩, ?_⟩
  intro t enough u htu
  by_cases h : t < k
  · rw [delayed, if_pos h] at enough
    exact ((by decide : ¬ Meets Time.needs noDealFlow) enough).elim
  · exact tail u (Nat.le_trans (Nat.le_of_not_lt h) htu)

example : ¬ ∃ r, Lawful (privateExit Time.needs supplied noDealFlow) r :=
  fun h => (by decide : ¬ Meets Time.needs noDealFlow)
    ((private_exit_iff (by decide : Meets Time.needs supplied) _).mp h)
example : Robust Time.needs (delayed 0) backup 0 := (delayed_iff 0 0).mpr (by decide)
example : (add supplied topUp).total = 100 := rfl

end Charter.Exit
