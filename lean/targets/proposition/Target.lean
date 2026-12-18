import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-- Index `t` selects at most one source in round `t + 1`. -/
abbrev YuWeightedBurning.Calendar (V : Type*) := ℕ → Option V

/-- Activation through a round, with delay charged at the sending vertex. -/
inductive YuWeightedBurning.ActiveBy {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (S : YuWeightedBurning.Calendar V) : ℕ → V → Prop
  | source {t r : ℕ} {v : V} (h : S t = some v) (ht : t + 1 ≤ r) :
      YuWeightedBurning.ActiveBy G w S r v
  | transmit {t r : ℕ} {u v : V} (h : YuWeightedBurning.ActiveBy G w S t u)
      (e : G.Adj u v) (ht : t + w u ≤ r) : YuWeightedBurning.ActiveBy G w S r v

/-- Source eligibility in round `t + 1` is checked through round `t`. -/
def YuWeightedBurning.Legal {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (S : YuWeightedBurning.Calendar V) : Prop :=
  ∀ t v, S t = some v → ¬ YuWeightedBurning.ActiveBy G w S t v

def YuWeightedBurning.Completes {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (S : YuWeightedBurning.Calendar V) (r : ℕ) : Prop :=
  ∀ v, YuWeightedBurning.ActiveBy G w S r v

def YuWeightedBurning.maximumDelay {V : Type*} [Fintype V] (w : V → ℕ) : ℕ :=
  Finset.univ.sup w

private theorem YuWeightedBurning.activeBy_mono {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {S : YuWeightedBurning.Calendar V} {r d : ℕ} {v : V}
    (h : YuWeightedBurning.ActiveBy G w S r v) (hrd : r ≤ d) :
    YuWeightedBurning.ActiveBy G w S d v := by
  cases h with
  | source hs ht => exact .source hs (ht.trans hrd)
  | transmit hu e ht => exact .transmit hu e (ht.trans hrd)

private theorem YuWeightedBurning.activeBy_round_pos {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {S : YuWeightedBurning.Calendar V} {r : ℕ} {v : V}
    (h : YuWeightedBurning.ActiveBy G w S r v) : 0 < r := by
  induction h with
  | source _ ht => exact (Nat.zero_lt_succ _).trans_le ht
  | transmit _ _ ht ih => exact ih.trans_le ((Nat.le_add_right _ _).trans ht)

private theorem YuWeightedBurning.eventuallyActiveAlongWalk {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {S : YuWeightedBurning.Calendar V} {x y : V} (p : G.Walk x y) :
    (∃ r, YuWeightedBurning.ActiveBy G w S r x) →
      ∃ r, YuWeightedBurning.ActiveBy G w S r y := by
  induction p with
  | nil => exact fun h => h
  | cons e p ih =>
    intro h
    obtain ⟨r, hr⟩ := h
    exact ih ⟨_, YuWeightedBurning.ActiveBy.transmit hr e le_rfl⟩

private theorem YuWeightedBurning.completionExists {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (hG : G.Connected) :
    ∃ r, ∃ S : YuWeightedBurning.Calendar V,
      YuWeightedBurning.Legal G w S ∧ YuWeightedBurning.Completes G w S r := by
  classical
  obtain ⟨x⟩ := hG.nonempty
  let S : YuWeightedBurning.Calendar V := fun t => if t = 0 then some x else none
  have hSource : YuWeightedBurning.ActiveBy G w S 1 x :=
    .source (show S 0 = some x by simp [S]) le_rfl
  have hReach (v : V) : ∃ r, YuWeightedBurning.ActiveBy G w S r v :=
    YuWeightedBurning.eventuallyActiveAlongWalk (Classical.choice (hG x v)) ⟨1, hSource⟩
  let deadline (v : V) : ℕ := Classical.choose (hReach v)
  refine ⟨Finset.univ.sup deadline, S, ?_, ?_⟩
  · intro t v hSelect hActive
    have ht : t = 0 := by
      by_contra ht
      simp [S, ht] at hSelect
    subst t
    exact (Nat.lt_irrefl 0) (YuWeightedBurning.activeBy_round_pos hActive)
  · intro v
    have hv : YuWeightedBurning.ActiveBy G w S (deadline v) v :=
      Classical.choose_spec (hReach v)
    exact YuWeightedBurning.activeBy_mono hv
      (Finset.le_sup (f := deadline) (Finset.mem_univ v))

/-- The first round by which all vertices can be activated by a legal calendar. -/
noncomputable def YuWeightedBurning.burningNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (hG : G.Connected) : ℕ := by
  classical
  exact Nat.find (YuWeightedBurning.completionExists G w hG)

theorem YuWeightedBurning.burningNumber_isLeast {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (hG : G.Connected) :
    IsLeast {r | ∃ S : YuWeightedBurning.Calendar V,
      YuWeightedBurning.Legal G w S ∧ YuWeightedBurning.Completes G w S r}
      (YuWeightedBurning.burningNumber G w hG) := by
  classical
  refine ⟨Nat.find_spec (YuWeightedBurning.completionExists G w hG), ?_⟩
  intro r hr
  exact Nat.find_min' (YuWeightedBurning.completionExists G w hG) hr

noncomputable def YuWeightedBurning.burningRatio {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (hG : G.Connected) : ℝ :=
  (YuWeightedBurning.burningNumber G w hG : ℝ) /
    Real.sqrt ((Fintype.card V : ℝ) * (YuWeightedBurning.maximumDelay w : ℝ))

/-- The limsup when both graph order and maximum delay tend to infinity. -/
def YuWeightedBurning.IsJointLimsup (c : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ),
      (∀ v, 0 < w v) → M ≤ Fintype.card V → M ≤ YuWeightedBurning.maximumDelay w →
      YuWeightedBurning.burningRatio G w hG ≤ c + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ (V : Type) (finite : Fintype V),
    letI := finite
    ∃ (G : SimpleGraph V) (hG : G.Connected) (w : V → ℕ),
      (∀ v, 0 < w v) ∧ M ≤ Fintype.card V ∧ M ≤ YuWeightedBurning.maximumDelay w ∧
      c - ε < YuWeightedBurning.burningRatio G w hG)

/-- Yu, arXiv:2612.24508v1, Question 5.1, the explicitly proposed equality. -/
def wishpool_target_prop : Prop :=
  YuWeightedBurning.IsJointLimsup (4 / Real.sqrt 15)
