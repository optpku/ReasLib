module

public import ReasLib.Optimization.MixedInteger
public import Mathlib.Order.WithBot
import Mathlib.Tactic

public section

namespace MilpBranchAndBound

/-- A state of a generic MILP branch-and-bound run records the current active-node list, current
lower bound, and optional incumbent feasible point. -/
structure State (n m : ℕ) where
  activeNodes : List (Set (MixedRealPoint n m))
  lowerBound : WithBot ℝ
  incumbent : Option (MixedRealPoint n m)

/-- The number of active branch-and-bound nodes recorded in an execution state. -/
def State.activeNodeCount {n m : ℕ} (s : State n m) : ℕ := s.activeNodes.length

/-- The initial branch-and-bound state starts from the root relaxation `P₀`, the initial lower
bound `L₀`, and the optional initial incumbent. -/
@[expose] def initial {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) : State n m where
  activeNodes := [P₀]
  lowerBound := L₀
  incumbent := incumbent₀

/-- The root active-node list in `initial P₀ L₀ incumbent₀` is exactly `[P₀]`. -/
@[simp] theorem initial_activeNodes {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) :
    (initial P₀ L₀ incumbent₀).activeNodes = [P₀] := rfl

/-- The initial lower bound in `initial P₀ L₀ incumbent₀` is `L₀`. -/
@[simp] theorem initial_lowerBound {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) :
    (initial P₀ L₀ incumbent₀).lowerBound = L₀ := rfl

/-- The initial incumbent in `initial P₀ L₀ incumbent₀` is `incumbent₀`. -/
@[simp] theorem initial_incumbent {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) :
    (initial P₀ L₀ incumbent₀).incumbent = incumbent₀ := rfl

/-- `incumbentSpec S c h L incumbent` means that `incumbent`, when present, is a feasible point of
`S` whose objective value equals the stored lower bound `L`, and that `none` is allowed only at
the value `⊥`. -/
def incumbentSpec {n m : ℕ} (S : Set (MixedRealPoint n m)) (c : Fin n → ℝ) (h : Fin m → ℝ)
    (L : WithBot ℝ) (incumbent : Option (MixedRealPoint n m)) : Prop :=
  (incumbent = none → L = ⊥) ∧
    ∀ xy, incumbent = some xy →
      xy ∈ S ∧ (mixed_linear_objective c h xy : WithBot ℝ) = L

/-- `incumbentSpec S c h L none` says exactly that the stored lower bound is `⊥`. -/
@[simp] theorem incumbentSpec_none_iff {n m : ℕ} {S : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ} {h : Fin m → ℝ} {L : WithBot ℝ} :
    incumbentSpec S c h L none ↔ L = ⊥ := by
  simp [incumbentSpec]

/-- `incumbentSpec S c h L (some xy)` says exactly that `xy` is feasible for `S` and realizes the
stored lower bound `L`. -/
@[simp] theorem incumbentSpec_some_iff {n m : ℕ} {S : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ} {h : Fin m → ℝ} {L : WithBot ℝ} {xy : MixedRealPoint n m} :
    incumbentSpec S c h L (some xy) ↔
      xy ∈ S ∧ (mixed_linear_objective c h xy : WithBot ℝ) = L := by
  simp [incumbentSpec]


/-- A percentage-based branch-and-bound stopping condition requiring the incumbent objective
value `zBar` to reach the factor `(1 - p / 100)` of the current global upper bound. -/
def relativeGapStep (p zBar upperBound : ℝ) : Prop :=
  (1 - p / 100) * upperBound ≤ zBar

/-- If a nonnegative percentage `p` is at most `100`, a positive optimum `zStar` is bounded by
the current upper bound, and `relativeGapStep` holds, then the incumbent ratio is at least
`1 - p / 100`. -/
theorem relativeGapStep_spec
    {p zBar zStar upperBound : ℝ}
    (hp_nonneg : 0 ≤ p)
    (hp_le_hundred : p ≤ 100)
    (hzStar_pos : 0 < zStar)
    (hupper : zStar ≤ upperBound)
    (hstep : relativeGapStep p zBar upperBound) :
    zBar / zStar ≥ 1 - p / 100 := by
  have hstep_expanded : (1 - p / 100) * upperBound ≤ zBar := by
    simpa only [relativeGapStep] using hstep
  have hp_range : p ∈ Set.Icc (0 : ℝ) 100 := ⟨hp_nonneg, hp_le_hundred⟩
  have hfactor_nonneg : 0 ≤ 1 - p / 100 := by
    linarith [hp_range.2]
  have hscaled : (1 - p / 100) * zStar ≤ (1 - p / 100) * upperBound :=
    mul_le_mul_of_nonneg_left hupper hfactor_nonneg
  have hproduct : (1 - p / 100) * zStar ≤ zBar :=
    hscaled.trans hstep_expanded
  exact (le_div_iff₀ hzStar_pos).2 hproduct

end MilpBranchAndBound
