/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

/-!
# Mixed absolute and relative accuracy

Mixed `(ε, δ)` accuracy compares the candidate value scaled by `1 - δ` with
the reference value plus `ε`, where `ε > 0` and `0 < δ < 1`. A mixed
approximate solution also requires the candidate to be feasible and the reference
value to be a lower bound for the objective on the feasible set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

universe u

@[expose] public section

/-- The point `xBar` has mixed `(ε, δ)`-accuracy for the objective `hatf` with respect to
the reference point `xStar` when `ε > 0`, `δ ∈ (0, 1)`, and
`(1 - δ) * hatf xBar ≤ hatf xStar + ε`. -/
def HasMixedAccuracy {Q : Type u} (hatf : Q → ℝ) (xStar : Q) (ε δ : ℝ) (xBar : Q) : Prop :=
  0 < ε ∧
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - δ) * hatf xBar ≤ hatf xStar + ε

namespace HasMixedAccuracy

variable {Q : Type u} {hatf : Q → ℝ} {xStar xBar : Q} {ε δ : ℝ}

/-- The additive-accuracy parameter of a mixed-accuracy hypothesis is positive. -/
theorem epsilon_pos (h : HasMixedAccuracy hatf xStar ε δ xBar) :
    0 < ε :=
  h.1

/-- The relative-accuracy parameter of a mixed-accuracy hypothesis lies in `(0, 1)`. -/
theorem delta_mem_Ioo (h : HasMixedAccuracy hatf xStar ε δ xBar) :
    δ ∈ Set.Ioo (0 : ℝ) 1 :=
  h.2.1

/-- A mixed-accuracy hypothesis supplies the defining mixed absolute-relative inequality. -/
theorem mixed_accuracy_bound (h : HasMixedAccuracy hatf xStar ε δ xBar) :
    (1 - δ) * hatf xBar ≤ hatf xStar + ε :=
  h.2.2

end HasMixedAccuracy

/-- Expanding `HasMixedAccuracy` gives positivity of `ε`, membership of `δ` in `(0, 1)`, and
the defining inequality `(1 - δ) * hatf xBar ≤ hatf xStar + ε`. -/
theorem hasMixedAccuracy_iff {Q : Type u} (hatf : Q → ℝ) (xStar : Q) (ε δ : ℝ) (xBar : Q) :
    HasMixedAccuracy hatf xStar ε δ xBar ↔
      0 < ε ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 - δ) * hatf xBar ≤ hatf xStar + ε :=
  Iff.rfl

section

variable {X : Type u}

/-- A feasible point `xBar ∈ Q` is a mixed `(ε, δ)`-approximate solution for the objective
`hatF` over `Q` relative to `xStar` if `hatF xStar ≤ hatF x` for every `x ∈ Q` and
`xBar` has scalar mixed accuracy relative to `xStar`. -/
structure IsMixedApproximateSolution
    (Q : Set X) (hatF : X → ℝ) (xStar : X) (ε δ : ℝ) (xBar : X) : Prop where
  /-- The candidate point `xBar` belongs to the feasible set `Q`. -/
  feasible : xBar ∈ Q
  /-- The reference objective value `hatF xStar` is a lower bound for `hatF` on `Q`. -/
  optimal : IsMinOn hatF Q xStar
  /-- The candidate `xBar` has scalar mixed `(ε, δ)`-accuracy relative to `xStar`. -/
  mixedAccuracy : HasMixedAccuracy hatF xStar ε δ xBar

namespace IsMixedApproximateSolution

variable {Q : Set X} {hatF : X → ℝ} {xStar xBar : X} {ε δ : ℝ}

-- Keep this constructor transparent so its `out` field unfolds to the supplied projection.
set_option linter.defProp false in
/-- Package the lower-bound property of `hatF xStar` on `Q` as a `Fact`. -/
@[reducible]
def optimalFact
    (h : IsMixedApproximateSolution Q hatF xStar ε δ xBar) :
    Fact (IsMinOn hatF Q xStar) where
  out := h.optimal

-- Keep this constructor transparent so its `out` field unfolds to the supplied projection.
set_option linter.defProp false in
/-- Package the scalar mixed accuracy of the candidate point as a `Fact`. -/
@[reducible]
def mixedAccuracyFact
    (h : IsMixedApproximateSolution Q hatF xStar ε δ xBar) :
    Fact (HasMixedAccuracy hatF xStar ε δ xBar) where
  out := h.mixedAccuracy

/-- The absolute-accuracy parameter of a mixed approximate solution is positive. -/
theorem epsilon_pos
    (h : IsMixedApproximateSolution Q hatF xStar ε δ xBar) :
    0 < ε :=
  h.mixedAccuracy.epsilon_pos

/-- The relative-accuracy parameter of a mixed approximate solution lies in `(0, 1)`. -/
theorem delta_mem_Ioo
    (h : IsMixedApproximateSolution Q hatF xStar ε δ xBar) :
    δ ∈ Set.Ioo (0 : ℝ) 1 :=
  h.mixedAccuracy.delta_mem_Ioo

/-- A mixed approximate solution satisfies the defining mixed absolute-relative accuracy bound. -/
theorem mixed_accuracy
    (h : IsMixedApproximateSolution Q hatF xStar ε δ xBar) :
    (1 - δ) * hatF xBar ≤ hatF xStar + ε :=
  h.mixedAccuracy.mixed_accuracy_bound

end IsMixedApproximateSolution

-- Feasibility and the lower-bound property are structure fields. The scalar conditions
-- are equivalent to the remaining field by `hasMixedAccuracy_iff`.
/-- Expanding `IsMixedApproximateSolution` gives feasibility of `xBar`, the lower bound
`hatF xStar` on `Q`, positivity of `ε`, the constraint `δ ∈ (0, 1)`, and the mixed-accuracy inequality
`(1 - δ) * hatF xBar ≤ hatF xStar + ε`. -/
theorem isMixedApproximateSolution_iff
    (Q : Set X) (hatF : X → ℝ) (xStar : X) (ε δ : ℝ) (xBar : X) :
    IsMixedApproximateSolution Q hatF xStar ε δ xBar ↔
      xBar ∈ Q ∧
        IsMinOn hatF Q xStar ∧
        0 < ε ∧
        δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (1 - δ) * hatF xBar ≤ hatF xStar + ε := by
  constructor
  · intro h
    exact ⟨h.feasible, h.optimal, h.epsilon_pos, h.delta_mem_Ioo, h.mixed_accuracy⟩
  · rintro ⟨hfeasible, hoptimal, hε, hδ, hmixed⟩
    refine ⟨hfeasible, hoptimal, ?_⟩
    exact (hasMixedAccuracy_iff hatF xStar ε δ xBar).2 ⟨hε, hδ, hmixed⟩

end
