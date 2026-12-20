/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.PartialDeriv

/-!
# Space-time partial derivatives

`ProbabilityTheory.timePartialDeriv` differentiates a real-valued function
on Euclidean space times the real line with its spatial argument held fixed.
`ProbabilityTheory.IsTimeSpaceC21` requires existence and joint continuity of
the first time derivative, all first spatial partials, and all ordered second
spatial partials. The module also derives continuity of the function from
the first-order assumptions.
-/

@[expose] public section

namespace ProbabilityTheory

variable {d : ℕ}

/-- The time derivative `∂ₜ F` of a function on `ℝ^d × ℝ`, taken in the last coordinate. -/
noncomputable def timePartialDeriv
    (F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
  fun xt ↦ deriv (fun s : ℝ ↦ F (xt.1, s)) xt.2

-- Proof sketch: unfold `timePartialDeriv`; it is the one-variable derivative in the time slot
-- with the spatial variable frozen.
/-- Evaluating `(timePartialDeriv F)` at `(x,t)` gives the derivative of `s ↦ F(x,s)` at `t`. -/
theorem timePartialDeriv_def
    (F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    timePartialDeriv F xt =
      deriv (fun s : ℝ ↦ F (xt.1, s)) xt.2 := by
  -- Proof comment: `timePartialDeriv` is defined by freezing the spatial coordinate and taking
  -- the one-variable derivative in time.
  rfl

/-- A real-valued function on Euclidean space times the real line has C^{2,1} regularity
when its time partial, first spatial partials, and ordered second spatial partials
are genuine derivatives of the corresponding one-variable slices and are jointly
continuous. Spatial derivatives are taken with time fixed. Continuity of the
function itself follows from the first-order regularity data. -/
class IsTimeSpaceC21 (F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop where
  hasDerivAt_time (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (xt.1, s)) (timePartialDeriv F xt) xt.2
  continuous_timePartialDeriv : Continuous (timePartialDeriv F)
  hasDerivAt_space (i : Fin d) (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ F (xt.1 + EuclideanSpace.single i (s - xt.1 i), xt.2))
      (ReasLib.coordinatePartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i xt.1)
      (xt.1 i)
  continuous_spacePartialDeriv (i : Fin d) :
    Continuous
      (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ReasLib.coordinatePartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i xt.1)
  hasDerivAt_spaceSecond
      (i j : Fin d) (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        ReasLib.coordinatePartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i
          (xt.1 + EuclideanSpace.single j (s - xt.1 j)))
      (ReasLib.secondPartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i j xt.1)
      (xt.1 j)
  continuous_spaceSecondPartialDeriv (i j : Fin d) :
    Continuous
      (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ReasLib.secondPartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i j xt.1)

/-- Space-time C^{2,1} regularity is equivalent to existence and joint continuity
of the time partial and all first and ordered second spatial partials. -/
theorem isTimeSpaceC21_iff (F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    IsTimeSpaceC21 F ↔
    (∀ (xt : EuclideanSpace ℝ (Fin d) × ℝ),
      HasDerivAt (fun s : ℝ ↦ F (xt.1, s)) (timePartialDeriv F xt) xt.2) ∧
    Continuous (timePartialDeriv F) ∧
    (∀ (i : Fin d) (xt : EuclideanSpace ℝ (Fin d) × ℝ),
      HasDerivAt
        (fun s : ℝ ↦ F (xt.1 + EuclideanSpace.single i (s - xt.1 i), xt.2))
        (ReasLib.coordinatePartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i xt.1)
        (xt.1 i)) ∧
    (∀ (i : Fin d),
      Continuous
        (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ReasLib.coordinatePartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i xt.1)) ∧
    (∀ (i j : Fin d) (xt : EuclideanSpace ℝ (Fin d) × ℝ),
      HasDerivAt
        (fun s : ℝ ↦
          ReasLib.coordinatePartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i
            (xt.1 + EuclideanSpace.single j (s - xt.1 j)))
        (ReasLib.secondPartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i j xt.1)
        (xt.1 j)) ∧
    (∀ (i j : Fin d),
      Continuous
        (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ReasLib.secondPartialDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, xt.2)) i j
            xt.1)) := by
  constructor
  · intro h
    exact ⟨h.hasDerivAt_time, h.continuous_timePartialDeriv, h.hasDerivAt_space,
      h.continuous_spacePartialDeriv, h.hasDerivAt_spaceSecond,
      h.continuous_spaceSecondPartialDeriv⟩
  · rintro ⟨ht, hct, hs, hcs, hss, hcss⟩
    exact ⟨ht, hct, hs, hcs, hss, hcss⟩

/-- A constant real-valued function on Euclidean space times the real line is
C^{2,1}, with all its time and spatial partial derivatives equal to zero. -/
instance IsTimeSpaceC21.const (c : ℝ) :
    IsTimeSpaceC21 (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ c) where
  hasDerivAt_time xt := by
    simpa only [timePartialDeriv, deriv_const'] using hasDerivAt_const xt.2 c
  continuous_timePartialDeriv := by
    change Continuous (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun _ : ℝ ↦ c) xt.2)
    simpa only [deriv_const'] using
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ (0 : ℝ)))
  hasDerivAt_space i xt := by
    simpa only [ReasLib.coordinatePartialDeriv, deriv_const'] using hasDerivAt_const (xt.1 i) c
  continuous_spacePartialDeriv i := by
    simpa only [ReasLib.coordinatePartialDeriv, deriv_const'] using
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ (0 : ℝ)))
  hasDerivAt_spaceSecond i j xt := by
    simpa only [ReasLib.secondPartialDeriv, ReasLib.coordinatePartialDeriv, deriv_const'] using
      hasDerivAt_const (xt.1 j) (0 : ℝ)
  continuous_spaceSecondPartialDeriv i j := by
    simpa only [ReasLib.secondPartialDeriv, ReasLib.coordinatePartialDeriv, deriv_const'] using
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ (0 : ℝ)))

end ProbabilityTheory
