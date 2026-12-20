/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.RightDirectionalDerivative
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Extended-real Dini directional derivatives

The lower Dini directional derivative is the extended-real liminf of the
forward difference quotient as the step tends to zero through positive
values. The upper Dini derivative within a set uses the limsup over
positive steps that keep the displaced point in the set. When a right
directional derivative within the set exists, this upper Dini derivative
equals its value.
-/

@[expose] public section

noncomputable section

open Filter

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The lower Dini directional derivative is the liminf of the positive difference quotient
`(f (x + t • d) - f x) / t` as `t → 0`, viewed in `EReal` so no finiteness hypothesis is
silently imposed. -/
def lowerDiniDirectionalDeriv (f : X → ℝ) (x d : X) : EReal :=
  Filter.liminf
    (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))

/-- The lower Dini directional derivative is the extended-real liminf of the forward
difference quotient at zero. -/
theorem lowerDiniDirectionalDeriv_eq_liminf (f : X → ℝ) (x d : X) :
    lowerDiniDirectionalDeriv f x d =
      Filter.liminf
        (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := rfl

/-- The upper Dini directional derivative is the extended-real limsup of the difference
quotient as time tends to zero through positive scalars for which `x + t • d ∈ Y`. -/
def upperDiniDirectionalDerivWithin (Y : Set X) (f : X → ℝ) (x : Y) (d : X) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦ (((f ((x : X) + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y}))

/-- Unfolding formula for `upperDiniDirectionalDerivWithin`. -/
theorem upperDiniDirectionalDerivWithin_eq_limsup
    (Y : Set X) (f : X → ℝ) (x : Y) (d : X) :
    upperDiniDirectionalDerivWithin Y f x d =
      Filter.limsup
        (fun t : ℝ ↦ (((f ((x : X) + t • d) - f x) / t : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y})) :=
  rfl

/-- If the right directional derivative of `f` at `x` within `Y` in direction `d` exists
with value `f'`, the upper Dini directional derivative equals `f'` in the extended reals. -/
theorem upperDiniDirectionalDerivWithin_eq_of_hasDirectionalDerivWithinAt
    {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X}
    (h : HasDirectionalDerivWithinAt Y f f' x d) :
    upperDiniDirectionalDerivWithin Y f x d = (f' : EReal) := by
  let g : ℝ → ℝ := fun t ↦ f ((x : X) + t • d)
  let A : Set ℝ := {t : ℝ | (x : X) + t • d ∈ Y}
  -- The trace hypothesis keeps the upper-Dini filter nontrivial by identifying it with the
  -- usual right-neighborhood filter after restricting to admissible times.
  have hsource_ne : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ A)) := by
    have hrestrict :
        nhdsWithin (0 : ℝ) (Set.Ioi 0) = nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ A) := by
      simpa [A] using
        (nhdsWithin_restrict'' (Set.Ioi (0 : ℝ)) h.hasDirectionalTraceWithinDomain)
    rw [← hrestrict]
    rw [← mem_closure_iff_nhdsWithin_neBot]
    simp [closure_Ioi]
  have hslope :
      Tendsto
        (slope g 0)
        (nhdsWithin (0 : ℝ) (directionalDerivWithinDomain Y x d \ ({0} : Set ℝ)))
        (nhds f') := by
    simpa [g] using (hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt)
  have hslopeEReal :
      Tendsto
        (fun t : ℝ ↦ ((slope g 0 t : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (directionalDerivWithinDomain Y x d \ ({0} : Set ℝ)))
        (nhds (f' : EReal)) := by
    exact (EReal.tendsto_coe).2 hslope
  have hquot :
      Tendsto
        (fun t : ℝ ↦ (((f ((x : X) + t • d) - f x) / t : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ A))
        (nhds (f' : EReal)) := by
    rw [← directionalDerivWithinDomain_sdiff_zero_eq (Y := Y) (x := x) (d := d)]
    refine Filter.Tendsto.congr' ?_ hslopeEReal
    refine Filter.Eventually.of_forall ?_
    intro t
    simp [g, slope_def_field]
  -- Once the quotient has an honest limit, its limsup is exactly that limit.
  rw [upperDiniDirectionalDerivWithin_eq_limsup]
  simpa [A] using (@Filter.Tendsto.limsup_eq _ _ _ _ _ _ _ _ hsource_ne hquot)
