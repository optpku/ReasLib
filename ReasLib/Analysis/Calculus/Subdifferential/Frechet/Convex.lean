/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Fréchet subgradients of convex functions

For a real-valued convex function on the whole normed space, the Fréchet
subdifferential equals the convex subdifferential. A global affine support
gives the local Fréchet inequality. In the other direction, adding a small
multiple of the distance to the base point turns the local inequality into
a local minimum of a convex function. This minimum is global, and letting
the distance coefficient tend to zero recovers the global supporting
inequality.
-/

@[expose] public section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E} {p q : StrongDual ℝ E}

/-- For a convex real function, local Frechet supports are exactly the global supports. -/
theorem ConvexOn.frechetSubdifferentialAt_eq_subdifferentialAt (hf : ConvexOn ℝ univ f) :
    frechetSubdifferentialAt f x = subdifferentialAt f x := by
  rw [←subdifferentialWithinAt_univ]
  ext p
  constructor
  · intro hp y hy
    apply le_of_forall_pos_le_add
    intro η hη
    let ε := η/(‖y-x‖+1)
    have hε : 0 < ε := div_pos hη (by positivity)
    have hm : IsLocalMin (fun z => f z-p z+ε*dist z x) x := by
      filter_upwards [hp ε hε] with z hz
      rw [map_sub] at hz
      simp only [dist_self, mul_zero, add_zero, dist_eq_norm]
      linarith
    have hc : ConvexOn ℝ univ (fun z => f z-p z+ε*dist z x) := by
      exact (hf.sub (p.toLinearMap.concaveOn convex_univ)).add
        (ConvexOn.smul hε.le (convexOn_dist x convex_univ))
    have hg := IsMinOn.of_isLocalMin_of_convex_univ hm hc y
    simp only [dist_self, mul_zero, add_zero, dist_eq_norm] at hg
    have he : ε*(‖y-x‖+1) = η := by dsimp [ε]; field_simp
    rw [map_sub]
    linarith [hε.le]
  · intro hp ε hε
    filter_upwards [] with y
    have hs := hp y (mem_univ y)
    have hn := mul_nonneg hε.le (norm_nonneg (y-x))
    linarith
