/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Bornology
public import ReasLib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.Set
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Bounded images of convex functions on balls

A real convex function bounded above by `M` on an open ball is also
bounded below there. Reflecting a point across the center `x` and applying
the midpoint inequality gives the lower bound `2 * f x - M`.
The result holds in real seminormed spaces.
-/

@[expose] public section

section

open scoped Topology

/- At a left endpoint of its effective domain, a lower semicontinuous convex
extended-real-valued function avoiding bottom on that domain has a continuous real-valued
restriction. -/
open Set Metric Bornology in
/- An upper bounded convex real function on a ball is bounded on the whole ball.
No positivity of the radius, separation, completeness or finite dimension is required. -/
theorem ConvexOn.isBounded_image_ball_of_bddAbove {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {r : ℝ}
    (hf : ConvexOn ℝ (ball x r) f) (hupper : BddAbove (f '' ball x r)) :
    IsBounded (f '' ball x r) := by
  apply hupper.isBounded
  obtain ⟨M,hM⟩ := hupper
  refine ⟨2*f x-M,?_⟩
  rintro z ⟨y,hy,rfl⟩
  have hreflect : (2 : ℝ) • x-y ∈ ball x r := by
    have heq : (2 : ℝ) • x-y-x = -(y-x) := by rw [two_smul]; abel
    simpa only [mem_ball,dist_eq_norm,heq,norm_neg] using hy
  have hcenter : (1/2 : ℝ) • y+(1/2 : ℝ) • ((2 : ℝ) • x-y) = x := by
    calc
      _ = ((1/2 : ℝ)*2) • x := by rw [smul_sub,smul_smul]; abel
      _ = x := by norm_num
  have hmid := hf.2 hy hreflect (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  rw [hcenter] at hmid
  simp only [smul_eq_mul] at hmid
  have hu := hM (mem_image_of_mem f hreflect)
  linarith
