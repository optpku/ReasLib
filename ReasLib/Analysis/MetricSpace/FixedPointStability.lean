/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yi Yuan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.Contraction
import Mathlib.Tactic.Linarith

/-!
# Stability of fixed points of strict contractions

Suppose two strict contractions on a complete metric space differ uniformly by at most
`ε`. The distance between their fixed points is bounded by `ε / (1 - min c c')`,
where `c` and `c'` are their contraction constants. The triangle inequality
gives a bound using either contraction constant.

## References

* Terence Tao, *Analysis II*, Chapter 6, Section 6.6.
-/

/-- The triangle inequality through `f y₀` bounds the distance between fixed points
using the uniform discrepancy and the contraction coefficient of `f`. -/
private lemma dist_fixedPoints_le_add_mul_left
    {X : Type*} [MetricSpace X]
    (f g : X → X) (c : ℝ) (x0 y0 : X) (ε : ℝ)
    (hf : IsContractionConstant f c)
    (hx0 : Function.IsFixedPt f x0)
    (hy0 : Function.IsFixedPt g y0)
    (hclose : ∀ x : X, dist (f x) (g x) ≤ ε) :
    dist x0 y0 ≤ ε + c * dist x0 y0 := by
  have hcontraction : dist (f x0) (f y0) ≤ c * dist x0 y0 := hf.2.2 x0 y0
  have hclose_y0 : dist (f y0) (g y0) ≤ ε := hclose y0
  have hsum :
      dist (f x0) (f y0) + dist (f y0) (g y0) ≤ c * dist x0 y0 + ε :=
    add_le_add hcontraction hclose_y0
  have hfixed_rewrite : dist x0 y0 = dist (f x0) (g y0) := by
    calc
      dist x0 y0 = dist (f x0) y0 := by
        simpa [Function.IsFixedPt] using congrArg (fun z : X => dist z y0) hx0.symm
      _ = dist (f x0) (g y0) := by
        simpa [Function.IsFixedPt] using congrArg (fun z : X => dist (f x0) z) hy0.symm
  calc
    dist x0 y0 = dist (f x0) (g y0) := hfixed_rewrite
    _ ≤ dist (f x0) (f y0) + dist (f y0) (g y0) := dist_triangle (f x0) (f y0) (g y0)
    _ ≤ c * dist x0 y0 + ε := hsum
    _ = ε + c * dist x0 y0 := add_comm _ _

/-- The triangle inequality through `g x₀` bounds the distance between fixed points
using the uniform discrepancy and the contraction coefficient of `g`. -/
private lemma dist_fixedPoints_le_add_mul_right
    {X : Type*} [MetricSpace X]
    (f g : X → X) (c' : ℝ) (x0 y0 : X) (ε : ℝ)
    (hg : IsContractionConstant g c')
    (hx0 : Function.IsFixedPt f x0)
    (hy0 : Function.IsFixedPt g y0)
    (hclose : ∀ x : X, dist (f x) (g x) ≤ ε) :
    dist x0 y0 ≤ ε + c' * dist x0 y0 := by
  have hclose_x0 : dist (f x0) (g x0) ≤ ε := hclose x0
  have hcontraction : dist (g x0) (g y0) ≤ c' * dist x0 y0 := hg.2.2 x0 y0
  have hsum :
      dist (f x0) (g x0) + dist (g x0) (g y0) ≤ ε + c' * dist x0 y0 :=
    add_le_add hclose_x0 hcontraction
  have hfixed_rewrite : dist x0 y0 = dist (f x0) (g y0) := by
    calc
      dist x0 y0 = dist (f x0) y0 := by
        simpa [Function.IsFixedPt] using congrArg (fun z : X => dist z y0) hx0.symm
      _ = dist (f x0) (g y0) := by
        simpa [Function.IsFixedPt] using congrArg (fun z : X => dist (f x0) z) hy0.symm
  calc
    dist x0 y0 = dist (f x0) (g y0) := hfixed_rewrite
    _ ≤ dist (f x0) (g x0) + dist (g x0) (g y0) := dist_triangle (f x0) (g x0) (g y0)
    _ ≤ ε + c' * dist x0 y0 := hsum

/-- If `a < 1` and `d ≤ ε + a * d`, then `d ≤ ε / (1 - a)`. -/
private lemma le_div_one_sub_of_le_add_mul
    (d ε a : ℝ) (ha1 : a < 1) (hd : d ≤ ε + a * d) :
    d ≤ ε / (1 - a) := by
  have hpos : 0 < 1 - a := sub_pos.mpr ha1
  have hmul : d * (1 - a) ≤ ε := by
    nlinarith [hd]
  exact (le_div_iff₀ hpos).2 hmul

/-- In a complete metric space, if two strict contractions with real coefficients
`c, c' ∈ (0, 1)` differ by at most `ε > 0` at every input, any two corresponding fixed
points are at distance at most `ε / (1 - min c c')`. -/
public theorem fixed_point_distance_le_of_uniformly_close_strict_contractions
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f g : X → X) (c c' : ℝ) (x0 y0 : X) (ε : ℝ)
    (hf : IsContractionConstant f c)
    (hg : IsContractionConstant g c')
    (hx0 : Function.IsFixedPt f x0)
    (hy0 : Function.IsFixedPt g y0)
    (hε : 0 < ε)
    (hclose : ∀ x : X, dist (f x) (g x) ≤ ε) :
    dist x0 y0 ≤ ε / (1 - min c c') := by
  have _ : 0 ≤ ε := le_of_lt hε
  have hdist_c :
      dist x0 y0 ≤ ε + c * dist x0 y0 :=
    dist_fixedPoints_le_add_mul_left f g c x0 y0 ε hf hx0 hy0 hclose
  have hdist_c' :
      dist x0 y0 ≤ ε + c' * dist x0 y0 :=
    dist_fixedPoints_le_add_mul_right f g c' x0 y0 ε hg hx0 hy0 hclose
  have hdiv_c :
      dist x0 y0 ≤ ε / (1 - c) :=
    le_div_one_sub_of_le_add_mul
      (dist x0 y0) ε c hf.2.1 hdist_c
  have hdiv_c' :
      dist x0 y0 ≤ ε / (1 - c') :=
    le_div_one_sub_of_le_add_mul
      (dist x0 y0) ε c' hg.2.1 hdist_c'
  by_cases hcc : c ≤ c'
  · simpa only [min_eq_left hcc] using hdiv_c
  · simpa only [min_eq_right (le_of_not_ge hcc)] using hdiv_c'
