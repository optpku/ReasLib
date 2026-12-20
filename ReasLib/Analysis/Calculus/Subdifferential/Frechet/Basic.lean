/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Calculus of Fréchet subgradients

For real-valued functions on real normed spaces, Fréchet subgradients add
under addition of functions and scale by nonnegative constants.
A local minimum admits the zero subgradient. Precomposing a function
with a continuous linear map pulls back its subgradients by composition
with that map.
-/

@[expose] public section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {x : E} {p q : StrongDual ℝ E}

/-- Local Frechet supports add without convexity assumptions. -/
theorem add_mem_frechetSubdifferentialAt (hp : p ∈ frechetSubdifferentialAt f x)
    (hq : q ∈ frechetSubdifferentialAt g x) :
    p+q ∈ frechetSubdifferentialAt (f+g) x := by
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε), hq (ε/2) (half_pos hε)] with y hy hz
  simp only [Pi.add_apply, add_apply]
  linarith

/-- Nonnegative scaling transports a local support, including the zero scalar. -/
theorem smul_mem_frechetSubdifferentialAt (hp : p ∈ frechetSubdifferentialAt f x)
    {c : ℝ} (hc : 0 ≤ c) : c • p ∈ frechetSubdifferentialAt (c • f) x := by
  rcases eq_or_lt_of_le hc with he | hc
  · subst c
    intro ε hε
    filter_upwards [] with y
    simp only [zero_smul, Pi.zero_apply, zero_apply, sub_self]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (norm_nonneg _)
  · intro ε hε
    filter_upwards [hp (ε/c) (div_pos hε hc)] with y hy
    change -ε*‖y-x‖ ≤ c*f y-c*f x-c*p (y-x)
    calc
      -ε*‖y-x‖ = c*(-(ε/c)*‖y-x‖) := by field_simp [hc.ne']
      _ ≤ c*(f y-f x-p (y-x)) := mul_le_mul_of_nonneg_left hy hc.le
      _ = c*f y-c*f x-c*p (y-x) := by ring

/-- A local minimum has the zero continuous linear functional as a Frechet support. -/
theorem IsLocalMin.zero_mem_frechetSubdifferentialAt (hf : IsLocalMin f x) :
    (0 : StrongDual ℝ E) ∈ frechetSubdifferentialAt f x := by
  intro ε hε
  filter_upwards [hf] with y hy
  change -ε*‖y-x‖ ≤ f y-f x-0
  have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (norm_nonneg (y-x))
  linarith

/-- Pulling back a local Frechet support through a continuous linear map needs no
injectivity, surjectivity, inner product, convexity or completeness assumptions. -/
theorem ContinuousLinearMap.comp_mem_frechetSubdifferentialAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {f : F → ℝ} {x : E} {p : StrongDual ℝ F}
    (hp : p ∈ frechetSubdifferentialAt f (A x)) :
    p.comp A ∈ frechetSubdifferentialAt (f ∘ A) x := by
  intro ε hε
  have hc : 0 < ‖A‖ + 1 := by positivity
  have hsmall : 0 < ε / (‖A‖ + 1) := div_pos hε hc
  filter_upwards [A.continuous.continuousAt.eventually (hp _ hsmall)] with y hy
  change -(ε / (‖A‖ + 1)) * ‖A y - A x‖ ≤ f (A y) - f (A x) - p (A y - A x) at hy
  change -ε * ‖y - x‖ ≤ f (A y) - f (A x) - p (A (y - x))
  rw [← map_sub] at hy
  have hbound : ‖A (y - x)‖ ≤ (‖A‖ + 1) * ‖y - x‖ :=
    (A.le_opNorm (y - x)).trans (by nlinarith [norm_nonneg (y - x)])
  calc
    -ε * ‖y - x‖ = -(ε / (‖A‖ + 1)) * ((‖A‖ + 1) * ‖y - x‖) := by
      field_simp
    _ ≤ -(ε / (‖A‖ + 1)) * ‖A (y - x)‖ :=
      mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr hsmall.le)
    _ ≤ _ := hy
