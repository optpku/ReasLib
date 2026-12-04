/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Const
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Basic

/-!
# Fréchet subgradients and differentiability

A continuous linear functional is the Fréchet derivative of a real-valued
function at a point exactly when it is a Fréchet subgradient of the function
there and its negative is a Fréchet subgradient of the negated function.
At a differentiable point the subdifferential is the singleton containing
the derivative. Adding a differentiable term translates the Fréchet
subdifferential by the derivative of that term.
-/

@[expose] public section

section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {x : E} {p q : StrongDual ℝ E}

/- Differentiability is equivalent to a pair of opposite local supports. -/
theorem hasFDerivAt_iff_mem_frechetSubdifferentialAt :
    HasFDerivAt f p x ↔
      p ∈ frechetSubdifferentialAt f x ∧ -p ∈ frechetSubdifferentialAt (-f) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h
    constructor
    · intro ε hε
      filter_upwards [h hε] with y hy
      rw [Real.norm_eq_abs, abs_le] at hy
      simpa only [neg_mul] using hy.1
    · intro ε hε
      filter_upwards [h hε] with y hy
      rw [Real.norm_eq_abs, abs_le] at hy
      simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
      linarith [hy.2]
  · rintro ⟨h₁,h₂⟩ ε hε
    filter_upwards [h₁ ε hε, h₂ ε hε] with y hy hz
    simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply] at hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith



private theorem zero_support (hp : p ∈ frechetSubdifferentialAt (0 : E → ℝ) x) : p = 0 := by
  have ht : Tendsto (fun y : E => x-(y-x)) (𝓝 x) (𝓝 x) := by
    simpa using
      (tendsto_const_nhds.sub (tendsto_id.sub_const x) :
        Tendsto (fun y : E => x-(y-x)) (𝓝 x) (𝓝 (x-(x-x))))
  have hn : -p ∈ frechetSubdifferentialAt (0 : E → ℝ) x := by
    intro ε hε
    filter_upwards [ht.eventually (hp ε hε)] with y hy
    have he : x-(y-x)-x = -(y-x) := by abel
    simpa only [Pi.zero_apply,he,norm_neg,map_neg,sub_zero,zero_sub,
      ContinuousLinearMap.neg_apply,neg_neg] using hy
  have hd := (hasFDerivAt_iff_mem_frechetSubdifferentialAt (f := (0 : E → ℝ))).mpr
    ⟨hp, by simpa only [neg_zero] using hn⟩
  exact hd.unique (hasFDerivAt_const (0 : ℝ) x)

/- Opposite local supports determine a unique functional without convexity. -/
theorem eq_neg_of_mem_frechetSubdifferentialAt_neg
    (hp : p ∈ frechetSubdifferentialAt f x) (hq : q ∈ frechetSubdifferentialAt (-f) x) :
    p = -q := by
  have hs : p+q ∈ frechetSubdifferentialAt (0 : E → ℝ) x := by
    simpa only [add_neg_cancel] using add_mem_frechetSubdifferentialAt hp hq
  exact eq_neg_of_add_eq_zero_left (zero_support hs)


/- A pointwise derivative determines the entire Frechet support set. -/
theorem HasFDerivAt.frechetSubdifferentialAt_eq_singleton (hf : HasFDerivAt f p x) :
    frechetSubdifferentialAt f x = {p} := by
  ext q
  constructor
  · intro hq
    have he := eq_neg_of_mem_frechetSubdifferentialAt_neg hq
      (hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hf).2
    simpa only [mem_singleton_iff, neg_neg] using he
  · rintro rfl
    exact (hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hf).1

/- Adding a pointwise differentiable function translates the Frechet support set. -/
theorem HasFDerivAt.mem_frechetSubdifferentialAt_add_iff (hg : HasFDerivAt g p x) :
    q ∈ frechetSubdifferentialAt (f+g) x ↔ q-p ∈ frechetSubdifferentialAt f x := by
  constructor
  · intro hq
    simpa only [sub_eq_add_neg, add_neg_cancel_right] using add_mem_frechetSubdifferentialAt hq
      (hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hg).2
  · intro hq
    simpa only [sub_add_cancel] using add_mem_frechetSubdifferentialAt hq
      (hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hg).1
