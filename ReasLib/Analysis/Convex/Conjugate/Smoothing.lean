/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Seminorm.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Fenchel smoothing

The smoothed value is the supremum of the Fenchel pairing difference over covectors
where the conjugate is finite, with a quadratic penalty in the dual norm induced
by a positive-definite bilinear form. The module gives formulas for evaluating the
supremum at a maximizing covector.

If the dual norm on this finite domain is bounded by `L`, adding the penalty with
parameter `μ` decreases the value by at most `μ L² / 2`. This gives an approximation
bound for the original function at points where it equals the zero-penalty supremum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Section 6.1.1.
-/

public section

noncomputable section

open Module
open LinearMap (BilinForm)

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The affine pairing at `x` minus the Fenchel conjugate at `s`, with a quadratic penalty
`(μ / 2) * (B.dualNorm Fact.out s)^2` from the dual norm induced by the positive-definite data
of `B`. -/
@[expose] def fenchelSmoothingMaximand
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal)
    (x : E) (s : Dual ℝ E) : EReal :=
  (s x : EReal) - conjugate_function f s - (((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 : ℝ)

/-- On `finite_domain (conjugate_function f)`, the regularized maximand is the coercion of the
corresponding real-valued expression. -/
theorem fenchelSmoothingMaximand_eq_coe
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E}
    (hs : s ∈ finite_domain (conjugate_function f)) :
    fenchelSmoothingMaximand B f μ x s =
      (((s x : ℝ) - (conjugate_function f s).toReal - ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 : ℝ) :
        EReal) := by
  have hfinite := mem_finite_domain_iff.mp hs
  simp only [fenchelSmoothingMaximand, EReal.coe_sub, EReal.coe_toReal hfinite.1 hfinite.2]

/-- The Fenchel smoothing of `f` at `x` is the supremum over the finite domain of its conjugate
of the affine pairing minus the conjugate value and the quadratic dual-norm penalty with
nonnegative parameter `μ`. The supremum is in `EReal`, so an empty image has value `⊥` and an
unbounded-above image has value `⊤`. The real-valued maximum formula holds when a covector in
the finite domain attains the supremum. -/
@[expose] def fenchelSmoothing
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) : E → EReal :=
  fun x ↦
    sSup (fenchelSmoothingMaximand B f μ x '' finite_domain (conjugate_function f))

/-- Evaluating the Fenchel smoothing gives the defining regularized supremum over the finite
domain of the conjugate of `f`. -/
@[simp] theorem fenchelSmoothing_apply
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) :
    fenchelSmoothing B f μ x =
      sSup (fenchelSmoothingMaximand B f μ x '' finite_domain (conjugate_function f)) :=
  rfl

private theorem fenchelSmoothingMaximand_isGreatest
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E}
    (hs : s ∈ finite_domain (conjugate_function f))
    (hmax : IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s) :
    IsGreatest
      (fenchelSmoothingMaximand B f μ x '' finite_domain (conjugate_function f))
      (fenchelSmoothingMaximand B f μ x s) := by
  refine ⟨⟨s, hs, rfl⟩, ?_⟩
  intro y hy
  rcases hy with ⟨t, ht, rfl⟩
  exact (isMaxOn_iff.mp hmax) t ht

/-- At a maximizer `s` in the finite domain of the conjugate, the Fenchel smoothing equals
the regularized maximand evaluated at `s`. -/
theorem fenchelSmoothing_eq_maximand_of_isMaxOn
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E}
    (hs : s ∈ finite_domain (conjugate_function f))
    (hmax : IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s) :
    fenchelSmoothing B f μ x =
      fenchelSmoothingMaximand B f μ x s := by
  rw [fenchelSmoothing_apply]
  rw [(fenchelSmoothingMaximand_isGreatest B f μ x hs hmax).csSup_eq]

/-- At a maximizer `s` in the finite domain of the conjugate, the smoothing is the
coercion of the real value `⟪s, x⟫ - f^*(s) - (μ / 2) * (B.dualNorm Fact.out s)^2`. -/
theorem fenchelSmoothing_eq_coe_of_isMaxOn
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E}
    (hs : s ∈ finite_domain (conjugate_function f))
    (hmax : IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s) :
    fenchelSmoothing B f μ x =
      (((s x : ℝ) - (conjugate_function f s).toReal - ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 : ℝ) :
        EReal) := by
  rw [fenchelSmoothing_eq_maximand_of_isMaxOn B f μ x hs hmax]
  rw [fenchelSmoothingMaximand_eq_coe B f μ x hs]

/-- At a maximizer in the finite domain of the conjugate, the real value of the smoothing
equals the affine pairing minus the conjugate value and quadratic dual-norm penalty. -/
theorem fenchelSmoothing_toReal_eq_of_isMaxOn
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) {s : Dual ℝ E}
    (hs : s ∈ finite_domain (conjugate_function f))
    (hmax : IsMaxOn (fenchelSmoothingMaximand B f μ x) (finite_domain (conjugate_function f)) s) :
    (fenchelSmoothing B f μ x).toReal =
      (s x : ℝ) - (conjugate_function f s).toReal - ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 := by
  simpa only [EReal.toReal_coe] using
    congrArg EReal.toReal (fenchelSmoothing_eq_coe_of_isMaxOn B f μ x hs hmax)

/-- Setting the smoothing parameter to `0` recovers the unsmoothed Fenchel supremum over
the finite domain of the conjugate. -/
@[simp] theorem fenchelSmoothing_zero_apply
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (x : E) :
    fenchelSmoothing B f 0 x =
      sSup ((fun s : Dual ℝ E ↦ (s x : EReal) - conjugate_function f s) ''
        finite_domain (conjugate_function f)) := by
  rw [fenchelSmoothing_apply]
  apply congrArg sSup
  apply Set.image_congr'
  intro s
  simp [fenchelSmoothingMaximand]

/-- A nonnegative quadratic dual-norm penalty can only decrease the Fenchel smoothing
maximand. -/
private lemma fenchelSmoothingMaximand_le_zero
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) (μ : NNReal) (x : E) (s : Dual ℝ E) :
    fenchelSmoothingMaximand B f μ x s ≤
      fenchelSmoothingMaximand B f 0 x s := by
  have hpen_nonneg : 0 ≤ ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 :=
    mul_nonneg (div_nonneg μ.coe_nonneg (by norm_num)) (sq_nonneg _)
  have hle :
      (s x : EReal) - conjugate_function f s ≤
        (s x : EReal) - conjugate_function f s +
          ((((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 : ℝ) : EReal) :=
    le_add_of_nonneg_right (EReal.coe_nonneg.mpr hpen_nonneg)
  simpa [fenchelSmoothingMaximand] using EReal.sub_le_of_le_add hle

/-- On the finite domain of the conjugate, removing the quadratic penalty increases the
maximand by at most `μ L² / 2` when the induced dual norm is bounded there by `L`. -/
private lemma fenchelSmoothingMaximand_zero_le_add_budget
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal) {μ L : NNReal} (x : E) {s : Dual ℝ E}
    (hs : s ∈ finite_domain (conjugate_function f))
    (hdual : ∀ s ∈ finite_domain (conjugate_function f), B.dualNorm Fact.out s ≤ L) :
    fenchelSmoothingMaximand B f 0 x s ≤
      fenchelSmoothingMaximand B f μ x s +
        (((μ * L ^ 2) / 2 : NNReal) : EReal) := by
  have hnorm_nonneg := B.dualNorm_nonneg Fact.out s
  have hsq : (B.dualNorm Fact.out s) ^ 2 ≤ (L : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul (hdual s hs) (hdual s hs) hnorm_nonneg L.coe_nonneg
  have hpen_le :
      ((μ : ℝ) / 2) * (B.dualNorm Fact.out s) ^ 2 ≤ (((μ * L ^ 2) / 2 : NNReal) : ℝ) := by
    calc
      _ ≤ ((μ : ℝ) / 2) * (L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg μ.coe_nonneg (by norm_num))
      _ = _ := by
        simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
        ring
  rw [fenchelSmoothingMaximand_eq_coe B f 0 x hs,
    fenchelSmoothingMaximand_eq_coe B f μ x hs]
  -- On the finite domain, the comparison is an inequality between real coercions.
  change _ ≤ _ + ((((μ * L ^ 2) / 2 : NNReal) : ℝ) : EReal)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [NNReal.coe_zero, zero_div, zero_mul, sub_zero]
  linarith only [hpen_le]

/-- If every covector in the finite domain of the conjugate has induced dual norm at
most `L`, then the Fenchel smoothing at `x` lies between its zero-penalty value minus
`μ L² / 2` and the zero-penalty value itself. -/
theorem fenchelSmoothing_zero_bounds
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal)
    {μ L : NNReal}
    (x : E)
    (hdual : ∀ s ∈ finite_domain (conjugate_function f), B.dualNorm Fact.out s ≤ L) :
    fenchelSmoothing B f 0 x ≥ fenchelSmoothing B f μ x ∧
      fenchelSmoothing B f μ x ≥
        fenchelSmoothing B f 0 x - ((μ * L ^ 2) / 2 : NNReal) := by
  let S0 := fenchelSmoothingMaximand B f 0 x '' finite_domain (conjugate_function f)
  let Sμ := fenchelSmoothingMaximand B f μ x '' finite_domain (conjugate_function f)
  let budget : EReal := (((μ * L ^ 2) / 2 : NNReal) : EReal)
  have hsSup_upper : sSup Sμ ≤ sSup S0 := by
    -- Compare the two supremum sets pointwise via the nonnegative quadratic penalty.
    refine sSup_le ?_
    rintro y ⟨s, hs, rfl⟩
    exact
      (fenchelSmoothingMaximand_le_zero B f μ x s).trans
        (le_sSup (Set.mem_image_of_mem _ hs))
  have hsSup_lower :
      sSup S0 ≤ sSup Sμ + budget := by
    -- Each zero-penalty value is within the uniform budget of its smoothed counterpart.
    refine sSup_le ?_
    rintro y ⟨s, hs, rfl⟩
    have hsμ_mem :
        fenchelSmoothingMaximand B f μ x s ∈ Sμ :=
      Set.mem_image_of_mem _ hs
    have hsμ_le :
        fenchelSmoothingMaximand B f μ x s ≤ sSup Sμ :=
      le_sSup hsμ_mem
    have hsμ_budget :
        fenchelSmoothingMaximand B f μ x s + budget ≤ budget + sSup Sμ := by
      simpa [budget, add_comm, add_left_comm, add_assoc] using add_le_add_left hsμ_le budget
    exact
      (fenchelSmoothingMaximand_zero_le_add_budget
          (μ := μ) (L := L) B f x hs hdual).trans
        (by simpa [budget, add_comm, add_left_comm, add_assoc] using hsμ_budget)
  constructor
  · simpa only [fenchelSmoothing_apply, S0, Sμ] using hsSup_upper
  · simpa only [fenchelSmoothing_apply, S0, Sμ, budget] using EReal.sub_le_of_le_add hsSup_lower

/-- If `f x` equals its unsmoothed Fenchel supremum and the induced dual norm is bounded
by `L` on the finite domain of the conjugate, the Fenchel smoothing lies between
`f x - μ L² / 2` and `f x` in the extended real numbers. -/
theorem fenchelSmoothing_error_bounds
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef]
    (f : E → EReal)
    {μ L : NNReal}
    (x : E)
    (hf : f x = fenchelSmoothing B f 0 x)
    (hdual : ∀ s ∈ finite_domain (conjugate_function f), B.dualNorm Fact.out s ≤ L) :
    f x ≥ fenchelSmoothing B f μ x ∧
      fenchelSmoothing B f μ x ≥
        f x - ((μ * L ^ 2) / 2 : NNReal) := by
  simpa only [hf] using fenchelSmoothing_zero_bounds B f x hdual
