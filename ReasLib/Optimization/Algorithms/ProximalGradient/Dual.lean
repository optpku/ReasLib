/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Smooth
public import ReasLib.Analysis.Convex.Conjugate.Primal
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
public import ReasLib.Analysis.Convex.Conjugate.Proper
public import ReasLib.Optimization.Proximal.Affine
public import ReasLib.Optimization.Proximal.Moreau
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Optimization.Problems.DualProximalGradient
public import ReasLib.Analysis.Normed.Lp.PiLp
public import ReasLib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Filter.Extr
public import ReasLib.Data.Real.Positive
public import Mathlib.Tactic.Linarith
import Batteries.Tactic.Alias

/-!
# Dual proximal gradient for linear composite objectives

The Lagrange dual for a linear composite splits, after negating its
objective, into a smooth conjugate term and a possibly nonsmooth
conjugate term. Strong convexity of the primal term gives the curvature
bound for the smooth dual term. The dual iteration therefore takes a
forward step on that term and a proximal step on the other.

The primal representation computes an argmax using the adjoint of the
linear map. The conjugate gradient and the scaled Moreau identity
connect the primal representation to the same dual trajectory.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

universe u v

noncomputable section

open scoped Gradient

section

variable {E : Type u} {Y : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

/-- The Lagrange dual objective of a two-term convex program with coupling map `A`, evaluated at
an algebraic-dual variable `y` as the negated sum of the conjugates of the two objective terms. -/
def dual_based_proximal_gradient_lagrange_dual_objective
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) : Module.Dual ℝ Y → EReal :=
  fun y ↦ -conjugate_function f (A.dualMap y) - conjugate_function g (-y)

/-- Evaluating the Lagrange dual objective at `y` gives
`-conjugate_function f (A.dualMap y) - conjugate_function g (-y)`. -/
@[simp] theorem dual_based_proximal_gradient_lagrange_dual_objective_apply
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrange_dual_objective f g A y =
      -conjugate_function f (A.dualMap y) - conjugate_function g (-y) := rfl


/-- The dual proximal-gradient `F` term evaluates the conjugate of `f` at the dual pullback `A.dualMap y`. -/
def dual_based_proximal_gradient_dual_F_term
    (f : E → EReal) (A : E →ₗ[ℝ] Y) : Module.Dual ℝ Y → EReal :=
  conjugate_function f ∘ A.dualMap

/-- Evaluating the dual proximal-gradient `F` term gives the conjugate at `A.dualMap y`. -/
@[simp] theorem dual_based_proximal_gradient_dual_F_term_apply
    (f : E → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_dual_F_term f A y =
      conjugate_function f (A.dualMap y) := rfl

/-- The dual proximal-gradient `G` term evaluates the conjugate of `g` at the negated dual variable. -/
def dual_based_proximal_gradient_dual_G_term
    (g : Y → EReal) : Module.Dual ℝ Y → EReal :=
  conjugate_function g ∘ Neg.neg

/-- Evaluating the dual proximal-gradient `G` term gives the conjugate at `-y`. -/
@[simp] theorem dual_based_proximal_gradient_dual_G_term_apply
    (g : Y → EReal) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_dual_G_term g y =
      conjugate_function g (-y) := rfl

/-- The pointwise sum of the two dual proximal-gradient terms is the negated Lagrange dual objective when both terms avoid `⊥`. -/
theorem DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y)
    (hF : dual_based_proximal_gradient_dual_F_term f A y ≠ ⊥)
    (hG : dual_based_proximal_gradient_dual_G_term g y ≠ ⊥) :
    (dual_based_proximal_gradient_dual_F_term f A +
        dual_based_proximal_gradient_dual_G_term g) y =
      -dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  rw [Pi.add_apply, dual_based_proximal_gradient_dual_F_term_apply,
    dual_based_proximal_gradient_dual_G_term_apply,
    dual_based_proximal_gradient_lagrange_dual_objective_apply]
  have hF_top : -conjugate_function f (A.dualMap y) ≠ ⊤ := by
    intro h
    have h' : conjugate_function f (A.dualMap y) = ⊥ := by
      simpa using congrArg Neg.neg h
    exact hF h'
  have hneg :
      -(-conjugate_function f (A.dualMap y) - conjugate_function g (-y)) =
        - -conjugate_function f (A.dualMap y) + conjugate_function g (-y) :=
    EReal.neg_sub (Or.inr (by simpa using hG)) (Or.inl hF_top)
  simpa using hneg.symm

/-- The optimal value of the Lagrange dual problem is the supremum of the range of the dual
objective over the algebraic dual. -/
def dual_based_proximal_gradient_lagrange_dual_problem_value
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) : EReal :=
  sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A))

/-- Expanding the dual problem value gives the supremum of the attained values of the dual
objective. -/
@[simp] theorem dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) :
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A =
      sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A)) :=
  rfl

/-- If both dual proximal-gradient terms avoid `⊥` everywhere, their infimum is the negated
Lagrange dual problem value. -/
theorem DualBasedProximalGradient.infimum_eq_neg_lagrange_dual_problem_value
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (hF : ∀ y, dual_based_proximal_gradient_dual_F_term f A y ≠ ⊥)
    (hG : ∀ y, dual_based_proximal_gradient_dual_G_term g y ≠ ⊥) :
    sInf
        (Set.range
          ((dual_based_proximal_gradient_dual_F_term f A +
            dual_based_proximal_gradient_dual_G_term g))) =
      -dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  rw [dual_based_proximal_gradient_lagrange_dual_problem_value]
  have hrange :
      Set.range
          (dual_based_proximal_gradient_dual_F_term f A +
            dual_based_proximal_gradient_dual_G_term g) =
        -Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rw [DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective
        f g A y (hF y) (hG y)]
      simp [Set.mem_neg]
    · intro hz
      have hz' : -z ∈ Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A) := by
        simpa [Set.mem_neg] using hz
      rcases hz' with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective
        f g A y (hF y) (hG y)]
      simpa using congrArg Neg.neg hy
  rw [hrange]
  exact ereal_sInf_neg
    (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A))

/-- For two proper extended-real-valued functions, the Lagrange dual objective equals the
infimum of the split objective minus the residual pairing over all primal pairs. -/
theorem lagrange_dual_objective_eq_sInf_lagrangian
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y)
    (hf_proper : IsProperExtendedRealFunction f) (hg_proper : IsProperExtendedRealFunction g) :
    dual_based_proximal_gradient_lagrange_dual_objective f g A y =
      sInf (Set.range fun xz : E × Y ↦
        (f xz.1 + g xz.2 - (y (A xz.1 - xz.2) : EReal))) := by
  have hf_affine_ne_top (x : E) : (((A.dualMap y) x : EReal) - f x) ≠ ⊤ := by
    by_cases hfx_top : f x = ⊤
    · simp [hfx_top]
    · lift f x to ℝ using ⟨hfx_top, hf_proper.ne_bot x⟩ with fx hfx
      simpa [← hfx, EReal.coe_sub] using (EReal.coe_ne_top ((A.dualMap y) x - fx))
  have hg_affine_ne_top (z : Y) : (((-y) z : EReal) - g z) ≠ ⊤ := by
    by_cases hgz_top : g z = ⊤
    · simp [hgz_top]
    · lift g z to ℝ using ⟨hgz_top, hg_proper.ne_bot z⟩ with gz hgz
      simpa [← hgz, EReal.coe_sub] using (EReal.coe_ne_top ((-y) z - gz))
  have affine_split (x : E) (z : Y) :
      f x + g z - (y (A x - z) : EReal) =
        (f x - ((A.dualMap y) x : EReal)) + (g z + (y z : EReal)) := by
    have hy : (y (A x - z) : EReal) = (((A.dualMap y) x - y z : ℝ) : EReal) := by
      simp [LinearMap.dualMap_apply, map_sub]
    rw [hy]
    have hs : -((((A.dualMap y) x - y z : ℝ) : EReal)) =
        -(((A.dualMap y) x : EReal)) + (y z : EReal) := by
      change (((-(((A.dualMap y) x - y z)) : ℝ)) : EReal) =
          (((-((A.dualMap y) x) + y z : ℝ)) : EReal)
      norm_num [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    rw [sub_eq_add_neg, hs]
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have ereal_sInf_neg (s : Set EReal) : sInf (-s) = -sSup s := by
    refine le_antisymm ?_ ?_
    · have hsSup : sSup s ≤ -sInf (-s) := by
        refine sSup_le fun x hx ↦ ?_
        have hsInf : sInf (-s) ≤ -x := by
          exact sInf_le (by simpa [Set.mem_neg] using hx : -x ∈ -s)
        exact EReal.le_neg.mp hsInf
      exact EReal.le_neg.mpr hsSup
    · refine le_sInf fun z hz ↦ ?_
      exact EReal.neg_le.mpr (le_sSup (by simpa [Set.mem_neg] using hz : -z ∈ s))
  let ψ : E × Y → EReal :=
    fun xz ↦ (((A.dualMap y) xz.1 : EReal) - f xz.1) + (((-y) xz.2 : EReal) - g xz.2)
  have hrange :
      Set.range (fun xz : E × Y ↦ (f xz.1 + g xz.2 - (y (A xz.1 - xz.2) : EReal))) =
        -Set.range ψ := by
    ext w
    constructor
    · rintro ⟨⟨x, z⟩, rfl⟩
      rw [Set.mem_neg]
      refine ⟨(x, z), ?_⟩
      have hx_ne_top : (((A.dualMap y) x : EReal) - f x) ≠ ⊤ :=
        hf_affine_ne_top x
      have hz_ne_top : (((-y) z : EReal) - g z) ≠ ⊤ :=
        hg_affine_ne_top z
      have hsplit :
          (f x + g z - (y (A x - z) : EReal)) =
            -((((A.dualMap y) x : EReal) - f x) + (((-y) z : EReal) - g z)) := by
        have hx_split :
            -(((A.dualMap y) x : EReal) - f x) = f x - ((A.dualMap y) x : EReal) := by
          rw [EReal.neg_sub] <;> simp [sub_eq_add_neg, add_comm]
        have hz_split : -((((-y) z : EReal) - g z)) = g z + (y z : EReal) := by
          rw [EReal.neg_sub] <;> simp [add_comm]
        calc
          (f x + g z - (y (A x - z) : EReal))
              = (f x - ((A.dualMap y) x : EReal)) + (g z + (y z : EReal)) := by
                  exact affine_split x z
          _ = -(((A.dualMap y) x : EReal) - f x) - ((((-y) z : EReal) - g z)) := by
                  rw [← hx_split, ← hz_split]
                  simp [sub_eq_add_neg]
          _ = -((((A.dualMap y) x : EReal) - f x) + (((-y) z : EReal) - g z)) := by
                  rw [(EReal.neg_add (.inr hz_ne_top) (.inl hx_ne_top)).symm]
      calc
        ψ (x, z) = -(-ψ (x, z)) := by simp [ψ]
        _ = -(f x + g z - (y (A x - z) : EReal)) := by
          rw [hsplit]
    · rw [Set.mem_neg]
      rintro ⟨⟨x, z⟩, hw⟩
      refine ⟨(x, z), ?_⟩
      have hx_ne_top : (((A.dualMap y) x : EReal) - f x) ≠ ⊤ :=
        hf_affine_ne_top x
      have hz_ne_top : (((-y) z : EReal) - g z) ≠ ⊤ :=
        hg_affine_ne_top z
      have hsplit :
          (f x + g z - (y (A x - z) : EReal)) =
            -((((A.dualMap y) x : EReal) - f x) + (((-y) z : EReal) - g z)) := by
        have hx_split :
            -(((A.dualMap y) x : EReal) - f x) = f x - ((A.dualMap y) x : EReal) := by
          rw [EReal.neg_sub] <;> simp [sub_eq_add_neg, add_comm]
        have hz_split : -((((-y) z : EReal) - g z)) = g z + (y z : EReal) := by
          rw [EReal.neg_sub] <;> simp [add_comm]
        calc
          (f x + g z - (y (A x - z) : EReal))
              = (f x - ((A.dualMap y) x : EReal)) + (g z + (y z : EReal)) := by
                  exact affine_split x z
          _ = -(((A.dualMap y) x : EReal) - f x) - ((((-y) z : EReal) - g z)) := by
                  rw [← hx_split, ← hz_split]
                  simp [sub_eq_add_neg]
          _ = -((((A.dualMap y) x : EReal) - f x) + (((-y) z : EReal) - g z)) := by
                  rw [(EReal.neg_add (.inr hz_ne_top) (.inl hx_ne_top)).symm]
      have hw' : w = (f x + g z - (y (A x - z) : EReal)) := by
        calc
          w = -(-w) := by simp
          _ = -ψ (x, z) := by rw [← hw]
          _ = (f x + g z - (y (A x - z) : EReal)) := by
            rw [hsplit]
      exact hw'.symm
  have hf_conj_ne_bot : conjugate_function f (A.dualMap y) ≠ ⊥ := by
    rcases hf_proper.effective_domain_nonempty with ⟨z, hz⟩
    have hz_term : (((A.dualMap y) z : EReal) - f z) ≤ conjugate_function f (A.dualMap y) := by
      rw [conjugate_function_apply]
      exact le_sSup (Set.mem_range_self z)
    have hfz_top : f z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
    lift f z to ℝ using ⟨hfz_top, hf_proper.ne_bot z⟩ with fz hfz
    have hz_term_ne_bot : (((A.dualMap y) z : EReal) - f z) ≠ ⊥ := by
      simpa [← hfz, EReal.coe_sub] using EReal.coe_ne_bot ((A.dualMap y) z - fz)
    exact bot_lt_iff_ne_bot.mp
      ((bot_lt_iff_ne_bot.mpr hz_term_ne_bot).trans_le (by simpa [← hfz] using hz_term))
  have hg_conj_ne_bot : conjugate_function g (-y) ≠ ⊥ := by
    rcases hg_proper.effective_domain_nonempty with ⟨z, hz⟩
    have hz_term : (((-y) z : EReal) - g z) ≤ conjugate_function g (-y) := by
      rw [conjugate_function_apply]
      exact le_sSup (Set.mem_range_self z)
    have hfz_top : g z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
    lift g z to ℝ using ⟨hfz_top, hg_proper.ne_bot z⟩ with fz hfz
    have hz_term_ne_bot : (((-y) z : EReal) - g z) ≠ ⊥ := by
      simpa [← hfz, EReal.coe_sub] using EReal.coe_ne_bot ((-y) z - fz)
    exact bot_lt_iff_ne_bot.mp
      ((bot_lt_iff_ne_bot.mpr hz_term_ne_bot).trans_le (by simpa [← hfz] using hz_term))
  -- Rewrite the dual objective as the negative of a separable supremum over `(x, z)`.
  calc
    dual_based_proximal_gradient_lagrange_dual_objective f g A y
        = -(conjugate_function f (A.dualMap y) + conjugate_function g (-y)) := by
            rw [dual_based_proximal_gradient_lagrange_dual_objective_apply]
            rw [(EReal.neg_add (.inl hf_conj_ne_bot) (.inr hg_conj_ne_bot)).symm]
    _ = -(sSup (Set.range fun x : E ↦ ((A.dualMap y) x : EReal) - f x) +
          sSup (Set.range fun z : Y ↦ (((-y) z : EReal) - g z))) := by
            rw [conjugate_function_apply, conjugate_function_apply]
    _ = -((⨆ x : E, ((A.dualMap y) x : EReal) - f x) +
          ⨆ z : Y, (((-y) z : EReal) - g z)) := by
            rw [sSup_range, sSup_range]
    _ = -(⨆ xz : E × Y, ψ xz) := by
            rw [EReal.iSup_add_eq_iSup_prod]
    _ = -sSup (Set.range ψ) := by
            rw [← sSup_range]
    _ = sInf (-Set.range ψ) := by
            simpa using (ereal_sInf_neg (Set.range ψ)).symm
    _ = sInf (Set.range fun xz : E × Y ↦
          (f xz.1 + g xz.2 - (y (A xz.1 - xz.2) : EReal))) := by
            rw [← hrange]

end

section

variable {E : Type u} {Y : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

/-- The equality-constrained split Lagrangian with residual `A x - z` and dual variable `y`. -/
def dual_based_proximal_gradient_lagrangian
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) : EReal :=
  (f x + g z) - (y (A x - z) : EReal)

/-- Evaluating the split Lagrangian gives the split objective minus the residual pairing. -/
@[simp] theorem dual_based_proximal_gradient_lagrangian_apply
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrangian f g A x z y =
      f x + g z - (y (A x - z) : EReal) := by
  rfl

/-- The split Lagrangian separates into affine perturbations in the two primal variables. -/
theorem dual_based_proximal_gradient_lagrangian_eq_affine_split
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrangian f g A x z y =
      (f x - ((A.dualMap y) x : EReal)) + (g z + (y z : EReal)) := by
  rw [dual_based_proximal_gradient_lagrangian_apply]
  have hy : (y (A x - z) : EReal) = (((A.dualMap y) x - y z : ℝ) : EReal) := by
    simp [LinearMap.dualMap_apply, map_sub]
  rw [hy]
  have hs : -((((A.dualMap y) x - y z : ℝ) : EReal)) =
      -(((A.dualMap y) x : EReal)) + (y z : EReal) := by
    change (((-(((A.dualMap y) x - y z)) : ℝ)) : EReal) =
      (((-((A.dualMap y) x) + y z : ℝ)) : EReal)
    norm_num [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [sub_eq_add_neg, hs]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The split Lagrangian in transpose form is `f x + g z - (Aᵀ y)(x) + y(z)`. -/
theorem dual_based_proximal_gradient_lagrangian_eq_dualMap_form
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrangian f g A x z y =
      f x + g z - ((A.dualMap y) x : EReal) + (y z : EReal) := by
  rw [dual_based_proximal_gradient_lagrangian_eq_affine_split]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

end

section

open InnerProductSpace (toDualMap)

variable {Y : Type v} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Evaluating the dual proximal-gradient term `G` at the Riesz functional of `y` gives the
primal conjugate of `g` at `-y`. -/
@[simp] theorem dual_based_proximal_gradient_dual_G_primal_apply
    (g : Y → EReal) (y : Y) :
    dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ Y y) =
      conjugate_function_primal g (-y) := by
  -- Expand both conjugates and identify dual negation with primal negation.
  rw [dual_based_proximal_gradient_dual_G_term_apply, conjugate_function_primal_apply]
  congr 1
  ext x
  -- Negation commutes with the Riesz identification pointwise.
  simp [InnerProductSpace.toDualMap_apply_apply]

/-- If `g` is proper and convex on a finite-dimensional real inner-product space, then its
primal conjugate precomposed with negation is proper. -/
theorem dual_based_proximal_gradient_dual_G_primal_proper
    [FiniteDimensional ℝ Y]
    (g : Y → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) :
    IsProperExtendedRealFunction (fun y : Y ↦ conjugate_function_primal g (-y)) := by
  have hg_conj_proper : IsProperExtendedRealFunction (conjugate_function_primal g) :=
    conjugate_function_primal_proper_of_proper_convex g hg_proper hg_convex
  refine ⟨?_, ?_⟩
  · -- Properness on `g∗` immediately gives the no-`⊥` field after negation.
    intro y
    exact hg_conj_proper.ne_bot (-y)
  · -- A finite point for `g∗` pulls back to a finite point of `y ↦ g∗(-y)`.
    rcases hg_conj_proper.effective_domain_nonempty with ⟨y0, hy0⟩
    refine ⟨-y0, ?_⟩
    simpa using hy0

/-- The primal conjugate of `g` precomposed with negation is lower semicontinuous and convex. -/
theorem dual_based_proximal_gradient_dual_G_primal_closed_and_convex
    (g : Y → EReal) :
    LowerSemicontinuous (fun y : Y ↦ conjugate_function_primal g (-y)) ∧
      is_convex_function (fun y : Y ↦ conjugate_function_primal g (-y)) := by
  let negCLM : Y →L[ℝ] Y := -ContinuousLinearMap.id ℝ Y
  let negId : Y →ₗ[ℝ] Y := -LinearMap.id
  constructor
  · -- Closedness is preserved by continuous precomposition with negation.
    have hnegClosed :
        LowerSemicontinuous (fun y : Y ↦ conjugate_function_primal g (negCLM y)) :=
      (conjugate_function_closed_and_convex g).1.comp negCLM.continuous
    simpa [negCLM] using hnegClosed
  · -- Convexity is preserved by linear precomposition with the negation map.
    have hnegConvex :
        is_convex_function (fun y : Y ↦ conjugate_function_primal g (negId y + 0)) :=
      is_convex_function_precompose_linearMap_add
        (conjugate_function_closed_and_convex g).2
        negId
        0
    simpa [negId] using hnegConvex

end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Evaluating the dual proximal-gradient term `F` at the Riesz functional of `y` gives the
primal conjugate of `f` at `A.adjoint y`. -/
@[simp] theorem dual_based_proximal_gradient_dual_F_primal_apply
    (f : E → EReal) (A : E →ₗ[ℝ] Y) (y : Y) :
    dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ Y y) =
      conjugate_function_primal f (A.adjoint y) := by
  -- Expand both terms and identify the pulled-back dual functional.
  rw [dual_based_proximal_gradient_dual_F_term_apply, conjugate_function_primal_apply]
  congr 1
  ext x
  -- The transpose pullback `A.dualMap` agrees with the primal adjoint under the Riesz map.
  simpa [LinearMap.dualMap_apply, InnerProductSpace.toDualMap_apply_apply] using
    (A.adjoint_inner_left x y).symm

/-- The pullback of the primal conjugate of `f` along `A.adjoint` is convex. -/
theorem dual_based_proximal_gradient_dual_F_primal_convex
    (f : E → EReal) (A : E →ₗ[ℝ] Y) :
    is_convex_function (fun y : Y ↦ conjugate_function_primal f (A.adjoint y)) := by
  -- Use convexity of the primal conjugate before precomposing.
  have hconj_convex : is_convex_function (conjugate_function_primal f) :=
    (conjugate_function_closed_and_convex f).2
  -- Precomposing a convex function with the linear map `A.adjoint` preserves convexity.
  simpa using
    is_convex_function_precompose_linearMap_add
      hconj_convex
      A.adjoint
      0

/-- If `f` is proper and lower semicontinuous and its real part is `σ`-strongly convex on
the effective domain, then its primal conjugate is finite at every `A.adjoint y`. -/
theorem dual_based_proximal_gradient_dual_F_primal_finite_valued
    (σ : PosReal) (f : E → EReal) (A : E →ₗ[ℝ] Y)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)) :
    ∀ y : Y,
      conjugate_function_primal f (A.adjoint y) ≠ ⊥ ∧
        conjugate_function_primal f (A.adjoint y) < ⊤ := by
  intro y
  -- Finiteness of the continuous-dual conjugate applies at the Riesz functional of the adjoint image.
  have hfinite := conjugate_function_finite_of_proper_closed_strongConvexOn
    (σ : ℝ) (PosReal.coe_pos σ) f hf_proper hf_closed hf_strong (toDualMap ℝ E (A.adjoint y))
  rw [conjugate_function_strongDual_apply] at hfinite
  rw [conjugate_function_primal_apply]
  exact hfinite

/-- If `f` is proper and lower semicontinuous and its real part is `σ`-strongly convex on
the effective domain, then the real part of its primal conjugate pulled back along `A.adjoint`
is globally smooth with constant `‖A.toContinuousLinearMap‖₊^2 / σ`. -/
theorem dual_based_proximal_gradient_dual_F_primal_is_l_smooth
    (σ : PosReal) (f : E → EReal) (A : E →ₗ[ℝ] Y)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)) :
    is_l_smooth_on
      (fun y : Y ↦ (conjugate_function_primal f (A.adjoint y)).toReal)
      Set.univ
      (Real.toNNReal (1 / (σ : ℝ)) * ‖A.toContinuousLinearMap‖₊ ^ (2 : ℕ)) := by
  have hs := is_l_smooth_on.precompose_continuousAffineMap
    (φ := A.adjoint.toContinuousLinearMap.toContinuousAffineMap)
    (conjugate_function_primal.isLSmoothOn_of_strongConvexOn σ f hf_proper hf_closed hf_strong)
  change is_l_smooth_on (fun y : Y ↦ (conjugate_function_primal f (A.adjoint y)).toReal)
    Set.univ (Real.toNNReal (1 / (σ : ℝ)) * ‖A.adjoint.toContinuousLinearMap‖₊ ^ (2 : ℕ)) at hs
  rwa [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.nnnorm_map] at hs

/-- The Lagrange dual objective on a finite-dimensional real inner product space is the
negated sum of the primal conjugates evaluated at the adjoint image and the negative argument. -/
abbrev dual_based_proximal_gradient_lagrange_dual_objective_primal
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) : Y → EReal :=
  fun y ↦ -conjugate_function_primal f (A.adjoint y) - conjugate_function_primal g (-y)

/-- Evaluating the primal Lagrange dual objective gives the negative conjugate of the first
term at the adjoint image minus the conjugate of the second term at the negative argument. -/
@[simp] theorem dual_based_proximal_gradient_lagrange_dual_objective_primal_apply
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Y) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      -conjugate_function_primal f (A.adjoint y) - conjugate_function_primal g (-y) := rfl

end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

/-- The primal-coordinate Lagrange dual objective equals the algebraic-dual objective
evaluated at the Riesz image of the coordinate. -/
lemma primalDualObjective_eq_dualOwner
    (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V y) := by
  -- Express the primal formula through the two algebraic-dual terms.
  calc
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
        -dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V y) -
          dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V y) := by
          rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply,
            ← dual_based_proximal_gradient_dual_F_primal_apply (f := f) (A := A) (y := y),
            ← dual_based_proximal_gradient_dual_G_primal_apply (g := g) (y := y)]
    _ =
        dual_based_proximal_gradient_lagrange_dual_objective
          f g A (toDualMap ℝ V y) := by
          rw [dual_based_proximal_gradient_lagrange_dual_objective_apply,
            dual_based_proximal_gradient_dual_F_term_apply,
            dual_based_proximal_gradient_dual_G_term_apply]

/-- Every primal-coordinate Lagrange dual objective value is bounded above by the
supremum over the algebraic dual. -/
lemma dualObjective_le_dualProblemValue
    (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y ≤
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  -- Bound the value at the Riesz image by the supremum.
  rw [dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup]
  calc
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
        dual_based_proximal_gradient_lagrange_dual_objective
          f g A (toDualMap ℝ V y) :=
      primalDualObjective_eq_dualOwner (f := f) (g := g) (A := A) y
    _ ≤
        sSup
          (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A)) := by
          exact le_sSup ⟨toDualMap ℝ V y, rfl⟩

/-- For proper lower-semicontinuous `f` whose real part is strongly convex on its effective
domain, and proper convex `g`, the sum of the Riesz-pulled-back terms equals the negative
Lagrange dual objective at each coordinate. -/
lemma dualCompositeObjective_eq_negDualObjective
    (σ : PosReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    (y : V) :
    ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) y =
      -(dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y) := by
  have hF_ne_bot :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V y) ≠ ⊥ := by
    rw [dual_based_proximal_gradient_dual_F_primal_apply (f := f) (A := A) (y := y)]
    exact
      (dual_based_proximal_gradient_dual_F_primal_finite_valued
        (σ := σ)
        (f := f)
        (A := A)
        hf_proper
        hf_closed
        hf_strong
        y).1
  have hG_ne_bot :
      dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V y) ≠ ⊥ := by
    let hGproper :=
      dual_based_proximal_gradient_dual_G_primal_proper
        (g := g)
        hg_proper
        hg_convex
    rw [dual_based_proximal_gradient_dual_G_primal_apply (g := g) (y := y)]
    exact hGproper.ne_bot y
  -- Apply the sign identity at the Riesz image.
  calc
    ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) y =
        -dual_based_proximal_gradient_lagrange_dual_objective
          f g A (toDualMap ℝ V y) := by
          exact
            DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective
              f
              g
              A
              (toDualMap ℝ V y)
              hF_ne_bot
              hG_ne_bot
    _ = -(dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y) := by
          rw [← primalDualObjective_eq_dualOwner (f := f) (g := g) (A := A) y]

/-- The primal-coordinate Lagrange dual objective never takes the value `⊤` when `f` is proper
and lower semicontinuous with strongly convex real part on its effective domain, and `g` is
proper and convex. -/
lemma dualObjective_ne_top
    (σ : PosReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y ≠ ⊤ := by
  have hF_finite :=
    dual_based_proximal_gradient_dual_F_primal_finite_valued
      (σ := σ)
      (f := f)
      (A := A)
      hf_proper
      hf_closed
      hf_strong
      y
  let hGproper :=
    dual_based_proximal_gradient_dual_G_primal_proper
      (g := g)
      hg_proper
      hg_convex
  have hnegF_ne_top : -(conjugate_function_primal f (A.adjoint y)) ≠ ⊤ := by
    intro htop
    exact hF_finite.1 (by simpa using congrArg Neg.neg htop)
  have hnegG_ne_top : -(conjugate_function_primal g (-y)) ≠ ⊤ := by
    intro htop
    exact hGproper.ne_bot y (by simpa using congrArg Neg.neg htop)
  -- Rewrite `q y` as a sum of two non-`⊤` terms.
  rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, sub_eq_add_neg]
  simpa using EReal.add_ne_top hnegF_ne_top hnegG_ne_top

/-- The primal-coordinate Lagrange dual objective takes a value above `⊥` when `f` is proper
and lower semicontinuous with strongly convex real part on its effective domain, and `g` is
proper and convex. -/
lemma exists_dualObjective_ne_bot
    (σ : PosReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) :
    ∃ y : V, dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y ≠ ⊥ := by
  let hGproper :=
    dual_based_proximal_gradient_dual_G_primal_proper
      (g := g)
      hg_proper
      hg_convex
  rcases hGproper.effective_domain_nonempty with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hF_finite :=
    dual_based_proximal_gradient_dual_F_primal_finite_valued
      (σ := σ)
      (f := f)
      (A := A)
      hf_proper
      hf_closed
      hf_strong
      y
  have hnegF_ne_bot : -(conjugate_function_primal f (A.adjoint y)) ≠ ⊥ := by
    intro hbot
    exact hF_finite.2.ne (by simpa using congrArg Neg.neg hbot)
  have hGy_ne_top : conjugate_function_primal g (-y) ≠ ⊤ := by
    simpa [effective_domain] using (mem_effective_domain.mp hy).ne
  have hnegG_ne_bot : -(conjugate_function_primal g (-y)) ≠ ⊥ := by
    intro hbot
    exact hGy_ne_top (by simpa using congrArg Neg.neg hbot)
  -- A sum of two non-`⊥` summands stays above `⊥`.
  rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, sub_eq_add_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨hnegF_ne_bot, hnegG_ne_bot⟩

end

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The operator-norm smoothness bound `‖A‖² / σ` for a positive parameter `σ`. -/
def dual_based_proximal_gradient_dual_lipschitz_constant
    (A : E →L[ℝ] V) (σ : Set.Ioi (0 : ℝ)) : ℝ :=
  ‖A‖ ^ (2 : ℕ) / (σ : ℝ)

/-- The dual smoothness bound equals `‖A‖² / σ`. -/
theorem dual_based_proximal_gradient_dual_lipschitz_constant_eq
    (A : E →L[ℝ] V) (σ : Set.Ioi (0 : ℝ)) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ =
      ‖A‖ ^ (2 : ℕ) / (σ : ℝ) :=
  rfl

/-- An admissible constant parameter for the dual proximal-gradient method is a positive real
`L` satisfying the lower bound `L_F = ‖A‖² / σ ≤ L`. -/
abbrev DualBasedProximalGradientDualStepsizeParameter
    (A : E →L[ℝ] V) (σ : Set.Ioi (0 : ℝ)) :=
  { L : Set.Ioi (0 : ℝ) // dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) }

namespace DualBasedProximalGradientDualStepsizeParameter

/-- Every admissible dual proximal-gradient parameter satisfies `‖A‖² / σ ≤ L`. -/
theorem lower_bound
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) :=
  L.2

end DualBasedProximalGradientDualStepsizeParameter

/-- The admissible next dual iterates from `y^k` are the proximal points of `(1 / L) G` at the
forward-gradient point `y^k - (1 / L) gradF(y^k)`, where `gradF` represents the gradient of the
smooth term `F`. -/
def dual_based_proximal_gradient_dual_step
    (G : V → EReal) (gradF : V → V) (L : Set.Ioi (0 : ℝ)) (yk : V) : Set V :=
  prox[((((1 / (L : ℝ) : ℝ) : EReal) • G))] (yk - (1 / (L : ℝ) : ℝ) • gradF yk)

/-- A point belongs to the dual proximal-gradient step set exactly when it is a proximal point of
`(1 / L) G` at `y^k - (1 / L) gradF(y^k)`. -/
@[simp] theorem mem_dual_based_proximal_gradient_dual_step_iff
    {G : V → EReal} {gradF : V → V} {L : Set.Ioi (0 : ℝ)} {yk yNext : V} :
    yNext ∈ dual_based_proximal_gradient_dual_step G gradF L yk ↔
      yNext ∈ prox[((((1 / (L : ℝ) : ℝ) : EReal) • G))]
        (yk - (1 / (L : ℝ) : ℝ) • gradF yk) :=
  Iff.rfl

/-- An initialized dual proximal-gradient trajectory starts at `y0` and follows the
proximal-gradient recursion for `F + G` with a constant positive parameter at least `‖A‖² / σ`. -/
structure is_dual_based_proximal_gradient_dual_trajectory
    (F G : V → EReal) [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ)
    (y : ℕ → V) (y0 : V) : Prop where
  zero_eq : y 0 = y0
  trajectory : is_proximal_gradient_trajectory F G y (fun _ ↦ (L : Set.Ioi (0 : ℝ)))

/-- A dual proximal-gradient trajectory starts from the prescribed initial point `y^0 = y0`. -/
theorem is_dual_based_proximal_gradient_dual_trajectory_zero
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    y 0 = y0 :=
  h.zero_eq

/-- At every iteration, a dual proximal-gradient trajectory lies in the interior of the
effective domain of `F` and satisfies the constant-parameter proximal-gradient update. -/
theorem is_dual_based_proximal_gradient_dual_trajectory_step
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0)
    (k : ℕ) :
    y k ∈ interior (effective_domain F) ∧
      y (k + 1) ∈ proximal_gradient_step F G (y k) (L : Set.Ioi (0 : ℝ)) :=
  h.trajectory k

namespace is_dual_based_proximal_gradient_dual_trajectory

/-- The `k`th iterate of an initialized dual proximal-gradient trajectory, viewed as a point
of the interior of the effective domain of its smooth objective. -/
def iterate
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) (k : ℕ) :
    interior (effective_domain F) :=
  proximal_gradient_trajectory_iterate h.trajectory k

/-- The underlying value of the interior-domain iterate is the original sequence value. -/
@[simp] theorem iterate_val
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) (k : ℕ) :
    (h.iterate k).val = y k :=
  rfl

end is_dual_based_proximal_gradient_dual_trajectory

end

section

variable {V : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The dual step with the canonical gradient of `F` equals the proximal-gradient step
for the composite objective `F + G`. -/
theorem dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step
    (F G : V → EReal) (L : Set.Ioi (0 : ℝ))
    (yk : V) :
    dual_based_proximal_gradient_dual_step
        G
        (fun y : V ↦ ∇ (fun z : V ↦ (F z).toReal) y)
        L
        yk =
      proximal_gradient_step F G yk L :=
  rfl

/-- An initialized dual proximal-gradient trajectory is a proximal-gradient trajectory
with the same constant parameter. -/
theorem is_dual_based_proximal_gradient_dual_trajectory.toIsProximalGradientTrajectory
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : V → EReal} {A : E →L[ℝ] V} {σ : Set.Ioi (0 : ℝ)}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    is_proximal_gradient_trajectory F G y (fun _ ↦ (L : Set.Ioi (0 : ℝ))) :=
  h.trajectory

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reciprocal parameter `σ⁻¹` is an admissible dual proximal-gradient stepsize for the
identity map. -/
theorem dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound
    (σ : Set.Ioi (0 : ℝ)) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (ContinuousLinearMap.id ℝ E) σ ≤ (σ : ℝ)⁻¹ := by
  rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq]
  have hid_norm_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hid_sq_le : ‖ContinuousLinearMap.id ℝ E‖ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E), hid_norm_le]
  have hσ : 0 < (σ : ℝ) := σ.2
  have hdiv : ‖ContinuousLinearMap.id ℝ E‖ ^ (2 : ℕ) / (σ : ℝ) ≤ 1 / (σ : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hid_sq_le (inv_nonneg.mpr hσ.le)
  simpa [one_div] using hdiv

/-- The canonical admissible dual proximal-gradient stepsize parameter for the identity map is
the reciprocal value `σ⁻¹`. -/
abbrev dual_based_proximal_gradient_identity_stepsize_parameter
    (σ : Set.Ioi (0 : ℝ)) :
    DualBasedProximalGradientDualStepsizeParameter
      (ContinuousLinearMap.id ℝ E) σ :=
  ⟨⟨(σ : ℝ)⁻¹, inv_pos.mpr (show 0 < (σ : ℝ) from σ.2)⟩,
    dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound σ⟩

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- For the diagonal duplication operator `𝒜(z) = (z, …, z)`, the dual proximal-gradient
smoothness bound satisfies `L = ‖𝒜‖² / σ = p / σ` for every positive parameter `σ`. -/
@[simp] theorem dual_block_duplication_fdpg_lipschitz_constant_eq
    (σ : Set.Ioi (0 : ℝ)) (p : ℕ) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (dual_block_duplication E p) σ =
      (p : ℝ) / (σ : ℝ) := by
  rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq, dual_block_duplication_opNorm_sq]

end

namespace DualProximalGradient

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gradient of a shifted adjoint pullback of a strongly convex function’s primal conjugate
is the linear image of the conjugate gradient at the shifted point. -/
lemma gradient_shiftedConjugate
    (σ : Set.Ioi (0 : ℝ)) (f : E → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (v : V) :
    ∇ (fun z : V ↦ (((conjugate_function_primal f) (A.adjoint z + b)).toReal)) v =
      A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) := by
  let fStarReal : E → ℝ := fun x ↦ (((conjugate_function_primal f) x).toReal)
  let AadjMap : V →L[ℝ] E := A.adjoint.toContinuousLinearMap
  have hdiffFStar : DifferentiableAt ℝ fStarReal (A.adjoint v + b) := by
    -- Global smoothness gives differentiability of the primal conjugate.
    simpa [fStarReal] using
      (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
        σ f hf_proper hf_closed hf_strong).1
        (A.adjoint v + b)
        (by simp)
  have hdiffShifted : DifferentiableAt ℝ (fun x : E ↦ fStarReal (x + b)) (A.adjoint v) := by
    -- Recenter the differentiability statement at the shifted point `A.adjoint v + b`.
    rw [differentiableAt_comp_add_right b]
    simpa [fStarReal] using hdiffFStar
  have hderiv :
      fderiv ℝ (fun z : V ↦ fStarReal (A.adjoint z + b)) v =
        (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap := by
    -- Differentiate the composite `z ↦ fStarReal (A.adjoint z + b)` via the linear pullback
    -- `A.adjoint` and the shifted conjugate surface.
    change fderiv ℝ (fun z : V ↦ (fun x : E ↦ fStarReal (x + b)) (A.adjoint z)) v =
      (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap
    have hcomp :
        fderiv ℝ (fun z : V ↦ (fun x : E ↦ fStarReal (x + b)) (A.adjoint z)) v =
          (fderiv ℝ (fun x : E ↦ fStarReal (x + b)) (A.adjoint v)).comp AadjMap := by
      simpa [AadjMap] using! (hdiffShifted.hasFDerivAt.comp v AadjMap.hasFDerivAt).fderiv
    rw [hcomp, fderiv_comp_add_right b]
  have hgradMap :
      (fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap =
        (InnerProductSpace.toDual ℝ V)
          (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) := by
    -- Identify the Fréchet derivative with the Riesz image of the pushed-forward gradient.
    have hgradAt := hdiffFStar.hasGradientAt
    have hFDerivAt := hgradAt.hasFDerivAt
    have hgradFStar :
        fderiv ℝ fStarReal (A.adjoint v + b) =
          (InnerProductSpace.toDual ℝ E)
            (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) := by
      simpa [fStarReal] using hFDerivAt.fderiv
    ext y
    calc
      ((fderiv ℝ fStarReal (A.adjoint v + b)).comp AadjMap) y
          = fderiv ℝ fStarReal (A.adjoint v + b) (AadjMap y) := by
              rfl
      _ = fderiv ℝ fStarReal (A.adjoint v + b) (A.adjoint y) := by
            simp [AadjMap]
      _ = inner ℝ (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) (A.adjoint y) := by
            rw [hgradFStar, InnerProductSpace.toDual_apply_apply]
      _ = inner ℝ (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) y := by
            rw [LinearMap.adjoint_inner_right]
      _ =
          (InnerProductSpace.toDual ℝ V)
            (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) y := by
            rfl
  -- Convert the derivative identity back to the corresponding gradient formula.
  simpa [gradient, fStarReal] using
    congrArg ((InnerProductSpace.toDual ℝ V).symm) (hderiv.trans hgradMap)

/-- The proximal set of a reciprocal-scaled conjugate precomposed with negation is the
negated image of the conjugate proximal set at the negated base point. -/
lemma prox_negConjugate
    (g : V → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) (L : Set.Ioi (0 : ℝ)) (w : V) :
    prox[((((1 / (L : ℝ) : ℝ) : EReal) • fun z : V ↦ (conjugate_function_primal g) (-z)))] w =
      (fun u ↦ -u) '' prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] (-w) := by
  let gScaled : V → EReal := (((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g))
  let φ : V →ᴬ[ℝ] V := (-ContinuousLinearMap.id ℝ V).toContinuousAffineMap
  have hgConjProper : IsProperExtendedRealFunction (conjugate_function_primal g) :=
    conjugate_function_primal_proper_of_proper_convex g hg_proper hg_convex
  have hgScaledProper : IsProperExtendedRealFunction gScaled :=
    (scaled_function_proper_closed_convex_of_pos (conjugate_function_primal g)
      hgConjProper
      ((conjugateFunctionStrongDual_closedConvex g).1.comp
        (InnerProductSpace.toDual ℝ V).continuous)
      (is_convex_function_precompose_affineMap
        (conjugateFunctionStrongDual_closedConvex g).2
        (InnerProductSpace.toDual ℝ V).toLinearMap.toAffineMap)
      ⟨1 / (L : ℝ), show 0 < 1 / (L : ℝ) from div_pos zero_lt_one L.2⟩).1
  have hφ :
      φ.contLinear ∘L ContinuousLinearMap.adjoint φ.contLinear = (1 : ℝ) • (1 : V →L[ℝ] V) := by
    -- The negation map is an isometry, so composing it with its adjoint gives the identity.
    ext z
    simp [φ, ContinuousLinearMap.adjoint_id]
  calc
    prox[((((1 / (L : ℝ) : ℝ) : EReal) • fun z : V ↦ (conjugate_function_primal g) (-z)))] w
        = prox[gScaled ∘ φ] w := by
            congr 1
    _ =
        (fun z : V ↦ w + ((1 : ℝ)⁻¹ • ContinuousLinearMap.adjoint φ.contLinear) (z - φ w)) ''
          prox[((1 : EReal) • gScaled)] (φ w) := by
            simpa using
              proximal_mapping_precompose_continuousAffineMap
                gScaled hgScaledProper φ 1 zero_lt_one hφ w
    _ = (fun u ↦ -u) '' prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] (-w) := by
      -- Simplify the affine correction for the special affine map `φ = -id`.
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, ?_, ?_⟩
        · simpa [gScaled, φ] using hz
        · simp [φ, ContinuousLinearMap.adjoint_id, ← add_assoc]
      · rintro ⟨z, hz, hy⟩
        refine ⟨z, ?_, ?_⟩
        · simpa [gScaled, φ] using hz
        · simpa [φ, ContinuousLinearMap.adjoint_id, ← add_assoc] using hy

/-- A point belongs to the negated reciprocal-scaled conjugate proximal set exactly when a
proximal point of the positively scaled primal function yields the affine update. -/
lemma mem_negConjugateProx_iff
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (v yNext : V) (L : Set.Ioi (0 : ℝ))
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    yNext ∈ (fun u ↦ -u) '' prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] ((1 / (L : ℝ) : ℝ) • A x - v) ↔
      ∃ p ∈ prox[(((L : ℝ) : EReal) • g)] (A x - (L : ℝ) • v),
        yNext = v - (1 / (L : ℝ)) • A x + (1 / (L : ℝ)) • p := by
  rcases scaled_function_proper_closed_convex_of_pos g hg_proper hg_closed hg_convex L with
    ⟨hgScaledProper, hgScaledClosed, hgScaledConvex⟩
  rcases prox_eq_singleton_of_proper_closed_convex
      (((L : EReal) • g)) hgScaledProper hgScaledClosed hgScaledConvex
      (A x - (L : ℝ) • v) with
    ⟨p, hpSingleton⟩
  have hdualSingleton :=
    dual_moreau_prox_eq_singleton
      g hg_proper hg_closed hg_convex L (A x - (L : ℝ) • v) p hpSingleton
  have hbase :
      ((L : ℝ)⁻¹ • (A x - (L : ℝ) • v)) = ((1 / (L : ℝ) : ℝ) • A x - v) := by
    -- Normalize the Moreau base point into the forward point.
    have hL : (L : ℝ) ≠ 0 := ne_of_gt L.2
    rw [smul_sub, smul_smul]
    simp [one_div, hL]
  have hdualSingletonBase :
      prox[((((1 / (L : ℝ) : ℝ) : EReal) • (conjugate_function_primal g)))] ((1 / (L : ℝ) : ℝ) • A x - v) =
        {((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))} := by
    simpa [hbase] using hdualSingleton
  have hnegResidual :
      -((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p)) =
        v - (1 / (L : ℝ) : ℝ) • A x + (1 / (L : ℝ) : ℝ) • p := by
    -- Expand the negated Moreau residual into the affine dual update.
    have hL : (L : ℝ) ≠ 0 := ne_of_gt L.2
    calc
      -((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))
          = (L : ℝ)⁻¹ • p - (L : ℝ)⁻¹ • (A x - (L : ℝ) • v) := by
              rw [smul_sub, neg_sub]
      _ = v - (1 / (L : ℝ) : ℝ) • A x + (1 / (L : ℝ) : ℝ) • p := by
            rw [smul_sub, smul_smul]
            simp [one_div, hL, sub_eq_add_neg, add_left_comm, add_comm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huSingleton :
        u = (L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p) := by
      have : u ∈ ({((L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p))} : Set V) := by
        rw [hdualSingletonBase] at hu
        exact hu
      simpa using this
    -- Express the transported Moreau singleton by its proximal witness.
    refine ⟨p, ?_, ?_⟩
    · have hpMem : p ∈ ({p} : Set V) := by simp
      simp [hpSingleton]
    · simp [huSingleton, hnegResidual]
  · intro hy
    -- Rewrite the unique proximal witness as the transported Moreau residual.
    rcases hy with ⟨p', hp', hyEq⟩
    have hp'Eq : p' = p := by
      have : p' ∈ ({p} : Set V) := by
        simpa [hpSingleton] using hp'
      simpa using this
    refine ⟨(L : ℝ)⁻¹ • ((A x - (L : ℝ) • v) - p), ?_, ?_⟩
    · rw [hdualSingletonBase]
      simp
    · simp [hyEq, hp'Eq, hnegResidual]

/-- The dual proximal-gradient step for a shifted adjoint conjugate and a negated conjugate
is characterized by a primal proximal witness and its affine dual update. -/
theorem mem_shiftedDualStep_iff
    (σ : Set.Ioi (0 : ℝ)) (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) (y v : V) (L : Set.Ioi (0 : ℝ)) :
    y ∈ dual_based_proximal_gradient_dual_step
      (fun z : V ↦ (conjugate_function_primal g) (-z))
      (fun w ↦ ∇ (fun z : V ↦ (((conjugate_function_primal f) (A.adjoint z + b)).toReal)) w)
      L
      v ↔
      ∃ p ∈ prox[(((L : ℝ) : EReal) • g)] (A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) - (L : ℝ) • v),
        y = v - (1 / (L : ℝ)) • A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b)) + (1 / (L : ℝ)) • p := by
  -- Rewrite the dual-step owner into the explicit proximal point at the forward-gradient base.
  rw [mem_dual_based_proximal_gradient_dual_step_iff]
  -- Normalize the shifted conjugate gradient into `A` applied to the canonical primal point.
  rw [gradient_shiftedConjugate σ f A b hf_proper hf_closed hf_strong v]
  -- Transport the proximal mapping of `z ↦ (conjugate_function_primal g) (-z)` through the involution `u ↦ -u`.
  change y ∈
      prox[((((1 / (L : ℝ) : ℝ) : EReal) • fun z : V ↦ (conjugate_function_primal g) (-z)))]
        (v - (1 / (L : ℝ) : ℝ) • A (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))) ↔ _
  rw [prox_negConjugate g hg_proper hg_convex L]
  -- Express the Moreau decomposition by its proximal witness.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    mem_negConjugateProx_iff
      g
      A
      (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))
      v
      y
      L
      hg_proper
      hg_closed
      hg_convex

end

end DualProximalGradient

section

variable {E : Type u} {V : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [NormedAddCommGroup V] [Module ℝ V]

/-- The admissible dual updates in step (b) of the dual proximal-gradient method--primal
representation. A next dual iterate `y⁺` is obtained from a proximal point
`p ∈ prox_{L g}(A x - L y)` by the affine correction
`y⁺ = y - (1 / L) A x + (1 / L) p`. -/
def dual_proximal_gradient_primal_y_step
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (y : V) (L : PosReal) : Set V :=
  (fun p : V ↦ y - (1 / L : ℝ) • A x + (1 / L : ℝ) • p) ''
    prox[((L : EReal) • g)] (A x - (L : ℝ) • y)

-- Proof sketch: unfold `dual_proximal_gradient_primal_y_step`; membership in the image set is
-- exactly the existence of a proximal point `p` with the displayed affine update formula.
/-- Membership in `dual_proximal_gradient_primal_y_step g A x y L` is equivalent to the existence
of a proximal point `p ∈ prox_{L g}(A x - L y)` producing the updated dual iterate
`y - (1 / L) A x + (1 / L) p`. -/
theorem mem_dual_proximal_gradient_primal_y_step_iff
    {g : V → EReal} {A : E →ₗ[ℝ] V} {x : E} {y yNext : V} {L : PosReal} :
    yNext ∈ dual_proximal_gradient_primal_y_step g A x y L ↔
      ∃ p ∈ prox[((L : EReal) • g)] (A x - (L : ℝ) • y),
        yNext = y - (1 / L : ℝ) • A x + (1 / L : ℝ) • p := by
  constructor
  · intro hyNext
    rcases hyNext with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, hpNext⟩
    exact ⟨p, hp, hpNext.symm⟩

end

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gradient of the shifted adjoint pullback of a proper lower-semicontinuous function
that is strongly convex on its effective domain is the linear image of its conjugate gradient
at the shifted point. -/
alias shiftedGradientConjugatePullback_eq := DualProximalGradient.gradient_shiftedConjugate

/-- For a proper convex function `g` and positive `L`, the proximal set of
`z ↦ (1 / L) * g∗(-z)` is the negated image of the scaled-conjugate proximal set at `-w`. -/
alias proxNegatedConjugate_eq_negImageScaledConjugateProx := DualProximalGradient.prox_negConjugate

/-- For a proper lower-semicontinuous convex function `g` and positive `L`, membership in the
negated reciprocal-scaled conjugate proximal set is equivalent to membership in the primal
`y`-step at `x` and `v`. -/
lemma negScaledConjugateProx_mem_iff_memDualPrimalYStep
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (v yNext : V) (L : PosReal)
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    yNext ∈ (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (conjugate_function_primal g)))] ((1 / L : ℝ) • A x - v) ↔
      yNext ∈ dual_proximal_gradient_primal_y_step g A x v L := by
  rw [mem_dual_proximal_gradient_primal_y_step_iff]
  simpa only [PosReal.coe_div, PosReal.coe_one] using
    DualProximalGradient.mem_negConjugateProx_iff g A x v yNext L hg_proper hg_closed hg_convex

/-- For proper lower-semicontinuous functions `f` and `g`, with `f` strongly convex on its
effective domain and `g` convex, the shifted dual proximal-gradient step for
`F(y) = f∗(A.adjoint y + b)` and `G(y) = g∗(-y)` equals the primal-representation `y`-step
at `xTilde = ∇ (fun x ↦ (conjugate_function_primal f x).toReal) (A.adjoint v + b)`.
This canonical point is the maximizer of `x ↦ ⟪x, A.adjoint v + b⟫ - f x`. -/
theorem DualProximalGradient.mem_primalYStep_iff
    (σ : PosReal) (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (b : E)
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) (y v : V) (L : PosReal) :
    y ∈ dual_based_proximal_gradient_dual_step
      (fun z : V ↦ (conjugate_function_primal g) (-z))
      (fun w ↦ ∇ (fun z : V ↦ (((conjugate_function_primal f) (A.adjoint z + b)).toReal)) w)
      L
      v ↔
      y ∈ dual_proximal_gradient_primal_y_step
        g
        A
        (∇ (fun x : E ↦ (((conjugate_function_primal f) x).toReal)) (A.adjoint v + b))
        v
        L := by
  rw [mem_dual_proximal_gradient_primal_y_step_iff]
  exact DualProximalGradient.mem_shiftedDualStep_iff
    σ f g A b hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex y v L

/-- The shifted dual proximal-gradient update belongs to the named primal `y`-step exactly
when it uses the conjugate-gradient primal point, for proper closed functions with strongly
convex `f`, convex `g`, and positive stepsize parameter `L`. -/
alias dual_based_proximal_gradient_dual_step_iff_mem_dual_proximal_gradient_primal_y_step := DualProximalGradient.mem_primalYStep_iff

/-- The admissible primal points in step (a) of the dual proximal-gradient method: `x` belongs to
this set exactly when it maximizes the affine-minus-`f` objective
`x' ↦ ⟪x', Aᵀ y⟫ - f(x')` over the whole primal space. -/
def dual_proximal_gradient_primal_x_argmax
    (f : E → EReal) (A : E →ₗ[ℝ] V) (y : V) : Set E :=
  {x | IsMaxOn (fun x' : E ↦ (((inner ℝ x' (A.adjoint y) : ℝ) : EReal) - f x')) Set.univ x}

-- Proof sketch: unfold `dual_proximal_gradient_primal_x_argmax`; membership is definitionally the
-- `IsMaxOn` argmax condition for the affine-minus-`f` objective on `Set.univ`.
/-- Membership in `dual_proximal_gradient_primal_x_argmax f A y` means that `x` is an argmax of
`x' ↦ ⟪x', Aᵀ y⟫ - f(x')`. -/
@[simp] theorem mem_dual_proximal_gradient_primal_x_argmax_iff
    {f : E → EReal} {A : E →ₗ[ℝ] V} {y : V} {x : E} :
    x ∈ dual_proximal_gradient_primal_x_argmax f A y ↔
      IsMaxOn (fun x' : E ↦ (((inner ℝ x' (A.adjoint y) : ℝ) : EReal) - f x')) Set.univ x :=
  Iff.rfl

/-- Given an initialization `y⁰ = y0` and an admissible constant stepsize
parameter `L`, a pair of sequences `(x^k, y^k)` follows the dual proximal-gradient method in
primal representation when every iterate satisfies step (a)
`x^k ∈ argmax_x {⟪x, Aᵀ y^k⟫ - f(x)}` and step (b)
`y^(k+1) = y^k - (1 / L) A x^k + (1 / L) prox_{L g}(A x^k - L y^k)`, recorded here through the
canonical set-valued owners for the argmax and proximal update. -/
structure is_dual_proximal_gradient_primal_trajectory
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)
    {σ : PosReal}
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (y0 : V) (x : ℕ → E) (y : ℕ → V) : Prop where
  /-- The dual sequence starts from the prescribed initialization `y⁰ = y0`. -/
  zero :
    y 0 = y0
  /-- At each iteration `k`, the primal point lies in the argmax set. -/
  primal_step (k : ℕ) :
    x k ∈ dual_proximal_gradient_primal_x_argmax f A (y k)
  /-- At each iteration `k`, the next dual point lies in the corresponding affine proximal
  update set. -/
  dual_step (k : ℕ) :
    y (k + 1) ∈ dual_proximal_gradient_primal_y_step g A (x k) (y k) L

namespace is_dual_proximal_gradient_primal_trajectory

/-- The `k`th primal iterate of an initialized trajectory, equipped with its membership in the
adjoint-objective argmax set at the current dual iterate. -/
def primalIterate
    {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {y0 : V} {x : ℕ → E} {y : ℕ → V}
    (h : is_dual_proximal_gradient_primal_trajectory f g A L y0 x y) (k : ℕ) :
    dual_proximal_gradient_primal_x_argmax f A (y k) :=
  ⟨x k, h.primal_step k⟩

/-- The underlying value of the argmax-valued primal iterate is the original sequence value. -/
@[simp] theorem primalIterate_val
    {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {y0 : V} {x : ℕ → E} {y : ℕ → V}
    (h : is_dual_proximal_gradient_primal_trajectory f g A L y0 x y) (k : ℕ) :
    (h.primalIterate k).val = x k :=
  rfl

end is_dual_proximal_gradient_primal_trajectory

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner-product space, primal argmax membership for the
duplication map at a block vector is equivalent to primal argmax membership for the identity
map at the sum of its coordinates, for any extended-real-valued function. -/
theorem mem_dual_primal_x_argmax_duplication_iff
    {n : ℕ}
    {f : E → EReal} {x : E} {v : Fin n → E} :
    x ∈
        dual_proximal_gradient_primal_x_argmax
          f
          (dual_block_duplication E n).toLinearMap
          (WithLp.toLp 2 v) ↔
      x ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id (∑ i : Fin n, v i) := by
  rw [mem_dual_proximal_gradient_primal_x_argmax_iff,
    mem_dual_proximal_gradient_primal_x_argmax_iff]
  have hadj := by
    simpa using
      dual_block_duplication_linear_adjoint_apply (E := E) (p := n) (WithLp.toLp 2 v)
  constructor <;> intro hx <;> simpa [dual_block_duplication, hadj] using hx

end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

/-- For a dual proximal-gradient problem, a primal argmax point gives the bidual evaluation
subgradient of the conjugate at the Riesz image of A.adjoint yBar. -/
lemma evalMemConjugateSubdifferential_of_memDualPrimalArgmax
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {yBar : V} {xBar : E}
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    Module.Dual.eval ℝ E xBar ∈
      subdifferential
        (conjugate_function f)
        (InnerProductSpace.toDualMap ℝ E (A.adjoint yBar)) := by
  have hf_convex : is_convex_function f :=
    (is_convex_function_iff_convexOn_toReal (fun x _ ↦ h_problem.ne_bot x)).2
      (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
  apply (eval_mem_subdifferential_conjugate_iff_isMaxOn_affine_minus
    f h_problem.toIsProperExtendedRealFunction h_problem.f_closed hf_convex
    (toDualMap ℝ E (A.adjoint yBar)) xBar).2
  simpa [mem_dual_proximal_gradient_primal_x_argmax_iff,
    InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hxBar

/-- A bidual evaluation subgradient of the conjugate at the Riesz image of A.adjoint yBar
identifies its primal point with the gradient of the real part of the primal conjugate there. -/
lemma conjugateSubgradientEval_eqGradientPoint
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {yBar : V} {xBar : E}
    (hx :
      Module.Dual.eval ℝ E xBar ∈
        subdifferential (conjugate_function f) (InnerProductSpace.toDualMap ℝ E (A.adjoint yBar))) :
    xBar = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (A.adjoint yBar) := by
  have hf_convex : is_convex_function f :=
    (is_convex_function_iff_convexOn_toReal (fun x _ ↦ h_problem.ne_bot x)).2
      (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
  have hfinite : ∀ z : E,
      conjugate_function_primal f z ≠ ⊥ ∧ conjugate_function_primal f z < ⊤ := by
    intro z
    simpa using dual_based_proximal_gradient_dual_F_primal_finite_valued
      σ f (LinearMap.id : E →ₗ[ℝ] E)
      h_problem.toIsProperExtendedRealFunction h_problem.f_closed h_problem.f_strongly_convex z
  have hdomain : effective_domain (conjugate_function_primal f) = Set.univ := by
    ext z
    simp [mem_effective_domain, (hfinite z).2]
  have hconvex : ConvexOn ℝ Set.univ (fun z : E ↦ (conjugate_function_primal f z).toReal) := by
    rw [← hdomain]
    exact (is_convex_function_iff_convexOn_toReal (fun z _ ↦ (hfinite z).1)).1
      (conjugate_function_closed_and_convex f).2
  have hdiff := (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
    σ f h_problem.toIsProperExtendedRealFunction h_problem.f_closed h_problem.f_strongly_convex).1
    (A.adjoint yBar) (by simp)
  have hmem := (conjugate_function_primal.eval_mem_iff_euclideanSubdifferentialAt
    h_problem.toIsProperExtendedRealFunction h_problem.f_closed hf_convex hfinite).1 hx
  rw [euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt hconvex hdiff,
    Set.mem_singleton_iff] at hmem
  exact hmem

/-- Every primal argmax point at yBar equals the gradient of the real part of the primal
conjugate at A.adjoint yBar in a dual proximal-gradient problem. -/
lemma dualPrimalArgmax_eqConjugateGradient
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {yBar : V} {xBar : E}
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    xBar = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (A.adjoint yBar) := by
  exact
    conjugateSubgradientEval_eqGradientPoint
      (f := f)
      (g := g)
      (A := A)
      h_problem
      (evalMemConjugateSubdifferential_of_memDualPrimalArgmax
        (f := f)
        (g := g)
        (A := A)
        h_problem
        hxBar)

/-- The primal conjugate of g scaled by the reciprocal of the positive parameter L. -/
def scaledDualConjugate (L : PosReal) : V → EReal :=
  (((1 / L : PosReal) : EReal) • conjugate_function_primal g)

/-- The primal conjugate of g evaluated at the negated argument and scaled by 1 / L. -/
def scaledNegatedDualConjugate (L : PosReal) : V → EReal :=
  (((1 / L : PosReal) : EReal) • fun z : V ↦ conjugate_function_primal g (-z))

/-- The zero-shift dual proximal-gradient update is equivalent to the primal y-step using
the conjugate gradient at A.adjoint v, with the same positive parameter L. -/
lemma dualBasedDualStep_iff_memDualPrimalYStepZeroShift
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yNext v : V) (L : PosReal) :
    yNext ∈ dual_based_proximal_gradient_dual_step
          (fun z : V ↦ conjugate_function_primal g (-z))
          (fun w ↦ ∇ (fun z : V ↦ ((conjugate_function_primal f (A.adjoint z)).toReal)) w)
          L
          v ↔
    yNext ∈ dual_proximal_gradient_primal_y_step
        g
        A
        (∇ (fun x : E ↦ ((conjugate_function_primal f x).toReal)) (A.adjoint v))
        v
        L := by
  simpa only [add_zero] using DualProximalGradient.mem_primalYStep_iff
    σ f g A 0 h_problem.toIsProperExtendedRealFunction h_problem.f_closed h_problem.f_strongly_convex
    h_problem.g_proper h_problem.g_closed h_problem.g_convex yNext v L

/-- The dual coordinates of a primal-representation proximal-gradient trajectory form
a dual trajectory for the Riesz pullbacks of the two split dual terms, with the same
initial point and stepsize parameter. -/
theorem is_dual_proximal_gradient_primal_trajectory.toDualTrajectory
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {y0 : V} {x : ℕ → E} {y : ℕ → V}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (htraj : is_dual_proximal_gradient_primal_trajectory f g A L y0 x y) :
    is_dual_based_proximal_gradient_dual_trajectory
      (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) L y y0 := by
  let Fexp : V → EReal := fun z ↦ conjugate_function_primal f (A.adjoint z)
  let Gexp : V → EReal := fun z ↦ conjugate_function_primal g (-z)
  have hF_eq :
      (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) = Fexp := by
    funext z
    exact dual_based_proximal_gradient_dual_F_primal_apply f A z
  have hG_eq :
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) = Gexp := by
    funext z
    exact dual_based_proximal_gradient_dual_G_primal_apply g z
  have hFexp_eff_univ : effective_domain Fexp = Set.univ := by
    ext z
    constructor
    · intro _
      simp
    · intro _
      exact
        mem_effective_domain.mpr
          (by
            simpa [Fexp] using
              (dual_based_proximal_gradient_dual_F_primal_finite_valued
                (σ := σ)
                (f := f)
                (A := A)
                h_problem.toIsProperExtendedRealFunction
                h_problem.f_closed
                h_problem.f_strongly_convex
                z).2)
  refine
    { zero_eq := htraj.zero
      trajectory := ?_ }
  intro k
  constructor
  · -- The dual smooth term is finite everywhere, so the interior-domain condition is automatic.
    have hyk_int : y k ∈ interior (effective_domain Fexp) := by
      rw [hFexp_eff_univ]
      simp
    rw [hF_eq]
    exact hyk_int
  · have hxk_eq :
        x k = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (A.adjoint (y k)) := by
      exact
        dualPrimalArgmax_eqConjugateGradient
          (f := f)
          (g := g)
          (A := A)
          h_problem
          (htraj.primal_step k)
    have hy_step :
        y (k + 1) ∈
          dual_proximal_gradient_primal_y_step
            g
            A
            (∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (A.adjoint (y k)))
            (y k)
            (L : PosReal) := by
      simpa [hxk_eq] using htraj.dual_step k
    have hy_dual :
        y (k + 1) ∈
          dual_based_proximal_gradient_dual_step
            (fun z : V ↦ conjugate_function_primal g (-z))
            (fun w ↦ ∇ (fun z : V ↦ ((conjugate_function_primal f (A.adjoint z)).toReal)) w)
            (L : PosReal)
            (y k) := by
      exact
        (dualBasedDualStep_iff_memDualPrimalYStepZeroShift
          (f := f)
          (g := g)
          (A := A)
          h_problem
          (y (k + 1))
          (y k)
          (L : PosReal)).2 hy_step
    have hy_prox :
        y (k + 1) ∈ proximal_gradient_step Fexp Gexp (y k) (L : PosReal) := by
      have hy_dual_exp :
          y (k + 1) ∈
            dual_based_proximal_gradient_dual_step
              Gexp
              (fun w ↦ ∇ (fun z : V ↦ (Fexp z).toReal) w)
              (L : PosReal)
              (y k) := by
        simpa [Fexp, Gexp] using hy_dual
      rw [dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step
        Fexp
        Gexp
        (L : PosReal)
        (y k)] at hy_dual_exp
      exact hy_dual_exp
    rw [hF_eq, hG_eq]
    exact hy_prox

end
