/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.Analysis.InnerProductSpace.Quadratic

/-! # Quadratic shift convexity and first-order upper models -/
public section
open Set InnerProductSpace

/-- Convexity of the quadratic minus the objective is exactly its first-order upper model.
The constant is any real number and completeness is unnecessary. -/
theorem convexOn_quadratic_sub_iff_fderiv_upper_model
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} {L : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    ConvexOn ℝ s (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) ↔
      ∀ x ∈ s, ∀ y ∈ s,
        f y ≤ f x + fderiv ℝ f x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  have hd (x : E) (hx : x ∈ s) :
      HasFDerivAt (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x)
        ((L / 2) • (2 • innerSL ℝ x) - fderiv ℝ f x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (L / 2)).sub (hf x hx).hasFDerivAt
  rw [convexOn_iff_forall_fderiv_support hs hd]
  apply forall₂_congr
  intro x hx
  apply forall₂_congr
  intro y hy
  have hn := norm_sub_sq_real y x
  have hi : inner ℝ x (y - x) = inner ℝ y x - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm x y, real_inner_self_eq_norm_sq]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, two_smul]
  rw [hn, hi]
  constructor <;> intro h <;> nlinarith


@[expose] public section

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic Jensen lower bound controls the value at a convex combination by the
weighted endpoint values minus `L / 2 * t * (1 - t) * ‖x - y‖²`. -/
def convex_combination_quadratic_lower_bound (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
    f (t • x + (1 - t) • y) ≥
      t * f x + (1 - t) * f y -
        ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)

/-- A convex-combination quadratic lower-bound hypothesis may be applied directly to its point,
weight, and interval-membership data. -/
theorem convex_combination_quadratic_lower_bound.apply {f : E → ℝ} {L : NNReal}
    (h : convex_combination_quadratic_lower_bound f L) (x y : E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≥
      t * f x + (1 - t) * f y -
        ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) :=
  (by
    simpa [convex_combination_quadratic_lower_bound] using h :
      ∀ x y : E, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≥
          t * f x + (1 - t) * f y -
            ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) x y t ht

/-- Unfolding `convex_combination_quadratic_lower_bound` gives exactly the displayed
convex-combination inequality. -/
@[simp] theorem convex_combination_quadratic_lower_bound_iff {f : E → ℝ} {L : NNReal} :
    convex_combination_quadratic_lower_bound f L ↔
      ∀ x y : E, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≥
          t * f x + (1 - t) * f y -
            ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) := by
  simp [convex_combination_quadratic_lower_bound]

/-- The quadratic Jensen lower bound implies convexity of the shifted objective
`z ↦ ((L : ℝ) / 2) * ‖z‖² - f z`. -/
lemma quadraticPotentialSub_convexOn_of_convexCombinationLowerBound
    {f : E → ℝ} {L : NNReal} :
    convex_combination_quadratic_lower_bound f L →
      ConvexOn ℝ Set.univ (fun z : E ↦ ((L : ℝ) / 2) * ‖z‖ ^ (2 : ℕ) - f z) := by
  intro hcombo
  refine ⟨by simpa using (convex_univ : Convex ℝ (Set.univ : Set E)), ?_⟩
  intro x _ y _ a b ha hb hab
  have hb_eq : b = 1 - a := by
    linarith
  rw [hb_eq]
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact ha
    · linarith
  have hcombo' := convex_combination_quadratic_lower_bound.apply hcombo x y ha_mem
  have hquad := congrArg (fun z : ℝ ↦ ((L : ℝ) / 2) * z)
    (InnerProductSpace.norm_sq_affine_combination x y a)
  have hfinal :
      ((L : ℝ) / 2) * ‖a • x + (1 - a) • y‖ ^ (2 : ℕ) -
          f (a • x + (1 - a) • y) ≤
        a * ((((L : ℝ) / 2) * ‖x‖ ^ (2 : ℕ)) - f x) +
          (1 - a) * ((((L : ℝ) / 2) * ‖y‖ ^ (2 : ℕ)) - f y) := by
    linarith only [hcombo', hquad]
  simpa [sub_eq_add_neg, smul_eq_mul, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm]
    using hfinal

section

variable [CompleteSpace E]

/-- A global quadratic upper model bounds the function by its first-order gradient model
plus `L / 2` times the squared distance between the two points. -/
def quadratic_upper_model (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E,
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ)

/-- A quadratic upper-model hypothesis may be applied directly to a pair of points. -/
theorem quadratic_upper_model.apply {f : E → ℝ} {L : NNReal}
    (h : quadratic_upper_model f L) (x y : E) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) :=
  (by
    simpa [quadratic_upper_model] using h : ∀ x y : E,
      f y ≤ f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ)) x y

/-- Unfolding `quadratic_upper_model` gives exactly the displayed upper-model inequality. -/
@[simp] theorem quadratic_upper_model_iff {f : E → ℝ} {L : NNReal} :
    quadratic_upper_model f L ↔
      ∀ x y : E,
        f y ≤
          f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  simp [quadratic_upper_model]

/-- The quadratic upper model implies the quadratic Jensen lower bound by applying
the model at the convex combination and averaging the two endpoint inequalities. -/
lemma convexCombinationLowerBound_of_quadraticUpperModel
    {f : E → ℝ} {L : NNReal} :
    quadratic_upper_model f L → convex_combination_quadratic_lower_bound f L := by
  intro hupper x y t ht
  rcases ht with ⟨ht0, ht1⟩
  let xt : E := t • x + (1 - t) • y
  have hxt : xt = t • x + (1 - t) • y := rfl
  -- Apply the upper model at the chord point against both endpoints.
  have hx := quadratic_upper_model.apply hupper xt x
  have hy := quadratic_upper_model.apply hupper xt y
  have hx' := mul_le_mul_of_nonneg_left hx ht0
  have hy' := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht1)
  have hsum := add_le_add hx' hy'
  have hxdecomp : x = t • x + (1 - t) • x := by
    calc
      x = (1 : ℝ) • x := by rw [one_smul]
      _ = (t + (1 - t)) • x := by congr 1; ring
      _ = t • x + (1 - t) • x := by rw [add_smul]
  have hydecomp : y = t • y + (1 - t) • y := by
    calc
      y = (1 : ℝ) • y := by rw [one_smul]
      _ = (t + (1 - t)) • y := by congr 1; ring
      _ = t • y + (1 - t) • y := by rw [add_smul]
  have hxsub : x - xt = (1 - t) • (x - y) := by
    rw [hxt]
    calc
      x - (t • x + (1 - t) • y) = (x - t • x) - (1 - t) • y := by
        abel_nf
      _ = (1 - t) • x - (1 - t) • y := by
        have hxminus : x - t • x = (1 - t) • x := by
          have hxminus' : x - t • x = (t • x + (1 - t) • x) - t • x := by
            exact congrArg (fun z : E => z - t • x) hxdecomp
          rw [hxminus']
          abel_nf
        rw [hxminus]
      _ = (1 - t) • (x - y) := by rw [← smul_sub]
  have hysub : y - xt = (-t) • (x - y) := by
    rw [hxt]
    calc
      y - (t • x + (1 - t) • y) = (y - (1 - t) • y) - t • x := by
        abel_nf
      _ = t • y - t • x := by
        have hycancel : y - (1 - t) • y = t • y := by
          have hycancel' : y - (1 - t) • y = (t • y + (1 - t) • y) - (1 - t) • y := by
            exact congrArg (fun z : E => z - (1 - t) • y) hydecomp
          rw [hycancel']
          abel_nf
        rw [hycancel]
      _ = -(t • x - t • y) := by
        simpa [sub_eq_add_neg] using (neg_sub (t • x) (t • y)).symm
      _ = -(t • (x - y)) := by rw [smul_sub]
      _ = (-t) • (x - y) := by
        simpa using (neg_smul t (x - y)).symm
  have hxtx : xt - x = -((1 - t) • (x - y)) := by
    calc
      xt - x = -(x - xt) := by abel_nf
      _ = -((1 - t) • (x - y)) := by rw [hxsub]
  have hxty : xt - y = t • (x - y) := by
    calc
      xt - y = -(y - xt) := by abel_nf
      _ = -((-t) • (x - y)) := by rw [hysub]
      _ = t • (x - y) := by simp
  have hlin :
      t * inner ℝ (∇ f xt) (x - xt) + (1 - t) * inner ℝ (∇ f xt) (y - xt) = 0 := by
    -- The weighted linear corrections cancel because the chord point is `t x + (1 - t) y`.
    rw [hxsub, hysub, inner_smul_right, inner_smul_right]
    ring
  have hquad :
      t * (((L : ℝ) / 2) * ‖xt - x‖ ^ (2 : ℕ)) +
        (1 - t) * (((L : ℝ) / 2) * ‖xt - y‖ ^ (2 : ℕ)) =
          ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) := by
    -- Both quadratic remainders reduce to the same `‖x - y‖²` term with complementary weights.
    rw [hxtx, hxty, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
      Real.norm_of_nonneg ht0]
    ring_nf
  -- Normalize the weighted sum into the displayed convex-combination inequality.
  ring_nf at hsum
  ring_nf
  linarith [hsum, hlin, hquad]

/-- For a differentiable function, convexity of the shifted objective obtained from
the quadratic Jensen lower bound yields the gradient upper model. -/
lemma quadraticUpperModel_of_convexCombinationLowerBound
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    {L : NNReal} :
    convex_combination_quadratic_lower_bound f L → quadratic_upper_model f L := by
  intro hcombo x y
  have hmodel := (convexOn_quadratic_sub_iff_fderiv_upper_model
    (L := (L : ℝ)) convex_univ (fun z _ ↦ hf_diff z)).mp
      (quadraticPotentialSub_convexOn_of_convexCombinationLowerBound hcombo)
  simpa only [(hf_diff x).hasGradientAt.fderiv_apply, norm_sub_rev y x] using
    hmodel x (mem_univ x) y (mem_univ y)

end
