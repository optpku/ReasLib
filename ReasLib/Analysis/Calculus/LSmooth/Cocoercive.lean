/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.QuadraticUpperModel
public import ReasLib.Analysis.InnerProductSpace.Cocoercive
public import ReasLib.Analysis.InnerProductSpace.QuadraticUpperModel
public import ReasLib.Data.Real.Positive
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.MetricSpace.ProperSpace
import ReasLib.Analysis.Calculus.Gradient.Optimality

/-!
# Smoothness and cocoercivity of convex gradients

For a differentiable convex function on a real Hilbert space and `L > 0`,
global `L`-smoothness is equivalent to `1 / L`-cocoercivity of the gradient,
a quadratic upper model, and a first-order gap bound in terms of the
squared gradient difference. Convexity of the difference between the
quadratic `x ↦ (L / 2) * ‖x‖²` and the objective gives another
characterization. The module also treats the zero-smoothness case, in
which the function is affine.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace

/-- For a differentiable convex function on the whole space, a convex quadratic shift
is equivalent to cocoercivity of its gradient. -/
theorem convexOn_quadratic_sub_iff_gradient_cocoercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hc : ConvexOn ℝ univ f) (hL : 0 < L) :
    ConvexOn ℝ univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) ↔
      ∀ x y : E, 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y) := by
  constructor
  · intro hshift
    have hu := (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ
      (fun x _ ↦ hf x)).mp hshift
    have hgap (a b : E) : 1 / (2 * L) * ‖gradient f b - gradient f a‖ ^ 2 ≤
        f b - f a - inner ℝ (gradient f a) (b - a) := by
      let F := fun z : E ↦ f z - inner ℝ (gradient f a) z
      let G := fun z : E ↦ gradient f z - gradient f a
      have hmodel (z w : E) :
          F w ≤ F z + inner ℝ (G z) (w - z) + L / 2 * ‖w - z‖ ^ 2 := by
        have h := hu z (mem_univ z) w (mem_univ w)
        rw [(hf z).hasGradientAt.hasFDerivAt.fderiv] at h
        simp only [toDual_apply_apply] at h
        dsimp [F, G]
        simp only [inner_sub_left, inner_sub_right]
        simp only [inner_sub_right] at h
        linarith
      have hmin : IsMinOn F univ a := by
        intro z _
        have h := hc.firstOrder_of_hasFDerivAt (hf a).hasGradientAt.hasFDerivAt
          (mem_univ a) (mem_univ z)
        simp only [toDual_apply_apply, inner_sub_right] at h
        dsimp [F]
        linarith
      have h := inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model hL hmodel hmin b
      dsimp [F, G] at h
      rw [inner_sub_right]
      linarith
    intro x y
    have hxy := hgap x y
    have hyx := hgap y x
    rw [norm_sub_rev] at hxy
    have hneg : inner ℝ (gradient f x) (y - x) =
        -inner ℝ (gradient f x) (x - y) := by rw [← neg_sub x y, inner_neg_right]
    calc
      _ = 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 +
          1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 := by ring
      _ ≤ (f y - f x - inner ℝ (gradient f x) (y - x)) +
          (f x - f y - inner ℝ (gradient f y) (x - y)) := add_le_add hxy hyx
      _ = _ := by rw [hneg, inner_sub_left]; ring
  · intro hco
    let Lc : NNReal := ⟨L, hL.le⟩
    have hpos : 0 < Lc := hL
    have hlip : LipschitzOnWith Lc (gradient f) univ :=
      lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner hpos (fun x _ y _ ↦ hco x y)
    have hsmooth : is_l_smooth_on f univ Lc :=
      is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr ⟨fun x _ ↦ hf x, hlip⟩
    apply (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ (fun x _ ↦ hf x)).mpr
    intro x _ y _
    exact hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)

/-- A convex function is smooth exactly when it is differentiable and its gradient is cocoercive.
Differentiability remains explicit because the canonical gradient otherwise defaults to zero. -/
theorem is_l_smooth_on_univ_iff_gradient_cocoercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal} (hc : ConvexOn ℝ univ f) (hL : 0 < L) :
    is_l_smooth_on f univ L ↔ Differentiable ℝ f ∧
      ∀ x y : E, 1 / (L : ℝ) * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y) := by
  constructor
  · intro hsmooth
    have hd : Differentiable ℝ f := fun x ↦ hsmooth.1 x (mem_univ x)
    refine ⟨hd, (convexOn_quadratic_sub_iff_gradient_cocoercive hd hc hL).mp ?_⟩
    apply (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ
      (fun x _ ↦ hd x)).mpr
    intro x _ y _
    exact hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)
  · rintro ⟨hd, hco⟩
    apply is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
    exact ⟨fun x _ ↦ hd x,
      lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner hL (fun x _ y _ ↦ hco x y)⟩


open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A gradient quadratic lower bound controls the first-order objective gap by
`1 / (2 * L)` times the squared difference of the gradients. -/
def gradient_quadratic_lower_bound (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E,
    f y ≥
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)

/-- A gradient quadratic lower-bound hypothesis may be applied directly to a pair of points. -/
theorem gradient_quadratic_lower_bound.apply {f : E → ℝ} {L : NNReal}
    (h : gradient_quadratic_lower_bound f L) (x y : E) :
    f y ≥
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) :=
  (by
    simpa [gradient_quadratic_lower_bound] using h : ∀ x y : E,
      f y ≥
        f x + inner ℝ (∇ f x) (y - x) +
          (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)) x y

/-- Unfolding `gradient_quadratic_lower_bound` gives exactly the displayed lower-bound
inequality. -/
@[simp] theorem gradient_quadratic_lower_bound_iff {f : E → ℝ} {L : NNReal} :
    gradient_quadratic_lower_bound f L ↔
      ∀ x y : E,
        f y ≥
          f x + inner ℝ (∇ f x) (y - x) +
            (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
  simp [gradient_quadratic_lower_bound]

/-- The gradient pairing with the displacement is bounded below by
`1 / L` times the squared norm of the gradient difference. -/
def gradient_cocoercive (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E,
    inner ℝ (∇ f x - ∇ f y) (x - y) ≥
      (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)

/-- A gradient cocoercivity hypothesis may be applied directly to a pair of points. -/
theorem gradient_cocoercive.apply {f : E → ℝ} {L : NNReal}
    (h : gradient_cocoercive f L) (x y : E) :
    inner ℝ (∇ f x - ∇ f y) (x - y) ≥
      (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) :=
  (by
    simpa [gradient_cocoercive] using h : ∀ x y : E,
      inner ℝ (∇ f x - ∇ f y) (x - y) ≥
        (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)) x y

/-- Unfolding `gradient_cocoercive` gives exactly the displayed cocoercivity inequality. -/
@[simp] theorem gradient_cocoercive_iff {f : E → ℝ} {L : NNReal} :
    gradient_cocoercive f L ↔
      ∀ x y : E,
        inner ℝ (∇ f x - ∇ f y) (x - y) ≥
          (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
  simp [gradient_cocoercive]

/-- For a convex differentiable function and positive `L`, a quadratic upper model
implies the lower bound by squared gradient differences. -/
lemma gradientQuadraticLowerBound_of_quadraticUpperModel
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    quadratic_upper_model f L → gradient_quadratic_lower_bound f L := by
  intro hupper a b
  let F := fun z : E ↦ f z - inner ℝ (∇ f a) z
  let G := fun z : E ↦ ∇ f z - ∇ f a
  have hmodel (z w : E) :
      F w ≤ F z + inner ℝ (G z) (w - z) + ((L : ℝ) / 2) * ‖w - z‖ ^ 2 := by
    have h := hupper.apply z w
    rw [norm_sub_rev z w] at h
    dsimp [F, G]
    simp only [inner_sub_left, inner_sub_right] at h ⊢
    linarith
  have hmin : IsMinOn F univ a := by
    intro z _
    have h := hf_convex.firstOrder_of_hasFDerivAt (hf_diff a).hasGradientAt.hasFDerivAt
      (mem_univ a) (mem_univ z)
    simp only [toDual_apply_apply, inner_sub_right] at h
    dsimp [F]
    linarith
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hL
  have hgap := inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model hLreal hmodel hmin b
  dsimp [F, G] at hgap
  rw [norm_sub_rev (∇ f b) (∇ f a)] at hgap
  rw [inner_sub_right]
  linarith

/-- Adding the two directional gradient quadratic lower bounds gives gradient cocoercivity. -/
lemma gradientCocoercive_of_gradientQuadraticLowerBound
    {f : E → ℝ} {L : NNReal} :
    gradient_quadratic_lower_bound f L → gradient_cocoercive f L := by
  intro hquad x y
  -- Add the lower bounds at `(x, y)` and `(y, x)` after normalizing the symmetric terms.
  have hxy := gradient_quadratic_lower_bound.apply hquad x y
  have hyx :
      f x ≥
        f y + inner ℝ (∇ f y) (x - y) +
          (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
    simpa [norm_sub_rev] using gradient_quadratic_lower_bound.apply hquad y x
  have hlinear :
      inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y) =
        -inner ℝ (∇ f x - ∇ f y) (x - y) := by
    calc
      inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y)
          = -inner ℝ (∇ f x) (x - y) + inner ℝ (∇ f y) (x - y) := by
              rw [show y - x = -(x - y) by abel_nf, inner_neg_right]
      _ = -(inner ℝ (∇ f x) (x - y) - inner ℝ (∇ f y) (x - y)) := by
            ring
      _ = -inner ℝ (∇ f x - ∇ f y) (x - y) := by
            rw [← inner_sub_left]
  let a : ℝ := (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)
  have hxy' : 0 ≤ f y - f x - inner ℝ (∇ f x) (y - x) - a := by
    dsimp [a]
    linarith
  have hyx' : 0 ≤ f x - f y - inner ℝ (∇ f y) (x - y) - a := by
    dsimp [a]
    linarith
  have hsum :
      inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y) +
        (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) ≤ 0 := by
    have hsum0 := add_nonneg hxy' hyx'
    dsimp [a] at hsum0
    ring_nf at hsum0
    have hsum' :
        inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y) +
          ((L : ℝ)⁻¹) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) ≤ 0 := by
      linarith
    simpa [one_div] using hsum'
  rw [hlinear] at hsum
  nlinarith

namespace ReasLib.Analysis.Calculus

variable {L : NNReal} {f : E → ℝ}

/-- An everywhere differentiable function with an `L`-Lipschitz gradient lies below its
first-order Taylor model plus `L / 2` times the squared displacement. -/
private theorem upper_tangent_quadratic_of_hasGradientAt_lipschitz
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (x y : E) :
    f y ≤ f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  have hfC1 := contDiff_one_of_hasGradientAt_lipschitz hgrad hgrad_lipschitz
  have hsmooth : is_l_smooth_on f univ L :=
    is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun z _ ↦ hfC1.differentiable_one z, hgrad_lipschitz.lipschitzOnWith⟩
  simpa only [norm_sub_rev x y] using is_l_smooth_on_univ_descent_lemma hsmooth x y

/-- For a convex function with an everywhere witnessed gradient and positive Lipschitz
constant `L`, the first-order objective gap bounds the squared gradient difference
from below with coefficient `1 / (2 * L)`. -/
private theorem gradient_quadratic_lower_bound_of_convex_hasGradientAt_lipschitz
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (hL : 0 < L)
    (x y : E) :
    f y + inner ℝ (∇ f y) (x - y) +
        (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) ≤
      f x := by
  let F := fun z : E ↦ f z - inner ℝ (∇ f y) z
  let G := fun z : E ↦ ∇ f z - ∇ f y
  have hmodel (z w : E) :
      F w ≤ F z + inner ℝ (G z) (w - z) + ((L : ℝ) / 2) * ‖w - z‖ ^ 2 := by
    have h := upper_tangent_quadratic_of_hasGradientAt_lipschitz hgrad hgrad_lipschitz z w
    dsimp [F, G]
    simp only [inner_sub_left, inner_sub_right] at h ⊢
    linarith
  have hmin : IsMinOn F univ y := by
    intro z _
    have h := hconv.firstOrder_of_hasFDerivAt (hgrad y).hasFDerivAt
      (mem_univ y) (mem_univ z)
    simp only [toDual_apply_apply, inner_sub_right] at h
    dsimp [F]
    linarith
  have hLreal : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hgap := inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model hLreal hmodel hmin x
  dsimp [F, G] at hgap
  rw [inner_sub_right]
  linarith

end ReasLib.Analysis.Calculus

/-- For a convex function on a real Hilbert space with an everywhere witnessed,
`L`-Lipschitz gradient, the gradient paired with the displacement from a global
minimizer bounds the squared gradient norm from below with coefficient `1 / L`.
When `L = 0`, the gradient is constant and vanishes by stationarity at the minimizer. -/
theorem ConvexOn.inv_mul_gradient_norm_sq_le_inner_of_isMinOn
    {L : NNReal} {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    {xStar : E} (hxStar : IsMinOn f Set.univ xStar)
    (x : E) :
    (1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ) ≤ inner ℝ (∇ f x) (x - xStar) := by
  have hgrad0 : ∇ f xStar = 0 := hxStar.gradient_eq_zero
  by_cases hL : 0 < L
  · have hquad : gradient_quadratic_lower_bound f L := by
      intro a b
      rw [norm_sub_rev (∇ f a) (∇ f b)]
      exact ReasLib.Analysis.Calculus.gradient_quadratic_lower_bound_of_convex_hasGradientAt_lipschitz
        hconv hgrad hgrad_lipschitz hL b a
    simpa only [hgrad0, sub_zero] using
      (gradientCocoercive_of_gradientQuadraticLowerBound hquad).apply x xStar
  · have hL0 : L = 0 := le_antisymm (le_of_not_gt hL) bot_le
    have hgrad_eq : ∇ f x = ∇ f xStar := by
      have hdist := hgrad_lipschitz.dist_le_mul x xStar
      have hdist0 : dist (∇ f x) (∇ f xStar) = 0 := by
        apply le_antisymm
        · simpa [hL0] using hdist
        · exact dist_nonneg
      exact eq_of_dist_eq_zero hdist0
    simp [hL0, hgrad_eq, hgrad0]

/-- For a differentiable function and positive `L`, gradient cocoercivity implies
global `L`-smoothness through the gradient Lipschitz estimate. -/
lemma lSmooth_of_gradientCocoercive
    {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    gradient_cocoercive f L → is_l_smooth_on f Set.univ L := by
  intro hcoco
  exact is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
    ⟨fun x _ ↦ hf_diff x,
      lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner hL (fun x _ y _ ↦ hcoco.apply x y)⟩

/-- For a convex differentiable function and positive `L`, global `L`-smoothness,
a quadratic upper model, a gradient quadratic lower bound, `1 / L`-cocoercivity of the
gradient, and a quadratic Jensen lower bound are equivalent. Differentiability
ensures that the gradient agrees everywhere with the derivative. -/
theorem convex_l_smooth_tfae
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (L : NNReal) (hL : 0 < L) :
    List.TFAE
      [is_l_smooth_on f Set.univ L,
        quadratic_upper_model f L,
        gradient_quadratic_lower_bound f L,
        gradient_cocoercive f L,
        convex_combination_quadratic_lower_bound f L] := by
  tfae_have 1 → 2 := by
    intro hsmooth
    exact is_l_smooth_on_univ_descent_lemma hsmooth
  tfae_have 2 → 3 := by
    intro hupper
    exact gradientQuadraticLowerBound_of_quadraticUpperModel hf_convex hf_diff hL hupper
  tfae_have 3 → 4 := by
    intro hquad
    exact gradientCocoercive_of_gradientQuadraticLowerBound hquad
  tfae_have 4 → 1 := by
    intro hcoco
    exact lSmooth_of_gradientCocoercive hf_diff hL hcoco
  tfae_have 2 → 5 := by
    intro hupper
    exact convexCombinationLowerBound_of_quadraticUpperModel hupper
  tfae_have 5 → 2 := by
    intro hcombo
    exact quadraticUpperModel_of_convexCombinationLowerBound hf_diff hcombo
  tfae_finish

/-- For a convex differentiable function, global `L`-smoothness is
equivalent to the quadratic upper model. -/
theorem convex_l_smooth_iff_quadratic_upper_model
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} :
    is_l_smooth_on f Set.univ L ↔ quadratic_upper_model f L := by
  by_cases hL : 0 < L
  · exact
      List.TFAE.out
        (convex_l_smooth_tfae
          f hf_convex hf_diff L hL)
        1 2
        (by rfl)
        (by rfl)
  · have hL0 : L = 0 := le_antisymm (not_lt.mp hL) (by positivity)
    subst hL0
    constructor
    · intro hf_smooth x y
      simpa using is_l_smooth_on_univ_descent_lemma hf_smooth x y
    · intro hupper
      have hsupport : ∀ x y : E, f y ≥ f x + inner ℝ (∇ f x) (y - x) := by
        intro x y
        simpa only [toDual_apply_apply] using
          hf_convex.firstOrder_of_hasFDerivAt (hf_diff x).hasGradientAt.hasFDerivAt
            (mem_univ x) (mem_univ y)
      have haffine : ∀ x y : E, f y = f x + inner ℝ (∇ f x) (y - x) := by
        intro x y
        refine le_antisymm ?_ (hsupport x y)
        simpa using quadratic_upper_model.apply hupper x y
      have hgrad_eq : ∀ x y : E, ∇ f x = ∇ f y := by
        intro x y
        apply (InnerProductSpace.toDualMap ℝ E).injective
        ext v
        have hxv : f (x + v) = f x + inner ℝ (∇ f x) v := by
          simpa using haffine x (x + v)
        have hyx : f x = f y + inner ℝ (∇ f y) (x - y) := haffine y x
        have hyv :
            f (x + v) = f y + inner ℝ (∇ f y) (x - y) + inner ℝ (∇ f y) v := by
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, inner_add_right] using
            haffine y (x + v)
        have hinner : inner ℝ (∇ f x) v = inner ℝ (∇ f y) v := by
          linarith
        simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hinner
      rw [is_l_smooth_on_iff]
      refine ⟨fun x _ ↦ hf_diff x, ?_⟩
      intro x _ y _
      have hderiv_eq : fderiv ℝ f x = fderiv ℝ f y := by
        rw [(hf_diff x).hasGradientAt.hasFDerivAt.fderiv,
          (hf_diff y).hasGradientAt.hasFDerivAt.fderiv, hgrad_eq x y]
      simp [hderiv_eq]

/-- For a convex differentiable function and positive `L`, global `L`-smoothness is
equivalent to the gradient quadratic lower bound. -/
theorem convex_l_smooth_iff_gradient_quadratic_lower_bound
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    is_l_smooth_on f Set.univ L ↔ gradient_quadratic_lower_bound f L := by
  exact
    List.TFAE.out
      (convex_l_smooth_tfae
        f hf_convex hf_diff L hL)
      1 3
      (by rfl)
      (by rfl)

/-- For a convex differentiable function and positive `L`, global `L`-smoothness is
equivalent to gradient cocoercivity with constant `1 / L`. -/
theorem convex_l_smooth_iff_gradient_cocoercive
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    is_l_smooth_on f Set.univ L ↔ gradient_cocoercive f L := by
  rw [is_l_smooth_on_univ_iff_gradient_cocoercive hf_convex hL]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf_diff, h⟩⟩

/-- For a convex differentiable function and positive `L`, global `L`-smoothness is
equivalent to the convex-combination quadratic lower bound. -/
theorem convex_l_smooth_iff_convex_combination_quadratic_lower_bound
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    is_l_smooth_on f Set.univ L ↔ convex_combination_quadratic_lower_bound f L := by
  exact
    List.TFAE.out
      (convex_l_smooth_tfae
        f hf_convex hf_diff L hL)
      1 5
      (by rfl)
      (by rfl)

/-- A convex globally `L`-smooth function with positive `L` has a
`1 / L`-cocoercive gradient. Global smoothness supplies differentiability. -/
theorem gradient_cocoercive_of_convex_l_smooth
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) {L : NNReal}
    (hf_smooth : is_l_smooth_on f Set.univ L) (hL : 0 < L) :
    gradient_cocoercive f L := by
  exact ((is_l_smooth_on_univ_iff_gradient_cocoercive hf_convex hL).mp hf_smooth).2

end
end

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- On a proper real inner-product space, a convex globally `L`-smooth function has a
`1 / L`-cocoercive gradient for every strictly positive real `L`. -/
theorem gradient_cocoercive_of_convex_l_smooth_posReal
    (L : PosReal) {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L)) :
    gradient_cocoercive f (PosReal.toNNReal L) := by
  have hL : 0 < PosReal.toNNReal L := NNReal.coe_pos.mp (by
    simpa only [PosReal.coe_toNNReal] using PosReal.coe_pos L)
  exact ((is_l_smooth_on_univ_iff_gradient_cocoercive hf_convex hL).mp hf_smooth).2

end


section

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex real-valued function that is globally `0`-smooth is affine, with
continuous linear part and intercept `ω 0`. -/
lemma convexOn_eq_affine_of_is_l_smooth_on_zero
    {ω : E → ℝ}
    (hω_convex : ConvexOn ℝ Set.univ ω)
    (hω_smooth : is_l_smooth_on ω Set.univ 0) :
    ∃ b : E →L[ℝ] ℝ, ∀ x, ω x = b x + ω 0 := by
  -- Zero smoothness forces a constant gradient field, and convexity turns that into an affine law.
  have hω_diff : Differentiable ℝ ω := fun x ↦ hω_smooth.1 x (by simp)
  have hgrad_eq : ∀ x y : E, ∇ ω x = ∇ ω y := by
    have hnorm := (is_l_smooth_on_iff_forall_norm_sub_le.mp hω_smooth).2
    intro x y
    have hxy : ‖∇ ω x - ∇ ω y‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      simpa using hnorm x (by simp) y (by simp)
    exact sub_eq_zero.mp (norm_eq_zero.mp hxy)
  have hsupport : ∀ x y : E, ω y ≥ ω x + inner ℝ (∇ ω x) (y - x) := by
    intro x y
    simpa only [InnerProductSpace.toDual_apply_apply] using
      hω_convex.firstOrder_of_hasFDerivAt (hω_diff x).hasGradientAt.hasFDerivAt
        (Set.mem_univ x) (Set.mem_univ y)
  have haffine : ∀ x y : E, ω y = ω x + inner ℝ (∇ ω 0) (y - x) := by
    intro x y
    have hxy : ω y ≥ ω x + inner ℝ (∇ ω 0) (y - x) := by
      simpa [hgrad_eq x 0] using hsupport x y
    have hyx : ω x ≥ ω y + inner ℝ (∇ ω 0) (x - y) := by
      simpa [hgrad_eq y 0] using hsupport y x
    refine le_antisymm ?_ hxy
    have hyx' : ω y ≤ ω x + inner ℝ (∇ ω 0) (y - x) := by
      have hyx'' : ω x ≥ ω y - inner ℝ (∇ ω 0) (y - x) := by
        simpa [sub_eq_add_neg, inner_add_right, inner_neg_right, add_assoc, add_left_comm,
          add_comm] using hyx
      linarith
    exact hyx'
  refine ⟨InnerProductSpace.toDual ℝ E (∇ ω 0), ?_⟩
  intro x
  -- Specialize the affine formula at the base point `0`.
  simpa [add_comm] using haffine 0 x

end
