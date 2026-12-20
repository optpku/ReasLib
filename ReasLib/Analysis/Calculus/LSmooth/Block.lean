/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Calculus.Gradient.PiLp
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound

/-!
# Smoothness from block partial gradients

For a differentiable function on a finite ℓ² product of real Hilbert spaces,
a slice that varies only one block has gradient equal to the corresponding
block partial gradient. For a nonnegative function, block smoothness bounds
the squared norm of that partial gradient by twice the block modulus times
the function value.

For a convex function, subtracting a supporting affine function gives the
nonnegative auxiliary function needed to sum these estimates. The full
gradient is Lipschitz with constant at most the sum of the block moduli.
-/

@[expose] public section

noncomputable section
universe u v
open scoped BigOperators Gradient
section
variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

/-- The frozen coordinate slice has gradient given by the corresponding block partial gradient. -/
lemma block_slice_hasGradientAt
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (hφ_diff : Differentiable ℝ φ)
    (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i) :
    HasGradientAt
      (fun e : E i ↦ φ (x + block_single i e))
      ((block_partial_gradient i φ) (x + block_single i d))
      d := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : E i →L[ℝ] PiLp (2 : ENNReal) E :=
    ((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.single ℝ E i)
  -- Differentiate the affine block-insertion map `e ↦ x + block_single i d`.
  have hL :
      HasFDerivAt (fun e : E i ↦ x + block_single i e) L d := by
    simpa [L] using
      (L.hasFDerivAt.const_add x : HasFDerivAt (fun e : E i ↦ x + L e) L d)
  -- Compose the derivative of `φ` with that block-insertion derivative.
  have hφ' :
      HasFDerivAt φ
        (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) (∇ φ (x + block_single i d)))
        (x + block_single i d) := by
    convert! (hφ_diff (x + block_single i d)).hasGradientAt.hasFDerivAt using 1
  have hcomp := hφ'.comp d hL
  rw [show
      (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) (∇ φ (x + block_single i d))).comp L =
        InnerProductSpace.toDualMap ℝ (E i) ((block_partial_gradient i φ) (x + block_single i d)) by
      simpa [L, block_partial_gradient_eq_gradient] using
        toDual_comp_block_single_eq_block_toDual
          (E := E) (i := i) (v := ∇ φ (x + block_single i d))] at hcomp
  simpa using! hcomp

/-- Block-gradient Lipschitz control implies smoothness of each frozen coordinate slice. -/
lemma block_slice_is_l_smooth_on
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(block_partial_gradient i φ) x - (block_partial_gradient i φ) (x + block_single i d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (i : ι) (x : PiLp (2 : ENNReal) E) :
    is_l_smooth_on (fun d : E i ↦ φ (x + block_single i d)) Set.univ (Li i) := by
  classical
  rw [is_l_smooth_on_iff_forall_norm_sub_le]
  refine ⟨?_, ?_⟩
  · intro d _
    exact (block_slice_hasGradientAt (E := E) φ hφ_diff i x d).differentiableAt
  · intro d _ e _
    have hrewrite :
        (x + block_single i d) + block_single i (e - d) = x + block_single i e := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [sub_eq_add_neg, add_left_comm, add_comm]
      · simp [hji]
    -- Recenter the block-Lipschitz hypothesis at the slice point `x + block_single i d`.
    have hblock :=
      h_block_partial_gradient_lipschitz i (x + block_single i d) (e - d)
    have hdgrad :
        ∇ (fun u : E i ↦ φ (x + block_single i u)) d =
          (block_partial_gradient i φ) (x + block_single i d) :=
      (block_slice_hasGradientAt (E := E) φ hφ_diff i x d).gradient
    have hegrad :
        ∇ (fun u : E i ↦ φ (x + block_single i u)) e =
          (block_partial_gradient i φ) (x + block_single i e) :=
      (block_slice_hasGradientAt (E := E) φ hφ_diff i x e).gradient
    simpa [hdgrad, hegrad, hrewrite, norm_sub_rev] using hblock

/-- A differentiable convex function satisfies the supporting-plane inequality. -/
lemma convex_supporting_plane_nonnegative
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (x y : PiLp (2 : ENNReal) E) :
    0 ≤ φ x - φ y - inner ℝ (∇ φ y) (x - y) := by
  let line : ℝ →ᵃ[ℝ] PiLp (2 : ENNReal) E := AffineMap.lineMap y x
  let g : ℝ → ℝ := fun t ↦ φ (line t)
  -- Restrict the convex function to the segment joining `y` and `x`.
  have hg_convex : ConvexOn ℝ Set.univ g := by
    simpa [g, line] using! hφ_convex.comp_affineMap line
  have hg_deriv : HasDerivAt g (inner ℝ (∇ φ y) (x - y)) 0 := by
    have hφ' :
        HasFDerivAt φ
          (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) (∇ φ y))
          y := by
      convert! (hφ_diff y).hasGradientAt.hasFDerivAt using 1
    have hφ'' :
        HasFDerivAt φ
          (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) (∇ φ y))
          (line 0) := by
      simpa [line] using hφ'
    have hline : HasDerivAt line (x - y) 0 := by
      simpa [line] using
        (AffineMap.hasDerivAt_lineMap (a := y) (b := x) (x := (0 : ℝ)))
    have hcomp := HasFDerivAt.comp_hasDerivAt (x := 0) hφ'' hline
    simpa [g, line, AffineMap.lineMap_apply_zero] using! hcomp
  have hslope :=
    ConvexOn.le_slope_of_hasDerivAt (S := Set.univ) (f := g) hg_convex
      (by simp)
      (by simp)
      (show (0 : ℝ) < 1 by norm_num)
      hg_deriv
  simpa [g, line, slope, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hslope

/-- A globally nonnegative zero-smooth function has vanishing gradient. -/
lemma zero_smooth_nonnegative_gradient_eq_zero
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ψ : H → ℝ)
    (hψ_smooth : is_l_smooth_on ψ Set.univ 0)
    (hψ_nonneg : ∀ z : H, 0 ≤ ψ z)
    (x : H) :
    ∇ ψ x = 0 := by
  by_contra hgrad_ne
  have hnorm_sq_pos : 0 < ‖∇ ψ x‖ ^ (2 : ℕ) := by
    -- The contradiction branch only starts when the gradient norm is strictly positive.
    have hnorm_pos : 0 < ‖∇ ψ x‖ := norm_pos_iff.mpr hgrad_ne
    nlinarith
  have hnorm_sq_ne : ‖∇ ψ x‖ ^ (2 : ℕ) ≠ 0 := by
    exact hnorm_sq_pos.ne'
  let t : ℝ := (ψ x + 1) / ‖∇ ψ x‖ ^ (2 : ℕ)
  have hx_mem : x ∈ (Set.univ : Set H) := by
    simp
  have hy_mem : x - t • ∇ ψ x ∈ (Set.univ : Set H) := by
    simp
  -- Apply the `L = 0` descent lemma at the trial point `x - t • ∇ ψ x`.
  have hdescent :=
    is_l_smooth_on_descent_lemma
      (L := (0 : NNReal))
      (D := Set.univ)
      (f := ψ)
      convex_univ
      hψ_smooth
      hx_mem
      hy_mem
  have hupper :
      ψ (x - t • ∇ ψ x) ≤ ψ x - t * ‖∇ ψ x‖ ^ (2 : ℕ) := by
    -- The quadratic term disappears because the smoothness constant is zero.
    simpa [t, sub_eq_add_neg, inner_smul_right, real_inner_self_eq_norm_sq] using hdescent
  have hmul :
      t * ‖∇ ψ x‖ ^ (2 : ℕ) = ψ x + 1 := by
    -- The chosen step cancels the positive denominator exactly.
    dsimp [t]
    field_simp [hnorm_sq_ne]
  have hneg :
      ψ (x - t • ∇ ψ x) ≤ -1 := by
    rw [hmul] at hupper
    linarith
  have hnonneg :
      0 ≤ ψ (x - t • ∇ ψ x) := hψ_nonneg (x - t • ∇ ψ x)
  linarith

/-- A nonnegative function with block-Lipschitz gradients satisfies a per-block squared-gradient bound. -/
lemma nonnegative_block_partial_gradient_sq_le_two_mul_Li_mul_value
    (f : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hf_diff : Differentiable ℝ f)
    (hf_nonneg : ∀ z : PiLp (2 : ENNReal) E, 0 ≤ f z)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(block_partial_gradient i f) x - (block_partial_gradient i f) (x + block_single i d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (i : ι) (x : PiLp (2 : ENNReal) E) :
    ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) ≤ 2 * (Li i : ℝ) * f x := by
  by_cases hLi0 : Li i = 0
  · let slice : E i → ℝ := fun d ↦ f (x + block_single i d)
    have hslice_smooth : is_l_smooth_on slice Set.univ 0 := by
      -- Freeze all blocks except `i` and transport the `L_i = 0` hypothesis to the slice.
      simpa [slice, hLi0] using
        block_slice_is_l_smooth_on
          (E := E)
          f
          Li
          hf_diff
          h_block_partial_gradient_lipschitz
          i
          x
    have hslice_nonneg : ∀ d : E i, 0 ≤ slice d := by
      intro d
      exact hf_nonneg (x + block_single i d)
    have hslice_grad_zero : ∇ slice 0 = 0 := by
      exact zero_smooth_nonnegative_gradient_eq_zero slice hslice_smooth hslice_nonneg 0
    have hslice_grad :
        ∇ slice 0 = (block_partial_gradient i f) x := by
      -- At `d = 0`, the slice gradient is exactly the block partial gradient at `x`.
      have hslice_grad0 :=
        (block_slice_hasGradientAt (E := E) f hf_diff i x (0 : E i)).gradient
      have hzero_update : x + block_single i (0 : E i) = x := by
        ext j
        by_cases hji : j = i
        · subst j
          simp
        · simp [hji]
      rw [show (block_partial_gradient i f) (x + block_single i (0 : E i)) = (block_partial_gradient i f) x by rw [hzero_update]] at hslice_grad0
      simpa [slice] using hslice_grad0
    have hblock_zero : (block_partial_gradient i f) x = 0 := by
      rw [← hslice_grad]
      exact hslice_grad_zero
    -- The zero-smooth branch collapses both sides to zero.
    simp [hLi0, hblock_zero]
  · let slice : E i → ℝ := fun d ↦ f (x + block_single i d)
    let step : E i := -((1 / (Li i : ℝ)) • (block_partial_gradient i f) x)
    have hLi_pos : 0 < (Li i : ℝ) := by
      exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hLi0)
    have hstep_mem : step ∈ (Set.univ : Set (E i)) := by
      simp
    have hzero_mem : (0 : E i) ∈ (Set.univ : Set (E i)) := by
      simp
    have hslice_smooth : is_l_smooth_on slice Set.univ (Li i) := by
      -- The positive branch uses the standard one-step descent on the frozen block slice.
      simpa [slice] using
        block_slice_is_l_smooth_on
          (E := E)
          f
          Li
          hf_diff
          h_block_partial_gradient_lipschitz
          i
          x
    have hdescent :=
      is_l_smooth_on_descent_lemma
        (L := Li i)
        (D := Set.univ)
        (f := slice)
        convex_univ
        hslice_smooth
        hzero_mem
        hstep_mem
    have hslice_nonneg : 0 ≤ slice step := by
      exact hf_nonneg (x + block_single i step)
    have hslice_grad :
        ∇ slice 0 = (block_partial_gradient i f) x := by
      -- Identify the linear term in the descent lemma with the block partial gradient.
      have hslice_grad0 :=
        (block_slice_hasGradientAt (E := E) f hf_diff i x (0 : E i)).gradient
      have hzero_update : x + block_single i (0 : E i) = x := by
        ext j
        by_cases hji : j = i
        · subst j
          simp
        · simp [hji]
      rw [show (block_partial_gradient i f) (x + block_single i (0 : E i)) = (block_partial_gradient i f) x by rw [hzero_update]] at hslice_grad0
      simpa [slice] using hslice_grad0
    have hzero_update : x + block_single i (0 : E i) = x := by
      ext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [hji]
    have hdescent' :
        f (x + block_single i step) ≤
          f x - (1 / (Li i : ℝ)) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) +
            ((Li i : ℝ) / 2) * (((1 / (Li i : ℝ)) * ‖(block_partial_gradient i f) x‖) ^ (2 : ℕ)) := by
      -- Simplify the descent bound at the textbook step `-(1 / L_i) ∇_i f(x)`.
      simpa [slice, step, hslice_grad, hzero_update, sub_eq_add_neg, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, norm_neg,
        abs_of_nonneg (le_of_lt (one_div_pos.mpr hLi_pos))] using hdescent
    have hquadratic :
        f x - (1 / (Li i : ℝ)) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) +
            ((Li i : ℝ) / 2) * (((1 / (Li i : ℝ)) * ‖(block_partial_gradient i f) x‖) ^ (2 : ℕ)) =
          f x - (1 / (2 * (Li i : ℝ))) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) := by
      field_simp [hLi_pos.ne']
      ring
    have hdescent'' :
        f (x + block_single i step) ≤
          f x - (1 / (2 * (Li i : ℝ))) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) := by
      rw [hquadratic] at hdescent'
      exact hdescent'
    have hcore :
        (1 / (2 * (Li i : ℝ))) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) ≤ f x := by
      -- Combine the descent estimate with nonnegativity of the slice value at the trial point.
      have hslice_nonneg' : 0 ≤ f (x + block_single i step) := hslice_nonneg
      linarith
    -- Multiply the lower bound by `2L_i` to reach the denominator-free form.
    have hmul :
        (2 * (Li i : ℝ)) *
            ((1 / (2 * (Li i : ℝ))) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ)) ≤
          (2 * (Li i : ℝ)) * f x := by
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    have hleft :
        (2 * (Li i : ℝ)) *
            ((1 / (2 * (Li i : ℝ))) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ)) =
          ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) := by
      field_simp [hLi_pos.ne']
    calc
      ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ) =
          (2 * (Li i : ℝ)) *
            ((1 / (2 * (Li i : ℝ))) * ‖(block_partial_gradient i f) x‖ ^ (2 : ℕ)) := by
              rw [hleft]
      _ ≤ (2 * (Li i : ℝ)) * f x := hmul

/-- The convex auxiliary function satisfies the summed squared-gradient bound. -/
lemma auxiliary_function_gradient_norm_sq_le_two_mul_sum_Li_mul_value
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(block_partial_gradient i φ) x - (block_partial_gradient i φ) (x + block_single i d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (x y : PiLp (2 : ENNReal) E) :
    ‖∇ φ x - ∇ φ y‖ ^ (2 : ℕ) ≤
      2 * (((∑ i, Li i : NNReal) : ℝ)) *
        (φ x - φ y - inner ℝ (∇ φ y) (x - y)) := by
  let aux : PiLp (2 : ENNReal) E → ℝ :=
    fun z ↦ φ z - φ y - inner ℝ (∇ φ y) (z - y)
  have haux_diff : Differentiable ℝ aux := by
    -- The auxiliary function is `φ` minus an affine correction.
    have hlin_diff :
        Differentiable ℝ (fun z : PiLp (2 : ENNReal) E ↦ inner ℝ (∇ φ y) (z - y)) := by
      intro z
      have hsub' :
          HasFDerivAt
            (fun w : PiLp (2 : ENNReal) E ↦ w - y)
            (ContinuousLinearMap.id ℝ (PiLp (2 : ENNReal) E))
            z := by
        simpa using (hasFDerivAt_id z).sub_const y
      have hlin' :=
        ((InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) (∇ φ y)).hasFDerivAt.comp z hsub')
      exact hlin'.differentiableAt
    simpa [aux] using (hφ_diff.sub_const (φ y)).sub hlin_diff
  have haux_grad :
      ∀ z : PiLp (2 : ENNReal) E, ∇ aux z = ∇ φ z - ∇ φ y := by
    intro z
    have hφ' :
        HasGradientAt φ (∇ φ z) z := (hφ_diff z).hasGradientAt
    have hsub' :
        HasFDerivAt
          (fun w : PiLp (2 : ENNReal) E ↦ w - y)
          (ContinuousLinearMap.id ℝ (PiLp (2 : ENNReal) E))
          z := by
      simpa using (hasFDerivAt_id z).sub_const y
    have hlin' :
        HasGradientAt
          (fun w : PiLp (2 : ENNReal) E ↦ inner ℝ (∇ φ y) (w - y))
          (∇ φ y)
          z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [ContinuousLinearMap.comp_id] using!
        ((InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) (∇ φ y)).hasFDerivAt.comp z hsub')
    have haux' :
        HasGradientAt aux (∇ φ z - ∇ φ y) z := by
      -- Differentiate `φ`, subtract the constant `φ y`, then subtract the affine term.
      rw [hasGradientAt_iff_hasFDerivAt] at hφ' hlin' ⊢
      simpa [aux, map_sub] using! (hφ'.sub_const (φ y)).sub hlin'
    exact haux'.gradient
  have haux_nonneg :
      ∀ z : PiLp (2 : ENNReal) E, 0 ≤ aux z := by
    intro z
    simpa [aux] using convex_supporting_plane_nonnegative φ hφ_convex hφ_diff z y
  have haux_block_partial_gradient_lipschitz :
      ∀ (i : ι) (z : PiLp (2 : ENNReal) E) (d : E i),
        ‖(block_partial_gradient i aux) z - (block_partial_gradient i aux) (z + block_single i d)‖ ≤
          (Li i : ℝ) * ‖d‖ := by
    intro i z d
    have hz :
        (block_partial_gradient i aux) z = (block_partial_gradient i φ) z - (∇ φ y) i := by
      rw [block_partial_gradient_eq_gradient, haux_grad]
      rfl
    have hzd :
        (block_partial_gradient i aux) (z + block_single i d) =
          (block_partial_gradient i φ) (z + block_single i d) - (∇ φ y) i := by
      rw [block_partial_gradient_eq_gradient, haux_grad]
      rfl
    -- The affine correction cancels in the block-gradient difference.
    simpa [hz, hzd, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      h_block_partial_gradient_lipschitz i z d
  have hblock :
      ∀ i : ι,
        ‖(block_partial_gradient i aux) x‖ ^ (2 : ℕ) ≤
          2 * (Li i : ℝ) * aux x := by
    intro i
    -- Apply the generic nonnegative block estimate to the auxiliary function.
    exact
      nonnegative_block_partial_gradient_sq_le_two_mul_Li_mul_value
        (E := E)
        aux
        Li
        haux_diff
        haux_nonneg
        haux_block_partial_gradient_lipschitz
        i
        x
  have hsum :
      ∑ i, ‖(block_partial_gradient i aux) x‖ ^ (2 : ℕ) ≤
        ∑ i, 2 * (Li i : ℝ) * aux x := by
    exact Finset.sum_le_sum (fun i _ ↦ hblock i)
  have hleft :
      ∑ i, ‖(block_partial_gradient i aux) x‖ ^ (2 : ℕ) =
        ‖∇ φ x - ∇ φ y‖ ^ (2 : ℕ) := by
    -- Rewrite the sum of block norms as the ambient product norm square.
    have hnorm_aux :
        ‖∇ aux x‖ ^ (2 : ℕ) = ∑ i, ‖(∇ aux x) i‖ ^ (2 : ℕ) := by
      simpa using (PiLp.norm_sq_eq_of_L2 (fun i ↦ E i) (∇ aux x))
    calc
      ∑ i, ‖(block_partial_gradient i aux) x‖ ^ (2 : ℕ) = ∑ i, ‖(∇ aux x) i‖ ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [block_partial_gradient_eq_gradient]
      _ = ‖∇ aux x‖ ^ (2 : ℕ) := by
        rw [← hnorm_aux]
      _ = ‖∇ φ x - ∇ φ y‖ ^ (2 : ℕ) := by
        rw [haux_grad]
  have hright :
      ∑ i, 2 * (Li i : ℝ) * aux x =
        2 * (((∑ i, Li i : NNReal) : ℝ)) * aux x := by
    -- Factor the common auxiliary value out of the block sum.
    calc
      ∑ i, 2 * (Li i : ℝ) * aux x =
          ∑ i, (2 * aux x) * (Li i : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = (2 * aux x) * ∑ i, (Li i : ℝ) := by
        rw [Finset.mul_sum]
      _ = (2 * aux x) * (((∑ i, Li i : NNReal) : ℝ)) := by
        simp [NNReal.coe_sum]
      _ = 2 * (((∑ i, Li i : NNReal) : ℝ)) * aux x := by
        ring
  -- The summed block estimate is the auxiliary-function invariant used by the source proof.
  rw [hleft, hright] at hsum
  simpa [aux] using hsum

/-- Block gradient bounds imply a global Lipschitz estimate for the gradient. -/
lemma gradient_norm_sub_le_sum_Li_mul_norm_sub
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(block_partial_gradient i φ) x - (block_partial_gradient i φ) (x + block_single i d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (x y : PiLp (2 : ENNReal) E) :
    ‖∇ φ x - ∇ φ y‖ ≤
      (((∑ i, Li i : NNReal) : ℝ)) * ‖x - y‖ := by
  let S : ℝ := ((∑ i, Li i : NNReal) : ℝ)
  let dG : PiLp (2 : ENNReal) E := ∇ φ x - ∇ φ y
  have hxy :=
    auxiliary_function_gradient_norm_sq_le_two_mul_sum_Li_mul_value
      (E := E)
      φ
      Li
      hφ_convex
      hφ_diff
      h_block_partial_gradient_lipschitz
      x
      y
  have hyx :=
    auxiliary_function_gradient_norm_sq_le_two_mul_sum_Li_mul_value
      (E := E)
      φ
      Li
      hφ_convex
      hφ_diff
      h_block_partial_gradient_lipschitz
      y
      x
  have haux_sum :
      (φ x - φ y - inner ℝ (∇ φ y) (x - y)) +
        (φ y - φ x - inner ℝ (∇ φ x) (y - x)) =
        inner ℝ dG (x - y) := by
    have hyx_eq : y - x = -(x - y) := by
      abel
    -- Adding the two auxiliary values leaves exactly the gradient difference pairing.
    rw [hyx_eq, inner_neg_right, inner_sub_left]
    ring
  have hsum :
      2 * ‖dG‖ ^ (2 : ℕ) ≤
        2 * S * inner ℝ dG (x - y) := by
    -- Apply the auxiliary estimate in both orders before using Cauchy--Schwarz.
    have hadd := add_le_add hxy hyx
    have hright :
        2 * (((∑ i, Li i : NNReal) : ℝ)) *
            (φ x - φ y - inner ℝ (∇ φ y) (x - y)) +
          2 * (((∑ i, Li i : NNReal) : ℝ)) *
            (φ y - φ x - inner ℝ (∇ φ x) (y - x)) =
          2 * S * inner ℝ dG (x - y) := by
      calc
        2 * (((∑ i, Li i : NNReal) : ℝ)) *
              (φ x - φ y - inner ℝ (∇ φ y) (x - y)) +
            2 * (((∑ i, Li i : NNReal) : ℝ)) *
              (φ y - φ x - inner ℝ (∇ φ x) (y - x)) =
            2 * (((∑ i, Li i : NNReal) : ℝ)) * inner ℝ dG (x - y) := by
              rw [← mul_add, haux_sum]
        _ = 2 * S * inner ℝ dG (x - y) := by
              rfl
    have hleft :
        ‖∇ φ x - ∇ φ y‖ ^ (2 : ℕ) + ‖∇ φ y - ∇ φ x‖ ^ (2 : ℕ) =
          2 * ‖dG‖ ^ (2 : ℕ) := by
      dsimp [dG]
      rw [norm_sub_rev]
      ring
    rw [hleft, hright] at hadd
    exact hadd
  have hsq :
      ‖dG‖ ^ (2 : ℕ) ≤ S * inner ℝ dG (x - y) := by
    nlinarith
  have hS_nonneg : 0 ≤ S := by
    exact_mod_cast (show 0 ≤ ∑ i, Li i from Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)
  have hcs :
      inner ℝ dG (x - y) ≤ ‖dG‖ * ‖x - y‖ := by
    exact real_inner_le_norm dG (x - y)
  have hsq' :
      ‖dG‖ ^ (2 : ℕ) ≤ S * (‖dG‖ * ‖x - y‖) := by
    exact le_trans hsq (mul_le_mul_of_nonneg_left hcs hS_nonneg)
  by_cases hdG_zero : dG = 0
  · -- The degenerate case is immediate.
    have hzero_rhs : 0 ≤ S * ‖x - y‖ := by
      exact mul_nonneg hS_nonneg (norm_nonneg _)
    have hS_def : S = (((∑ i, Li i : NNReal) : ℝ)) := rfl
    rw [hS_def] at hzero_rhs
    simpa [dG, hdG_zero] using hzero_rhs
  · have hdG_pos : 0 < ‖dG‖ := norm_pos_iff.mpr hdG_zero
    -- Divide the squared inequality by the positive norm `‖dG‖`.
    have hfinal : ‖dG‖ ≤ S * ‖x - y‖ := by
      nlinarith
    simpa [dG, S] using hfinal

/-- Convex differentiable functions with Lipschitz block gradients are globally smooth. -/
theorem convex_block_partial_gradients_lipschitz_is_l_smooth_on
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(block_partial_gradient i φ) x - (block_partial_gradient i φ) (x + block_single i d)‖ ≤
          (Li i : ℝ) * ‖d‖) :
    is_l_smooth_on φ Set.univ (∑ i, Li i) := by
  rw [is_l_smooth_on_iff_forall_norm_sub_le]
  refine ⟨?_, ?_⟩
  · intro x hx
    -- Global differentiability is already one of the hypotheses.
    exact hφ_diff x
  · intro x hx y hy
    -- The auxiliary-function argument yields the global gradient Lipschitz estimate.
    exact
      gradient_norm_sub_le_sum_Li_mul_norm_sub
        (E := E)
        φ
        Li
        hφ_convex
        hφ_diff
        h_block_partial_gradient_lipschitz
        x
        y

end
