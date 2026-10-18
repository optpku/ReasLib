import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_775f74b5e8cd325d1b549e6b






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

/- Theorem 11.8 is a `bridge/view` result from the Chapter 11 block-gradient surface to the
Chapter 5 smoothness owner `is_l_smooth_on`.

Domain sampling for this refinement:
- `is_l_smooth_on` from `Chap05/Definition_5_1` is the owner smoothness predicate.
- `block_partial_gradient`, notation `∇[i] φ`, from `Chap11/Definition_11_3` is the canonical
  block-gradient owner on `PiLp 2 E`.
- `𝒰[i]`, also from `Chap11/Definition_11_3`, is the canonical block insertion map.

The primitive data here are only the convex differentiable function `φ` and the block Lipschitz
constants `Li`. The block partial gradient itself is already a derived owner-level notion in
Chapter 11, so it should not remain a parallel primitive parameter of this theorem. The theorem
surface only needs a finite block index type and the Hilbert-space structure required to form
`∇`; finite-dimensionality belongs, at most, to one possible Chapter 5 proof route, not to the
mathematical statement. -/

-- Proof sketch: first identify the gradient of each frozen one-block slice
-- `d ↦ φ (x + 𝒰[i] d)` with the canonical block partial gradient `∇[i] φ`. Then transport the
-- given block Lipschitz hypothesis to show those slices are `Li i`-smooth on `Set.univ`. Finally,
-- use the convex auxiliary function from the textbook proof to turn these one-block estimates into
-- a global gradient bound. The current frontier below has already stabilized the slice calculus
-- and the convex supporting-plane inequality; only the zero-`L_i` auxiliary-function branch
-- remains to be finished.

omit [∀ i, CompleteSpace (E i)] in
/-  Helper for Theorem 11.8: composing the ambient dual functional with the `i`-th block insertion
recovers the dual functional induced by the `i`-th coordinate. -/

lemma recovered_0
    [DecidableEq ι] (i : ι) (v : PiLp (2 : ENNReal) E) :
    (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) v).comp
        (((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.single ℝ E i)) =
      InnerProductSpace.toDualMap ℝ (E i) (v i) := by
  first
  | exact _root_.toDual_comp_block_single_eq_block_toDual
  | exact _root_.toDual_comp_block_single_eq_block_toDual (i := i) (v := v)
  | solve | apply _root_.toDual_comp_block_single_eq_block_toDual <;> assumption

#print axioms recovered_0

lemma recovered_1
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (hφ_diff : Differentiable ℝ φ)
    (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i) :
    HasGradientAt
      (fun e : E i ↦ φ (x + 𝒰[i] e))
      ((∇[i] φ) (x + 𝒰[i] d))
      d := by
  first
  | exact _root_.block_slice_hasGradientAt
  | exact _root_.block_slice_hasGradientAt (φ := φ) (hφ_diff := hφ_diff) (i := i) (x := x) (d := d)
  | solve | apply _root_.block_slice_hasGradientAt <;> assumption

#print axioms recovered_1

lemma recovered_2
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(∇[i] φ) x - (∇[i] φ) (x + 𝒰[i] d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (i : ι) (x : PiLp (2 : ENNReal) E) :
    is_l_smooth_on (fun d : E i ↦ φ (x + 𝒰[i] d)) Set.univ (Li i) := by
  first
  | exact _root_.block_slice_is_l_smooth_on
  | exact _root_.block_slice_is_l_smooth_on (φ := φ) (Li := Li) (hφ_diff := hφ_diff) (h_block_partial_gradient_lipschitz := h_block_partial_gradient_lipschitz) (i := i) (x := x)
  | solve | apply _root_.block_slice_is_l_smooth_on <;> assumption

#print axioms recovered_2

lemma recovered_3
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (x y : PiLp (2 : ENNReal) E) :
    0 ≤ φ x - φ y - inner ℝ (∇ φ y) (x - y) := by
  first
  | exact _root_.convex_supporting_plane_nonnegative
  | exact _root_.convex_supporting_plane_nonnegative (φ := φ) (hφ_convex := hφ_convex) (hφ_diff := hφ_diff) (x := x) (y := y)
  | solve | apply _root_.convex_supporting_plane_nonnegative <;> assumption

#print axioms recovered_3

lemma recovered_4
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ψ : H → ℝ)
    (hψ_smooth : is_l_smooth_on ψ Set.univ 0)
    (hψ_nonneg : ∀ z : H, 0 ≤ ψ z)
    (x : H) :
    ∇ ψ x = 0 := by
  first
  | exact _root_.zero_smooth_nonnegative_gradient_eq_zero
  | exact _root_.zero_smooth_nonnegative_gradient_eq_zero (H := H) (ψ := ψ) (hψ_smooth := hψ_smooth) (hψ_nonneg := hψ_nonneg) (x := x)
  | solve | apply _root_.zero_smooth_nonnegative_gradient_eq_zero <;> assumption

#print axioms recovered_4

lemma recovered_5
    (f : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hf_diff : Differentiable ℝ f)
    (hf_nonneg : ∀ z : PiLp (2 : ENNReal) E, 0 ≤ f z)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(∇[i] f) x - (∇[i] f) (x + 𝒰[i] d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (i : ι) (x : PiLp (2 : ENNReal) E) :
    ‖(∇[i] f) x‖ ^ (2 : ℕ) ≤ 2 * (Li i : ℝ) * f x := by
  first
  | exact _root_.nonnegative_block_partial_gradient_sq_le_two_mul_Li_mul_value
  | exact _root_.nonnegative_block_partial_gradient_sq_le_two_mul_Li_mul_value (f := f) (Li := Li) (hf_diff := hf_diff) (hf_nonneg := hf_nonneg) (h_block_partial_gradient_lipschitz := h_block_partial_gradient_lipschitz) (i := i) (x := x)
  | solve | apply _root_.nonnegative_block_partial_gradient_sq_le_two_mul_Li_mul_value <;> assumption

#print axioms recovered_5

lemma recovered_6
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(∇[i] φ) x - (∇[i] φ) (x + 𝒰[i] d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (x y : PiLp (2 : ENNReal) E) :
    ‖∇ φ x - ∇ φ y‖ ^ (2 : ℕ) ≤
      2 * (((∑ i, Li i : NNReal) : ℝ)) *
        (φ x - φ y - inner ℝ (∇ φ y) (x - y)) := by
  first
  | exact _root_.auxiliary_function_gradient_norm_sq_le_two_mul_sum_Li_mul_value
  | exact _root_.auxiliary_function_gradient_norm_sq_le_two_mul_sum_Li_mul_value (φ := φ) (Li := Li) (hφ_convex := hφ_convex) (hφ_diff := hφ_diff) (h_block_partial_gradient_lipschitz := h_block_partial_gradient_lipschitz) (x := x) (y := y)
  | solve | apply _root_.auxiliary_function_gradient_norm_sq_le_two_mul_sum_Li_mul_value <;> assumption

#print axioms recovered_6

lemma recovered_7
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(∇[i] φ) x - (∇[i] φ) (x + 𝒰[i] d)‖ ≤
          (Li i : ℝ) * ‖d‖)
    (x y : PiLp (2 : ENNReal) E) :
    ‖∇ φ x - ∇ φ y‖ ≤
      (((∑ i, Li i : NNReal) : ℝ)) * ‖x - y‖ := by
  first
  | exact _root_.gradient_norm_sub_le_sum_Li_mul_norm_sub
  | exact _root_.gradient_norm_sub_le_sum_Li_mul_norm_sub (φ := φ) (Li := Li) (hφ_convex := hφ_convex) (hφ_diff := hφ_diff) (h_block_partial_gradient_lipschitz := h_block_partial_gradient_lipschitz) (x := x) (y := y)
  | solve | apply _root_.gradient_norm_sub_le_sum_Li_mul_norm_sub <;> assumption

#print axioms recovered_7

theorem recovered_8
    (φ : PiLp (2 : ENNReal) E → ℝ)
    (Li : ι → NNReal)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (h_block_partial_gradient_lipschitz :
      ∀ (i : ι) (x : PiLp (2 : ENNReal) E) (d : E i),
        ‖(∇[i] φ) x - (∇[i] φ) (x + 𝒰[i] d)‖ ≤
          (Li i : ℝ) * ‖d‖) :
    is_l_smooth_on φ Set.univ (∑ i, Li i) := by
  first
  | exact _root_.convex_block_partial_gradients_lipschitz_is_l_smooth_on
  | exact _root_.convex_block_partial_gradients_lipschitz_is_l_smooth_on (φ := φ) (Li := Li) (hφ_convex := hφ_convex) (hφ_diff := hφ_diff) (h_block_partial_gradient_lipschitz := h_block_partial_gradient_lipschitz)
  | solve | apply _root_.convex_block_partial_gradients_lipschitz_is_l_smooth_on <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_775f74b5e8cd325d1b549e6b
