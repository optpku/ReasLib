import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Example_10_44
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dad565293a9ebf7c8b8529ec






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/-
Example 10.44 is `source-facing` in the Chapter 10 smoothing API: the new mathematical object is
the radial norm smoothing `x ↦ √(‖x‖² + μ²) - μ`.

Domain sampling in this neighborhood identifies:
- `sqrt_alpha_sq_add_norm_sq_function` from Proposition 4.21 as the upstream owner for the
  square-root radial expression before subtracting `μ`;
- `IsSmoothApproximation` and `is_smoothable` from Definition 10.43 as the Chapter 10 owner
  abstractions for the two public theorem statements;
- `sqrt_one_add_sq_norm_is_l_smooth` from Proposition 5.7 as the Chapter 5 radial smoothness owner
  that supplies the canonical smoothness input.

The primitive local datum is only the smoothing family `norm_smooth_approximation`. The
smooth-approximation and smoothability theorems below are derived API and should therefore live at
the chapter’s canonical ambient owner level rather than hard-coding a coordinate or proof-route
presentation.
-/
/-  The radial smoothing of the ambient norm with parameter `μ` is
`x ↦ √(‖x‖² + μ²) - μ`. On `EuclideanSpace ℝ (Fin n)` this is the textbook formula on `ℝ^n`. -/

def recovered_0 (μ : PosReal) : E → ℝ :=
  fun x ↦ (sqrt_alpha_sq_add_norm_sq_function μ x).toReal - μ

/-  Evaluating `norm_smooth_approximation μ` at `x` gives the radial smoothing formula
`√(‖x‖² + μ²) - μ`. -/

example : @recovered_0 = @_root_.norm_smooth_approximation := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (μ : PosReal) (x : E) :
    norm_smooth_approximation μ x =
      Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) - μ := by
  first
  | exact _root_.norm_smooth_approximation_apply
  | exact _root_.norm_smooth_approximation_apply (μ := μ) (x := x)
  | solve | apply _root_.norm_smooth_approximation_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

open scoped BigOperators

open WithLp

/- The proof follows the textbook route faithfully:
1. control the approximation error directly with elementary square-root inequalities;
2. prove convexity by combining convexity of the norm with convexity of the scalar radial profile
   `r ↦ √(r² + μ²)`;
3. rewrite the smoothing as a rescaled copy of Proposition 5.7 and transport smoothness through
   precomposition and scalar multiplication. -/

namespace Example_10_44

variable (μ : PosReal)

-- Proof sketch: rewrite the `WithLp 2` norm of a scalar pair using the standard
-- two-dimensional Euclidean norm formula.
/-  Helper for Example 10.44: the `L²` norm of the scalar pair `(r, t)` is `√(r² + t²)`. -/

lemma recovered_2
    (r t : ℝ) :
    ‖toLp 2 (r, t)‖ = Real.sqrt (r ^ (2 : ℕ) + t ^ (2 : ℕ)) := by
  first
  | exact _root_.Example_10_44.euclidean_two_norm_eq_sqrt_add_sq
  | exact _root_.Example_10_44.euclidean_two_norm_eq_sqrt_add_sq (r := r) (t := t)
  | solve | apply _root_.Example_10_44.euclidean_two_norm_eq_sqrt_add_sq <;> assumption

#print axioms Example_10_44.recovered_2

lemma recovered_3
    {r s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.sqrt ((a * r + b * s) ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) ≤
      a * Real.sqrt (r ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) +
        b * Real.sqrt (s ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
  first
  | exact _root_.Example_10_44.sqrt_sq_add_parameter_convex
  | exact _root_.Example_10_44.sqrt_sq_add_parameter_convex (r := r) (s := s) (a := a) (b := b) (ha := ha) (hb := hb) (hab := hab)
  | solve | apply _root_.Example_10_44.sqrt_sq_add_parameter_convex <;> assumption

#print axioms Example_10_44.recovered_3

lemma recovered_4
    (x : E) :
    norm_smooth_approximation μ x =
      (μ : ℝ) * Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ := by
  first
  | exact _root_.Example_10_44.norm_smooth_approximation_eq_rescaled_sqrt_one_add_sq_norm
  | exact _root_.Example_10_44.norm_smooth_approximation_eq_rescaled_sqrt_one_add_sq_norm (x := x)
  | solve | apply _root_.Example_10_44.norm_smooth_approximation_eq_rescaled_sqrt_one_add_sq_norm <;> assumption

#print axioms Example_10_44.recovered_4

lemma recovered_5
    (x : E) :
    norm_smooth_approximation μ x ≤ ‖x‖ ∧
      ‖x‖ ≤ norm_smooth_approximation μ x + μ := by
  first
  | exact _root_.Example_10_44.norm_smooth_approximation_bounds
  | exact _root_.Example_10_44.norm_smooth_approximation_bounds (x := x)
  | solve | apply _root_.Example_10_44.norm_smooth_approximation_bounds <;> assumption

#print axioms Example_10_44.recovered_5

lemma recovered_6
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y →L[ℝ] E) (h : E → ℝ) {L : NNReal}
    (hh : is_l_smooth_on h Set.univ L) :
    is_l_smooth_on
      (fun y : Y ↦ h (A y))
      Set.univ
      (L * ‖A‖₊ ^ (2 : ℕ)) := by
  first
  | exact _root_.Example_10_44.is_l_smooth_on_precompose_continuousLinearMap
  | exact _root_.Example_10_44.is_l_smooth_on_precompose_continuousLinearMap (Y := Y) (A := A) (h := h) (L := L) (hh := hh)
  | solve | apply _root_.Example_10_44.is_l_smooth_on_precompose_continuousLinearMap <;> assumption

#print axioms Example_10_44.recovered_6

lemma recovered_7
    (c d : ℝ) (hc : 0 ≤ c) {h : E → ℝ} {L : NNReal}
    (hh : is_l_smooth_on h Set.univ L) :
    is_l_smooth_on
      (fun x : E ↦ c * h x - d)
      Set.univ
      (Real.toNNReal c * L) := by
  first
  | exact _root_.Example_10_44.is_l_smooth_on_const_mul_sub_const
  | exact _root_.Example_10_44.is_l_smooth_on_const_mul_sub_const (c := c) (d := d) (hc := hc) (h := h) (L := L) (hh := hh)
  | solve | apply _root_.Example_10_44.is_l_smooth_on_const_mul_sub_const <;> assumption

#print axioms Example_10_44.recovered_7

lemma recovered_8 :
    ConvexOn ℝ Set.univ (norm_smooth_approximation (E := E) μ) := by
  first
  | exact _root_.Example_10_44.norm_smooth_approximation_convexOn
  | solve | apply _root_.Example_10_44.norm_smooth_approximation_convexOn <;> assumption

#print axioms Example_10_44.recovered_8

lemma recovered_9
    {h : E → ℝ} {L₁ L₂ : NNReal}
    (hh : is_l_smooth_on h Set.univ L₁) (hL : L₁ ≤ L₂) :
    is_l_smooth_on h Set.univ L₂ := by
  first
  | exact _root_.Example_10_44.is_l_smooth_on_mono
  | exact _root_.Example_10_44.is_l_smooth_on_mono (h := h) (L₁ := L₁) (L₂ := L₂) (hh := hh) (hL := hL)
  | solve | apply _root_.Example_10_44.is_l_smooth_on_mono <;> assumption

#print axioms Example_10_44.recovered_9

lemma recovered_10 :
    is_l_smooth_on
      (norm_smooth_approximation (E := E) μ)
      Set.univ
      ((1 : NNReal) / PosReal.toNNReal μ) := by
  first
  | exact _root_.Example_10_44.norm_smooth_approximation_is_l_smooth_on
  | solve | apply _root_.Example_10_44.norm_smooth_approximation_is_l_smooth_on <;> assumption

#print axioms Example_10_44.recovered_10
end Example_10_44

-- Proof sketch: verify the lower and upper approximation bounds directly from
-- `√(‖x‖² + μ²) ≤ ‖x‖ + μ` and `‖x‖ ≤ √(‖x‖² + μ²)`, then rewrite
-- `norm_smooth_approximation μ` as
-- `μ * (fun z ↦ √(1 + ‖z‖²)) (x / μ) - μ` and combine Proposition 5.7 with the
-- standard smoothness scaling rule.
/-  The canonical radial smoothing `x ↦ √(‖x‖² + μ²) - μ` is a `1 / μ`-smooth approximation of
the ambient norm with parameters `(1, 1)`. -/

theorem recovered_11
    (μ : PosReal) :
    IsSmoothApproximation
      (fun x : E ↦ ‖x‖)
      (norm_smooth_approximation μ) 1 1 μ := by
  first
  | exact _root_.norm_smooth_approximation_is_smooth_approximation
  | exact _root_.norm_smooth_approximation_is_smooth_approximation (μ := μ)
  | solve | apply _root_.norm_smooth_approximation_is_smooth_approximation <;> assumption

#print axioms recovered_11

theorem recovered_12 :
    is_smoothable (fun x : E ↦ ‖x‖) 1 1 := by
  first
  | exact _root_.norm_is_one_one_smoothable
  | solve | apply _root_.norm_is_one_one_smoothable <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_dad565293a9ebf7c8b8529ec
