import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_46
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1e04ad9be0596c58a96d332a




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Theorem 10.46 is `bridge/view`: the underlying analytic owners are still `ConvexOn`,
`is_l_smooth_on`, and the Chapter 10 smooth-approximation interface from Definition 10.43. Domain
sampling in the project and mathlib shows that affine transport results are organized around the
owner abstractions `AffineMap` and `ContinuousAffineMap`, with the concrete source formula
`x ↦ A x + b` treated as a specialization. The nonnegative-parameter companion owner already lives
in Definition 10.43, so this file records the closure operations as derived API on
`IsSmoothApproximationNonneg`, keeps the continuous-affine precomposition theorem as the public
core, and derives the `x ↦ A x + b` form as a bridge. -/

namespace IsSmoothApproximationNonneg

/-  Helper for Theorem 10.46: a nonnegative weighted sum of globally smooth functions is globally
smooth, with smoothness constant given by the same weighted sum. -/

lemma recovered_0
    {f1 f2 : E → ℝ} {L1 L2 gamma1 gamma2 : NNReal}
    (hs1 : is_l_smooth_on f1 Set.univ L1)
    (hs2 : is_l_smooth_on f2 Set.univ L2) :
    is_l_smooth_on
      (fun x ↦ (gamma1 : ℝ) * f1 x + (gamma2 : ℝ) * f2 x)
      Set.univ
      (gamma1 * L1 + gamma2 * L2) := by
  first
  | exact _root_.IsSmoothApproximationNonneg.is_l_smooth_on_nonneg_weighted_sum
  | exact _root_.IsSmoothApproximationNonneg.is_l_smooth_on_nonneg_weighted_sum (f1 := f1) (f2 := f2) (L1 := L1) (L2 := L2) (gamma1 := gamma1) (gamma2 := gamma2) (hs1 := hs1) (hs2 := hs2)
  | solve | apply _root_.IsSmoothApproximationNonneg.is_l_smooth_on_nonneg_weighted_sum <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_0

lemma recovered_1
    {f : V → ℝ} {φ : E →ᴬ[ℝ] V} {x : E}
    (hf : DifferentiableAt ℝ f (φ x)) :
    fderiv ℝ (fun z ↦ f (φ z)) x = (fderiv ℝ f (φ x)).comp φ.contLinear := by
  first
  | exact _root_.IsSmoothApproximationNonneg.fderiv_comp_continuousAffineMap
  | exact _root_.IsSmoothApproximationNonneg.fderiv_comp_continuousAffineMap (f := f) (φ := φ) (x := x) (hf := hf)
  | solve | apply _root_.IsSmoothApproximationNonneg.fderiv_comp_continuousAffineMap <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_1

lemma recovered_2
    (φ : E →ᴬ[ℝ] V) (x y : E) :
    ‖φ x - φ y‖ ≤ ‖φ.contLinear‖ * ‖x - y‖ := by
  first
  | exact _root_.IsSmoothApproximationNonneg.continuousAffineMap_norm_sub_le
  | exact _root_.IsSmoothApproximationNonneg.continuousAffineMap_norm_sub_le (φ := φ) (x := x) (y := y)
  | solve | apply _root_.IsSmoothApproximationNonneg.continuousAffineMap_norm_sub_le <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_2

lemma recovered_3
    {f : V → ℝ} {φ : E →ᴬ[ℝ] V} {L : NNReal}
    (hs : is_l_smooth_on f Set.univ L) :
    is_l_smooth_on
      (fun x ↦ f (φ x))
      Set.univ
      (L * ‖φ.contLinear‖₊ ^ (2 : ℕ)) := by
  first
  | exact _root_.IsSmoothApproximationNonneg.is_l_smooth_on_precompose_continuousAffineMap
  | exact _root_.IsSmoothApproximationNonneg.is_l_smooth_on_precompose_continuousAffineMap (f := f) (φ := φ) (L := L) (hs := hs)
  | solve | apply _root_.IsSmoothApproximationNonneg.is_l_smooth_on_precompose_continuousAffineMap <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_3

theorem recovered_4
    {h1 h1μ h2 h2μ : E → ℝ} {α1 β1 α2 β2 : NNReal} {μ : PosReal}
    (hh1 : IsSmoothApproximationNonneg h1 h1μ α1 β1 μ)
    (hh2 : IsSmoothApproximationNonneg h2 h2μ α2 β2 μ)
    (gamma1 gamma2 : NNReal) :
    IsSmoothApproximationNonneg
      (fun x ↦ (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x)
      (fun x ↦ (gamma1 : ℝ) * h1μ x + (gamma2 : ℝ) * h2μ x)
      (gamma1 * α1 + gamma2 * α2)
      (gamma1 * β1 + gamma2 * β2)
      μ := by
  first
  | exact _root_.IsSmoothApproximationNonneg.nonneg_weighted_sum
  | exact _root_.IsSmoothApproximationNonneg.nonneg_weighted_sum (h1 := h1) (h1μ := h1μ) (h2 := h2) (h2μ := h2μ) (α1 := α1) (β1 := β1) (α2 := α2) (β2 := β2) (μ := μ) (hh1 := hh1) (hh2 := hh2) (gamma1 := gamma1) (gamma2 := gamma2)
  | solve | apply _root_.IsSmoothApproximationNonneg.nonneg_weighted_sum <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_4

theorem recovered_5
    {h hμ : V → ℝ} {α β : NNReal} {μ : PosReal}
    (hh : IsSmoothApproximationNonneg h hμ α β μ)
    (φ : E →ᴬ[ℝ] V) :
    IsSmoothApproximationNonneg
      (fun x ↦ h (φ x))
      (fun x ↦ hμ (φ x))
      (α * ‖φ.contLinear‖₊ ^ (2 : ℕ))
      β
      μ := by
  first
  | exact _root_.IsSmoothApproximationNonneg.precompose_continuousAffineMap
  | exact _root_.IsSmoothApproximationNonneg.precompose_continuousAffineMap (h := h) (hμ := hμ) (α := α) (β := β) (μ := μ) (hh := hh) (φ := φ)
  | solve | apply _root_.IsSmoothApproximationNonneg.precompose_continuousAffineMap <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_5

theorem recovered_6
    {h hμ : V → ℝ} {α β : NNReal} {μ : PosReal}
    (hh : IsSmoothApproximationNonneg h hμ α β μ)
    (A : E →L[ℝ] V) (b : V) :
    IsSmoothApproximationNonneg
      (fun x ↦ h (A x + b))
      (fun x ↦ hμ (A x + b))
      (α * ‖A‖₊ ^ (2 : ℕ))
      β
      μ := by
  first
  | exact _root_.IsSmoothApproximationNonneg.precompose_linearMap_add
  | exact _root_.IsSmoothApproximationNonneg.precompose_linearMap_add (h := h) (hμ := hμ) (α := α) (β := β) (μ := μ) (hh := hh) (A := A) (b := b)
  | solve | apply _root_.IsSmoothApproximationNonneg.precompose_linearMap_add <;> assumption

#print axioms IsSmoothApproximationNonneg.recovered_6
end IsSmoothApproximationNonneg

end


end


end Recovery_F_1e04ad9be0596c58a96d332a
