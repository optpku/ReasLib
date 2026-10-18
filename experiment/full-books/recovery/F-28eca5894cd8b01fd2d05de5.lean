import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_66
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_28eca5894cd8b01fd2d05de5





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 10.66 is a `bridge/view` item in the Chapter 10 inner-product proximal-gradient API.

Domain sampling in the surrounding proximal-gradient layer identifies:
- `proximal_gradient_step` from Algorithm 10.1 as the `core/canonical` owner of one Euclidean
  prox-gradient update;
- `is_differentiable_at` from Definition 3.10 as the chapter owner for when the displayed
  derivative at `x^k` is the genuine textbook gradient;
- `IsMinOn` and `PosReal` as the canonical argmin and positive-curvature owners.

Primitive data for the bridge are only:
- the current iterate `x^k`;
- the positive curvature parameter `L_k`;
- the chapter owner hypothesis `is_differentiable_at f xk`, which packages exactly the finite
  domain and differentiability conditions needed for the source-facing quadratic model
  `proximal_gradient_curvature_model f g xk Lk`.

Derived API:
- the source-facing Euclidean model `proximal_gradient_curvature_model f g xk Lk`;
- a single argmin reformulation of the existing owner `proximal_gradient_step` through that
  model, with the quadratic coefficient written as `L_k / 2` and the constant term kept in the
  source-facing form `f(x^k)`.

So the public entry should remain a thin bridge theorem on the existing prox-step owner, rather
than a second update-rule wrapper or a low-level finiteness interface. -/

/-  The Euclidean prox-gradient curvature model at `x^k` with curvature parameter `L_k`. -/

def recovered_0 (f g : E → EReal) (xk : E) (Lk : PosReal) : E → EReal :=
  fun x ↦
    ((f xk +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
      g x) +
      (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal)

-- Proof sketch: unfold `proximal_gradient_curvature_model`; the statement is exactly the defining
-- formula of the Euclidean prox-gradient model.
/-  Evaluating `proximal_gradient_curvature_model f g xk Lk` at `x` expands to
`f(x^k) + ⟪∇ f(x^k), x - x^k⟫ + g(x) + (L_k / 2) ‖x - x^k‖²`. -/

example : @recovered_0 = @_root_.proximal_gradient_curvature_model := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f g : E → EReal) (xk x : E) (Lk : PosReal) :
    proximal_gradient_curvature_model f g xk Lk x =
      ((f xk +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
        g x) +
        (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.proximal_gradient_curvature_model_apply
  | exact _root_.proximal_gradient_curvature_model_apply (f := f) (g := g) (xk := xk) (x := x) (Lk := Lk)
  | solve | apply _root_.proximal_gradient_curvature_model_apply <;> assumption

#print axioms recovered_1

lemma recovered_2
    (xk x gradk : E) (α : ℝ) :
    ‖x - (xk - α • gradk)‖ ^ (2 : ℕ) =
      ‖x - xk‖ ^ (2 : ℕ) + 2 * α * inner ℝ gradk (x - xk) + ‖α • gradk‖ ^ (2 : ℕ) := by
  first
  | exact _root_.forward_shift_norm_sq_expansion
  | exact _root_.forward_shift_norm_sq_expansion (xk := xk) (x := x) (gradk := gradk) (α := α)
  | solve | apply _root_.forward_shift_norm_sq_expansion <;> assumption

#print axioms recovered_2

lemma recovered_3
    {φ ψ : E → EReal} {z : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ x, φ x = (((a : ℝ) : EReal) * ψ x) + (c : EReal)) :
    IsMinOn φ Set.univ z ↔ IsMinOn ψ Set.univ z := by
  first
  | exact _root_.isMinOn_univ_iff_of_pos_mul_add_const
  | exact _root_.isMinOn_univ_iff_of_pos_mul_add_const (φ := φ) (ψ := ψ) (z := z) (a := a) (c := c) (ha := ha) (hobj := hobj)
  | solve | apply _root_.isMinOn_univ_iff_of_pos_mul_add_const <;> assumption

#print axioms recovered_3

lemma recovered_4
    {f g : E → EReal} {xk : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    ∃ c : ℝ, ∀ x,
      proximal_objective ((((1 / Lk : PosReal) : EReal) • g))
          (xk - (1 / (Lk : ℝ)) • ∇ (fun y ↦ (f y).toReal) xk) x =
        ((((1 / (Lk : ℝ)) : ℝ) : EReal) * proximal_gradient_curvature_model f g xk Lk x) +
          (c : EReal) := by
  first
  | exact _root_.proximal_gradient_forward_objective_eq_scaled_curvature_model
  | exact _root_.proximal_gradient_forward_objective_eq_scaled_curvature_model (f := f) (g := g) (xk := xk) (Lk := Lk) (hfxk := hfxk)
  | solve | apply _root_.proximal_gradient_forward_objective_eq_scaled_curvature_model <;> assumption

#print axioms recovered_4

theorem recovered_5
    {f g : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    xNext ∈ proximal_gradient_step f g xk Lk ↔
      IsMinOn (proximal_gradient_curvature_model f g xk Lk) Set.univ xNext := by
  first
  | exact _root_.mem_proximal_gradient_step_iff_isMinOn_curvature_model
  | exact _root_.mem_proximal_gradient_step_iff_isMinOn_curvature_model (f := f) (g := g) (xk := xk) (xNext := xNext) (Lk := Lk) (hfxk := hfxk)
  | solve | apply _root_.mem_proximal_gradient_step_iff_isMinOn_curvature_model <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_28eca5894cd8b01fd2d05de5
