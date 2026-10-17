import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aaccc7de83947b5985bee707





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 10.1 is `source-facing`: the textbook specifies the proximal gradient method through
explicit iterates `x^k`, explicit positive curvature estimates `L_k`, and the canonical proximal
update for the scaled nonsmooth term. Since the chapter's proximal owner `prox[...]` is set-valued,
the faithful public API is a trajectory predicate rather than a recursively chosen iterate map. -/

/-  The admissible next iterates of one proximal-gradient step from `x` with curvature parameter
`L` are the proximal points of `(1 / L) g` at the forward gradient point
`x - (1 / L) ∇ (f.toReal)(x)`. -/

def recovered_0 (f g : E → EReal) (x : E) (L : PosReal) : Set E :=
  prox[((((1 / L : PosReal) : EReal) • g))]
    (x - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) x)

-- Proof sketch: unfold `proximal_gradient_step`; membership is by definition membership in the
-- corresponding proximal set of `(1 / L) g` at the forward gradient point.
/-  A point belongs to `proximal_gradient_step f g x L` exactly when it is a proximal point of the
scaled function `(1 / L) g` at `x - (1 / L) ∇ (f.toReal)(x)`. -/

example : @recovered_0 = @_root_.proximal_gradient_step := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {f g : E → EReal} {x xNext : E} {L : PosReal} :
    xNext ∈ proximal_gradient_step f g x L ↔
      xNext ∈ prox[((((1 / L : PosReal) : EReal) • g))]
        (x - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) x) := by
  first
  | exact _root_.mem_proximal_gradient_step_iff
  | exact _root_.mem_proximal_gradient_step_iff (f := f) (g := g) (x := x) (xNext := xNext) (L := L)
  | solve | apply _root_.mem_proximal_gradient_step_iff <;> assumption

#print axioms recovered_1

def recovered_2
    (f g : E → EReal) (x : ℕ → E) (L : ℕ → PosReal) : Prop :=
  ∀ k : ℕ,
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k)

-- Proof sketch: specialize the defining universal clause in
-- `is_proximal_gradient_trajectory f g x L` at the iteration index `k`.
/-  A proximal-gradient trajectory satisfies the interior-domain requirement and the proximal
update rule at each iteration `k`. -/

example : @recovered_2 = @_root_.is_proximal_gradient_trajectory := rfl
#print axioms recovered_2

theorem recovered_3
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_step
  | exact _root_.is_proximal_gradient_trajectory_step (f := f) (g := g) (x := x) (L := L) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_step <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) := by
  first
  | exact _root_.proximal_gradient_trajectory_mem_interior_effective_domain
  | exact _root_.proximal_gradient_trajectory_mem_interior_effective_domain (f := f) (g := g) (x := x) (L := L) (htraj := htraj) (k := k)
  | solve | apply _root_.proximal_gradient_trajectory_mem_interior_effective_domain <;> assumption

#print axioms recovered_4

def recovered_5
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    interior (effective_domain f) :=
  ⟨x k, proximal_gradient_trajectory_mem_interior_effective_domain htraj k⟩


example : @recovered_5 = @_root_.proximal_gradient_trajectory_iterate := rfl
#print axioms recovered_5
end


end


end Recovery_F_aaccc7de83947b5985bee707
