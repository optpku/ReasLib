import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_38d5e1879a15645c9a0c71eb



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Algorithm 8.2 is `source-facing` in the chapter descent-method API. Because the algorithm
allows an arbitrary subgradient choice at each iterate, the recursive owner below is the iterate
sequence generated from an index-dependent direction-selection rule `g : ℕ → E → E`; the source
conditions that these selected directions satisfy the Euclidean subgradient inequality at the
current iterate and that the stepsizes are positive are recorded separately by an admissibility
predicate. -/

/-  Algorithm 8.2: given an initial point `x0`, step sizes `t_k`, and an index-dependent rule `g`
that selects the current direction from the current iterate, the subgradient method generates the
iterates by the update `x^{k+1} = x^k - t_k g_k(x^k)`. -/

def recovered_0 (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := subgradient_method g t x0 k
      xk - t k • g k xk

-- Proof sketch: unfold the recursive definition of `subgradient_method` at `0`.
/-  The subgradient-method sequence starts at the prescribed initial point. -/

example : @recovered_0 = @_root_.subgradient_method := by
  funext E instAdd instNorm g t x0 k
  cases k <;> rfl
#print axioms recovered_0

theorem recovered_1 (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) :
    subgradient_method g t x0 0 = x0 := by
  first
  | exact _root_.subgradient_method_zero
  | solve | apply _root_.subgradient_method_zero <;> assumption

#print axioms recovered_1

theorem recovered_2 (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) (k : ℕ) :
    subgradient_method g t x0 (k + 1) =
      subgradient_method g t x0 k - t k • g k (subgradient_method g t x0 k) := by
  first
  | exact _root_.subgradient_method_succ
  | solve | apply _root_.subgradient_method_succ <;> assumption

#print axioms recovered_2
end

open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  A direction-selection rule is admissible for the subgradient method on `f` when, at each
iterate, the selected direction satisfies the Euclidean subgradient inequality for `f` at the
current iterate and the current stepsize is strictly positive. -/

def recovered_3
    (f : E → ℝ) (g : ℕ → E → E) (t : ℕ → ℝ) (x0 : E) : Prop :=
  ∀ k,
    let xk := subgradient_method g t x0 k;
    (∀ y, f y ≥ f xk + inner ℝ (g k xk) (y - xk)) ∧ 0 < t k

-- Proof sketch: unfold `subgradient_method_is_admissible`, set
-- `xk = subgradient_method g t x0 k`, and specialize the defining condition at the index `k`.
/-  Under the admissibility condition, the selected direction at iteration `k` satisfies the
Euclidean subgradient inequality for `f` at the current iterate. -/

example : @recovered_3 = @_root_.subgradient_method_is_admissible := rfl
#print axioms recovered_3

theorem recovered_4
    {f : E → ℝ} {g : ℕ → E → E} {t : ℕ → ℝ} {x0 : E}
    (h : subgradient_method_is_admissible f g t x0) (k : ℕ) :
    ∀ y,
      f y ≥
        f (subgradient_method g t x0 k) +
          inner ℝ (g k (subgradient_method g t x0 k))
            (y - subgradient_method g t x0 k) := by
  first
  | exact _root_.subgradient_method_subgradient_inequality
  | solve | apply _root_.subgradient_method_subgradient_inequality <;> assumption

#print axioms recovered_4

theorem recovered_5
    {f : E → ℝ} {g : ℕ → E → E} {t : ℕ → ℝ} {x0 : E}
    (h : subgradient_method_is_admissible f g t x0) (k : ℕ) :
    0 < t k := by
  exact _root_.subgradient_method_stepsize_pos (E := E) (f := f) (g := g) (t := t) (x0 := x0) h k

#print axioms recovered_5
end



end Recovery_F_38d5e1879a15645c9a0c71eb
