import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_21
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b4050c46f98f8bb96e9c1827



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

open scoped BigOperators

noncomputable section

section

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]

/- Definition 8.21 is `source-facing`: the textbook introduces the full-history averaging rule
used in the dual projected subgradient method, with explicit normalized coefficients `μ_n^k`
built from the stepsizes `γ_n` and the norms `‖g(x^n)‖₂`. Domain sampling against the nearby
Chapter 8 weighted-average APIs (`projected_subgradient_stepsize_average_iterate`,
`projected_subgradient_strongly_convex_average_weight`) and mathlib's finite weighted-average
owner `Finset.centerMass` shows that the right public layer here is still the explicit textbook
coefficient family together with the resulting averaged iterate sequence, rather than a surrogate
package or existential interface. -/

/-  The full-history averaging coefficient `μ_n^k`, indexed by `n = 0, …, k`, is the normalized
weight obtained from `γ_n / ‖g n‖`. -/

def recovered_0 (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) (n : Fin (k + 1)) : ℝ :=
  (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖

-- Proof sketch: unfold `full_averaging_weight`; the value at `n` is definitionally the displayed
-- normalized quotient `(γ n / ‖g n‖) / ∑_{j=0}^k γ j / ‖g j‖`.
/-  Evaluating `full_averaging_weight γ g k` at `n` gives the textbook coefficient
`(γ_n / ‖g(x^n)‖₂) / ∑_{j=0}^k γ_j / ‖g(x^j)‖₂`, abstracted over the history `g`. -/

example : @recovered_0 = @_root_.full_averaging_weight := rfl
#print axioms recovered_0

theorem recovered_1
    (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) (n : Fin (k + 1)) :
    full_averaging_weight γ g k n =
      (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖ := by
  first
  | exact _root_.full_averaging_weight_eq
  | solve | apply _root_.full_averaging_weight_eq <;> assumption

#print axioms recovered_1

def recovered_2 (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) : ℕ → E :=
  fun k ↦ ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n

-- Proof sketch: unfold `full_averaging_sequence`; evaluation at `k` is definitionally the finite
-- sum of the prefix iterates `x^0, …, x^k` with coefficients `full_averaging_weight γ g k n`.
/-  Evaluating the full averaging sequence at `k` gives the weighted sum of the first `k + 1`
iterates with the coefficients `μ_n^k`. -/

example : @recovered_2 = @_root_.full_averaging_sequence := rfl
#print axioms recovered_2

theorem recovered_3
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) :
    full_averaging_sequence x γ g k =
      ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n := by
  first
  | exact _root_.full_averaging_sequence_apply
  | solve | apply _root_.full_averaging_sequence_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_b4050c46f98f8bb96e9c1827
