import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bf55a25edd5e3811ba5a044e



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

open scoped BigOperators

noncomputable section

section

variable {E : Type u}

/-  A feasible point `x0 : C` canonically witnesses that the feasible set `C` is nonempty. -/

theorem recovered_0 {C : Set E} (x0 : C) : C.Nonempty := by
  exact ⟨x0.val, x0.property⟩

#print axioms recovered_0
abbrev set_nonempty_of_mem := @recovered_0
end

section

variable {E : Type u} {Ω : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Source-facing note: the textbook specializes the stochastic projected subgradient method to a
finite-sum objective by sampling one component index `i_k` and then using one subgradient of the
sampled summand in the projected update. The canonical owner remains the stochastic iterate
sequence `stochastic_projected_subgradient_method` from Algorithm 8.10, while the new data are
the finite-sum bound constant `L̃_f`, the corresponding textbook stepsize, and the sampled
component-subgradient rule. The public API therefore keeps the sampled index process explicit and
realizes the algorithm as a thin specialization of that existing owner. -/

/-  The finite-sum stochastic subgradient bound constant
`L̃_f = √m * √(∑ i, L_i^2)` from Algorithm 8.12. -/

def recovered_1 {m : ℕ} (L : Fin m → ℝ) : ℝ :=
  Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, L i ^ (2 : ℕ))

/-  The textbook stepsize `√(2 Θ m) / (L̃_f √(k + 1))` used in Algorithm 8.12. -/

example : @recovered_1 = @_root_.finite_sum_stochastic_subgradient_bound_constant := rfl
#print axioms recovered_1

def recovered_2 {m : ℕ}
    (Θ : ℝ) (L : Fin m → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * Θ * (m : ℝ)) /
    (finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (k + 1 : ℝ))

/-  The named Algorithm 8.12 stepsize is exactly the textbook formula
`√(2 Θ m) / (L̃_f √(k + 1))`. -/

example : @recovered_2 = @_root_.finite_sum_stochastic_projected_subgradient_stepsize := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 {m : ℕ}
    (Θ : ℝ) (L : Fin m → ℝ) (k : ℕ) :
    finite_sum_stochastic_projected_subgradient_stepsize Θ L k =
      Real.sqrt (2 * Θ * (m : ℝ)) /
        (finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (k + 1 : ℝ)) := by
  first
  | exact _root_.finite_sum_stochastic_projected_subgradient_stepsize_eq
  | exact _root_.finite_sum_stochastic_projected_subgradient_stepsize_eq (m := m) (Θ := Θ) (L := L) (k := k)
  | solve | apply _root_.finite_sum_stochastic_projected_subgradient_stepsize_eq <;> assumption

#print axioms recovered_3

abbrev recovered_4 {m : ℕ} (C : Set E)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (L : Fin m → ℝ) (i : ℕ → Ω → Fin m) (g : ℕ → C → Fin m → E) (x0 : C) :
    ℕ → Ω → C :=
  stochastic_projected_subgradient_method C (set_nonempty_of_mem x0) hC_closed hC_convex
    (fun k x ω ↦ g k x (i k ω))
    (finite_sum_stochastic_projected_subgradient_stepsize Θ L)
    x0


example : @recovered_4 = @_root_.finite_sum_stochastic_projected_subgradient_method := rfl
#print axioms recovered_4
section

variable {m : ℕ}
variable (C : Set E) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (Θ : ℝ) (L : Fin m → ℝ) (i : ℕ → Ω → Fin m) (g : ℕ → C → Fin m → E) (x0 : C)

local notation "x[" k "]" =>
  finite_sum_stochastic_projected_subgradient_method
    C hC_closed hC_convex Θ L i g x0 k

-- Proof sketch: specialize `stochastic_projected_subgradient_method_zero` from Algorithm 8.10 to
-- the sampled component direction `fun k x ω ↦ g k x (i k ω)` and the textbook stepsize rule.
/-  The finite-sum stochastic projected-subgradient sequence starts from the prescribed feasible
initial point at every sample `ω`. -/

@[simp] theorem recovered_5 (ω : Ω) :
    x[0] ω = x0 := by
  first
  | exact _root_.finite_sum_stochastic_projected_subgradient_method_zero
  | exact _root_.finite_sum_stochastic_projected_subgradient_method_zero (ω := ω)
  | solve | apply _root_.finite_sum_stochastic_projected_subgradient_method_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 (k : ℕ) (ω : Ω) :
    x[k + 1] ω =
      metricProjection C (set_nonempty_of_mem x0) hC_closed hC_convex
        (x[k] ω -
          (Real.sqrt (2 * Θ * (m : ℝ)) /
              (finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (k + 1 : ℝ))) •
            g k (x[k] ω) (i k ω)) := by
  first
  | exact _root_.finite_sum_stochastic_projected_subgradient_method_succ
  | exact _root_.finite_sum_stochastic_projected_subgradient_method_succ (k := k) (ω := ω)
  | solve | apply _root_.finite_sum_stochastic_projected_subgradient_method_succ <;> assumption

#print axioms recovered_6
end

end


end


end Recovery_F_bf55a25edd5e3811ba5a044e
