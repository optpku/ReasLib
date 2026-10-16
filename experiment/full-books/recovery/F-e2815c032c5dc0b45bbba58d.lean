import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e2815c032c5dc0b45bbba58d




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

noncomputable section

section

variable {E : Type u} {Ω : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 8.10 is `source-facing`: the textbook specifies the stochastic projected subgradient
iteration itself, not a packaged stochastic oracle. The canonical owner for the projection step is
the chapter map `metricProjection`, while the stochastic direction choice is most naturally modeled
pathwise by an `E`-valued sample rule `g : ℕ → C → Ω → E`. This keeps the public API on the
iterate sequence and avoids a noncanonical wrapper around the randomness. -/

/-  Algorithm 8.10: for a nonempty closed convex feasible set `C`, a feasible initial point `x0`,
stepsizes `t_k`, and a sample-indexed direction rule `g`, the stochastic projected subgradient
method generates the pathwise iterate sequence
`x^{k+1}(ω) = P_C (x^k(ω) - t_k g_k(x^k(ω), ω))`. -/

def recovered_0 (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (g : ℕ → C → Ω → E) (t : ℕ → ℝ) (x0 : C) : ℕ → Ω → C
  | 0 => fun _ ↦ x0
  | k + 1 =>
      let xk := stochastic_projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k
      fun ω ↦
        metricProjection C hC_nonempty hC_closed hC_convex
          ((xk ω : E) - t k • g k (xk ω) ω)

/-  A stepsize rule for the stochastic projected subgradient method is admissible when every
stepsize is strictly positive. -/

example : @recovered_0 = @_root_.stochastic_projected_subgradient_method := by
  funext E Omega instNorm instInner instComplete C hne hclosed hconvex g t x0 k
  cases k <;> rfl
#print axioms recovered_0

def recovered_1 (t : ℕ → ℝ) : Prop :=
  ∀ k, 0 < t k

/-  The ambient-space iterate sequence associated to
`stochastic_projected_subgradient_method`. This is the canonical bridge for objective values,
conditional expectations, and norm estimates, where the iterate is used as an `E`-valued random
variable rather than as a point of `C`. -/

example : @recovered_1 = @_root_.stochastic_projected_subgradient_stepsizes_positive := rfl
#print axioms recovered_1

abbrev recovered_2 (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (g : ℕ → C → Ω → E) (t : ℕ → ℝ) (x0 : C) : ℕ → Ω → E :=
  fun k ω ↦
    (stochastic_projected_subgradient_method
      C hC_nonempty hC_closed hC_convex g t x0 k ω : E)


example : @recovered_2 = @_root_.stochastic_projected_subgradient_method_iterate := rfl
#print axioms recovered_2
section

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (g : ℕ → C → Ω → E) (t : ℕ → ℝ) (x0 : C)

local notation "x[" k "]" =>
  stochastic_projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k

-- Proof sketch: unfold the recursive definition of `stochastic_projected_subgradient_method` at
-- `0`; the initial random iterate is the constant path with value `x0`.
/-  The stochastic projected-subgradient sequence starts from the prescribed feasible initial
point at every sample `ω`. -/

theorem recovered_3 (ω : Ω) :
    x[0] ω = x0 := by
  first
  | exact _root_.stochastic_projected_subgradient_method_zero
  | exact _root_.stochastic_projected_subgradient_method_zero (ω := ω)
  | solve | apply _root_.stochastic_projected_subgradient_method_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 (k : ℕ) (ω : Ω) :
    x[k + 1] ω =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((x[k] ω : E) - t k • g k (x[k] ω) ω) := by
  first
  | exact _root_.stochastic_projected_subgradient_method_succ
  | exact _root_.stochastic_projected_subgradient_method_succ (k := k) (ω := ω)
  | solve | apply _root_.stochastic_projected_subgradient_method_succ <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 :
    stochastic_projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 0 =
      fun _ ↦ (x0 : E) := by
  first
  | exact _root_.stochastic_projected_subgradient_method_iterate_zero
  | solve | apply _root_.stochastic_projected_subgradient_method_iterate_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 (k : ℕ) (ω : Ω) :
    stochastic_projected_subgradient_method_iterate
        C hC_nonempty hC_closed hC_convex g t x0 (k + 1) ω =
      metricProjection C hC_nonempty hC_closed hC_convex
        (stochastic_projected_subgradient_method_iterate
          C hC_nonempty hC_closed hC_convex g t x0 k ω -
          t k • g k (x[k] ω) ω) := by
  first
  | exact _root_.stochastic_projected_subgradient_method_iterate_succ
  | exact _root_.stochastic_projected_subgradient_method_iterate_succ (k := k) (ω := ω)
  | solve | apply _root_.stochastic_projected_subgradient_method_iterate_succ <;> assumption

#print axioms recovered_6

theorem recovered_7
    (h : stochastic_projected_subgradient_stepsizes_positive t) (k : ℕ) :
    0 < t k := by
  first
  | exact _root_.stochastic_projected_subgradient_stepsize_pos
  | exact _root_.stochastic_projected_subgradient_stepsize_pos (h := h) (k := k)
  | solve | apply _root_.stochastic_projected_subgradient_stepsize_pos <;> assumption

#print axioms recovered_7
end

end


end


end Recovery_F_e2815c032c5dc0b45bbba58d
