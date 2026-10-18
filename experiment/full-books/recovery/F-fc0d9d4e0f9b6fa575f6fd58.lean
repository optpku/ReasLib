import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_46
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fc0d9d4e0f9b6fa575f6fd58







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open InnerProductSpace (toDualMap)
open scoped Pointwise RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 6.46 is `source-facing`: the textbook statement computes the proximal operator of the
support function of a nonempty closed convex set. Domain sampling here points to the existing
`core/canonical` owners `support_function`, `σ[C]`, `prox[...]`, and Proposition 3.12's
complete-subset bridge `metricProjectionOfComplete`. The relevant supporting declarations are
Chapter 2's primal-space bridge `support_function_primal`, Proposition 3.12's projection
variational inequality `inner_sub_metricProjectionOfComplete_le_zero`,
Theorem 6.25's singleton bridge
`projection_mapping_eq_singleton_of_nonempty_closed_convex`, and Proposition 6.2.2's linear
proximal formula `prox_inner_eq_singleton_sub`. The primitive data are only the set `C` and its
nonempty/complete/convex hypotheses; the right-hand point `P_C (x / λ)` is derived from the owner
`metricProjectionOfComplete`, and the support-function term is the source-facing primal owner
`σ[C]`. The closed-subset-in-a-complete-space formulation is a downstream `bridge/view`
specialization obtained from `metricProjection`. -/

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

-- Proof sketch: let `p = metricProjection C (x / λ)` and `u = x - λ • p`.
-- Proposition 3.12 gives the projection
-- variational inequality `⟪u, w - p⟫ ≤ 0` for every `w ∈ C`, so `p` realizes the support
-- function at `u`. This identifies the proximal objective of `λ σ_C` at `u` with the proximal
-- objective of the linear functional `y ↦ ⟪y, λ • p⟫`, whose proximal map is the singleton `{u}`
-- by Proposition 6.2.2. The same linear lower bound then forces every minimizer of `λ σ_C` to
-- equal `u`.
/-  Theorem 6.46: prox of support functions. If `C` is a nonempty complete convex subset of a
real inner product space and `lam : PosReal` encodes a positive scalar `λ`, then the
proximal set of the scaled support function `λ σ_C` at `x` is the singleton containing
`x - λ P_C(x / λ)`, written in Lean using the canonical owners `σ[C]` and
`metricProjectionOfComplete`. The familiar
closed-subset-in-a-complete-space statement is the direct specialization obtained from
`metricProjection`. This is the chapter's set-valued rendering of the textbook identity
`prox_{λ σ_C}(x) = x - λ P_C(x / λ)`. -/

theorem recovered_0
    (lam : PosReal) (x : E) :
    prox[(((lam : ℝ) : EReal) • σ[C])] x =
      {x - (lam : ℝ) •
        (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex
          ((lam : ℝ)⁻¹ • x) : E)} := by
  first
  | exact _root_.prox_support_function_eq_singleton_sub_smul_metricProjection
  | exact _root_.prox_support_function_eq_singleton_sub_smul_metricProjection (lam := lam) (x := x)
  | solve | apply _root_.prox_support_function_eq_singleton_sub_smul_metricProjection <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_fc0d9d4e0f9b6fa575f6fd58
