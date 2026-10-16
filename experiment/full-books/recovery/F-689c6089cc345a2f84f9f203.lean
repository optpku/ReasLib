import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_21
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_689c6089cc345a2f84f9f203



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

local notation "Pₛ" => metricProjection C hC_nonempty hC_closed hC_convex
local notation "P" => fun x ↦ (Pₛ x : E)

/- Proposition 3.21 is `source-facing`: it states the fixed-point property of the metric
projection along the outward ray from `P_C x` through `x`. Its owner abstraction is the chapter
metric projection `metricProjection` from Proposition 3.12, and the only derived ingredient needed
here is the Hilbert-space variational inequality supplied by
`norm_eq_iInf_iff_real_inner_le_zero`. -/

-- Proof sketch: the projection point `P_C x` satisfies the variational inequality
-- `⟪x - P_C x, w - P_C x⟫ ≤ 0` for every `w ∈ C`. Multiplying by `λ ≥ 0` shows the same
-- inequality for `y = P_C x + λ • (x - P_C x)`, so `P_C x` is also a minimizer of the distance
-- from `y` to `C`. Comparing this minimizer with the chosen metric projection `P_C y` and using
-- the same variational inequality for both points forces `P_C y = P_C x`.
/-  Proposition 3.21: if `C` is a nonempty closed convex subset of a complete real inner product
space, then every point on the ray `P_C x + λ (x - P_C x)` with `λ ≥ 0` has the same metric
projection onto `C` as `x`. -/

theorem recovered_0 (x : E) (lam : ℝ) (hlam : 0 ≤ lam) :
    P (P x + lam • (x - P x)) = P x := by
  first
  | exact _root_.metricProjection_add_smul_sub_metricProjection_eq
  | exact _root_.metricProjection_add_smul_sub_metricProjection_eq (x := x) (lam := lam) (hlam := hlam)
  | solve | apply _root_.metricProjection_add_smul_sub_metricProjection_eq <;> assumption

#print axioms recovered_0
end



end Recovery_F_689c6089cc345a2f84f9f203
