import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_25
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_385a219fe4a2eaa9fadb3b4b





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

local notation "Pₛ" => metricProjection C hC_nonempty hC_closed hC_convex

/- Theorem 6.25 is `bridge/view`: the source-facing owner is the Chapter 6 set-valued projection
map `P[C]`, while under nonempty/closed/convex hypotheses the chapter's canonical point-valued
owner is Proposition 3.12's `metricProjection`. Domain sampling for this file uses the declarations

- `projection_mapping` / `mem_projection_mapping_iff` from Theorem 6.24,
- `metricProjection` / `norm_sub_metricProjection_eq_iInf` from Proposition 3.12,
- `norm_eq_iInf_iff_real_inner_le_zero` from the Hilbert projection API.

These show that the primitive data are exactly the set `C` and its nonempty/closed/convex
hypotheses; the point-valued projection is derived API and should be reused directly rather than
reconstructed through the indicator-function proximal route. -/

-- Proof sketch: let `p = metricProjection C x`. Proposition 3.12 gives directly that `p`
-- realizes the minimum distance to `C`, hence `p ∈ P[C] x`. The owner-level convex uniqueness
-- theorem `projection_mapping_subsingleton` from Theorem 6.24 then upgrades this membership to the
-- singleton identity.
/-  Theorem 6.25: first projection theorem. If `C` is a nonempty closed convex subset of a
complete real inner product space, then the projection set `P[C] x` is the singleton
containing the canonical metric projection `P_C(x)`. -/

theorem recovered_0
    (x : E) : P[C] x = {Pp[C, hC_nonempty, hC_closed, hC_convex] x} := by
  first
  | exact _root_.projection_mapping_eq_singleton_of_nonempty_closed_convex
  | exact _root_.projection_mapping_eq_singleton_of_nonempty_closed_convex (x := x)
  | solve | apply _root_.projection_mapping_eq_singleton_of_nonempty_closed_convex <;> assumption

#print axioms recovered_0
end



end Recovery_F_385a219fe4a2eaa9fadb3b4b
