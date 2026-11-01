import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Normed.StrongDual
import ReasLib.MergeRecovery.PrivateAccess

universe u

section

open Filter
open scoped Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Domain sampling for Proposition 14.3:
- `subdifferential` is the Chapter 3 `core/canonical` owner for the subgradient set `∂ h(x)`;
- `strongDualSubdifferential` is the topologized `bridge/view` needed only for the convergence of
  the sequence `a : ℕ → StrongDual ℝ E`;
- `is_subgradient_at_iff_forall_mem_effective_domain` is the primitive pointwise inequality API.

This proposition is `source-facing`: it says the graph of the subdifferential is sequentially
closed under strong-dual/space convergence. The public theorem surface should therefore use the
strong-dual bridge notation `∂ₛ h(x)` rather than the long raw owner name
`strongDualSubdifferential`, while the algebraic owner remains `∂ h(x)`. The textbook properness
and convexity hypotheses are redundant here: once `aₖ ∈ ∂ₛ h(bₖ)` is given,
lower semicontinuity is the only active assumption for passing to the limit. -/

private lemma source0_lowerSemicontinuous_value_le_liminf_along_sequence
    (h : E → EReal) (hclosed : LowerSemicontinuous h) {b : ℕ → E} {bBar : E}
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar ≤ Filter.liminf (fun k ↦ h (b k)) atTop := by
  -- Compare the neighborhood-filter liminf at `bBar` with the mapped sequence filter.
  calc
    h bBar ≤ Filter.liminf h (𝓝 bBar) := hclosed.le_liminf bBar
    _ ≤ Filter.liminf h (Filter.map b atTop) := Filter.liminf_le_liminf_of_le hb
    _ = Filter.liminf (fun k ↦ h (b k)) atTop := by
      rw [← Filter.liminf_comp]
      rfl

/- Helper for Proposition 14.3: the dual pairing term appearing in the subgradient inequality
converges in `EReal` along the limiting subgradient and base-point sequences. -/
lemma source0_pointwise_subgradient_bound_on_effective_domain
    (h : E → EReal) {x z : E} {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ h(x)) (hz : z ∈ effective_domain h) :
    h x + (((g (z - x) : ℝ) : EReal)) ≤ h z := by
  -- Rewrite the strong-dual bridge back to the owner subgradient inequality.
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain] at hg
  simpa [ge_iff_le] using hg.2 z hz

/- Helper for Proposition 14.3: an eventual upper bound by a constant forces the `liminf`
to stay below that constant. -/
theorem source0_mem_strongDualSubdifferential_of_tendsto_subgradient_sequences
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    aBar ∈ ∂ₛ h(bBar) := by
  -- Package the staged limit inequality back into the Chapter 3 subgradient API.
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨limit_basepoint_mem_effective_domain h hclosed a b hsub ha hb, ?_⟩
  intro z hz
  simpa [ge_iff_le] using
    limit_subgradient_inequality_on_effective_domain h hclosed a b
      (z := z) hsub ha hb hz

end
