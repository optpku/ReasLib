module

public import Mathlib.Algebra.Order.Sub.Unbundled.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

public section

open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {I : Type u} [Preorder I]
variable {E : Type v} [MeasurableSpace E]

/-- A family of kernels `(κ_{s,t})` on one measurable space, indexed by strict inequalities
in a preorder, is consistent if it satisfies the Chapman–Kolmogorov law. For every
`r < s < t`, the kernel from `r` to `s` followed by the kernel from `s` to `t` is the
kernel from `r` to `t`. -/
@[expose] def IsConsistentKernelFamily (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E) : Prop :=
  ∀ ⦃r s t : I⦄ (hrs : r < s) (hst : s < t),
    κ hst ∘ₖ κ hrs = κ (hrs.trans hst)

namespace IsConsistentKernelFamily

variable {κ : ∀ ⦃s t : I⦄, s < t → Kernel E E}

/-- In a consistent kernel family, composing the transition from `r` to `s` with the transition
from `s` to `t` recovers the direct transition from `r` to `t`. -/
theorem comp_eq (hκ : IsConsistentKernelFamily κ) {r s t : I} (hrs : r < s) (hst : s < t) :
    κ hst ∘ₖ κ hrs = κ (hrs.trans hst) :=
  hκ hrs hst

end IsConsistentKernelFamily

/-- If an endokernel family `κ` satisfies the Chapman–Kolmogorov composition law
`κ t ∘ₖ κ s = κ (s + t)`, the time-difference kernels `κ (t - s)` form a consistent
family on strict time pairs `s < t`. -/
theorem IsConsistentKernelFamily.time_difference_of_chapman_kolmogorov
    {I : Type u} {E : Type v} [AddCommSemigroup I] [PartialOrder I] [ExistsAddOfLE I]
    [AddLeftMono I] [Sub I] [OrderedSub I] [MeasurableSpace E]
    (κ : I → Kernel E E)
    (hChapmanKolmogorov : ∀ s t : I, (κ t) ∘ₖ (κ s) = κ (s + t)) :
    IsConsistentKernelFamily (fun {s t} _ ↦ κ (t - s)) := by
  intro r s t hrs hst
  -- Specialize Chapman–Kolmogorov to the two adjacent time gaps.
  calc
    κ (t - s) ∘ₖ κ (s - r) = κ ((s - r) + (t - s)) := hChapmanKolmogorov (s - r) (t - s)
    -- Commute the two gap lengths so the standard subtraction identity applies.
    _ = κ ((t - s) + (s - r)) := by rw [add_comm]
    _ = κ (t - r) := by rw [tsub_add_tsub_cancel hst.le hrs.le]

end ProbabilityTheory
