module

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

end ProbabilityTheory
