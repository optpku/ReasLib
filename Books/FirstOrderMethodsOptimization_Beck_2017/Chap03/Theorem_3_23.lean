module

public import ReasLib.Analysis.Convex.Subdifferential.Basic

@[expose] public section

universe u v

section

variable {E : Type u} {ι : Type v}
variable [AddCommGroup E] [Module ℝ E]

/- Helper for Theorem 3.23: a subgradient on an active branch shows that `x` lies in the
effective domain of the ambient upper envelope `F`. -/
#check (_root_.activeIndex_memEffectiveDomain_of_subgradient :
  ∀ (F : E → EReal) (f : ι → E → EReal) (x : E)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)),
    x ∈ effective_domain F)

/- Helper for Theorem 3.23: every subgradient of an active branch is a subgradient of the ambient
pointwise upper envelope `F`. -/
#check (_root_.activeBranchSubgradient_mem_subdifferential :
  ∀ (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)),
    g ∈ ∂ F(x))

/- Helper for Theorem 3.23: the union of the active branch subdifferentials is contained in the
ambient subdifferential. -/
#check (_root_.iUnion_activeBranchSubdifferential_subset_subdifferential :
  ∀ (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y),
    (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x))

/- Theorem 3.23: weak maximum rule of subdifferential calculus. If every branch `fᵢ` lies below
`F`, then the convex hull of the subdifferentials of the branches active at `x` is contained in
the subdifferential of `F` at `x`. -/
#check (_root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup :
  ∀ (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y),
    convexHull ℝ (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x))

end
