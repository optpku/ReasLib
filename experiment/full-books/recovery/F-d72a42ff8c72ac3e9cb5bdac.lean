import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d72a42ff8c72ac3e9cb5bdac



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {ι : Type v}
variable [AddCommGroup E] [Module ℝ E]

/-
This item is `source-facing` at the Chapter 3 owner `subdifferential`. Domain sampling for the
weak max-rule API points to the following declarations:

* `is_subgradient_at` in `Definition_3_1` as the primitive predicate.
* `subdifferential` in `Definition_3_2` as the owner set-valued map.
* `convex_subdifferential` in `Definition_3_2` as the owner-level derived convexity needed to pass
  from the active union to its convex hull.
* `directional_derivative_iSup_eq_iSup_active_indices` in `Theorem_3_9` as the matching canonical
  active-index subtype for pointwise suprema.

The primitive data here is only the ambient subdifferential of the pointwise maximum; the active
index collection at `x` is derived data, so the public statement uses the canonical active-index
subtype directly rather than a separate wrapper owner. The theorem stays directly on the owner
declaration from `Definition_3_2` rather than depending on the later strong-dual bridge/view
files. Semantic recall via `lean_leansearch` did not expose a direct mathlib weak-max
subdifferential theorem, so the source-facing owner statement stays chapter-local; the canonical
Lean surface keeps only the genuinely used pointwise upper-bound hypothesis, because the active
index equality already identifies the branch value at `x` and `convex_subdifferential` already
provides the convex target needed for the convex-hull conclusion.
-/
recall subdifferential
recall convex_subdifferential

/-  Helper for Theorem 3.23: a subgradient on an active branch shows that `x` lies in the
effective domain of the ambient upper envelope `F`. -/

lemma recovered_0
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)) :
    x ∈ effective_domain F := by
  first
  | exact _root_.activeIndex_memEffectiveDomain_of_subgradient
  | exact _root_.activeIndex_memEffectiveDomain_of_subgradient (F := F) (f := f) (x := x) (i := i) (g := g) (hg := hg)
  | solve | apply _root_.activeIndex_memEffectiveDomain_of_subgradient <;> assumption

#print axioms recovered_0

lemma recovered_1
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)) :
    g ∈ ∂ F(x) := by
  first
  | exact _root_.activeBranchSubgradient_mem_subdifferential
  | exact _root_.activeBranchSubgradient_mem_subdifferential (F := F) (f := f) (x := x) (hupper := hupper) (i := i) (g := g) (hg := hg)
  | solve | apply _root_.activeBranchSubgradient_mem_subdifferential <;> assumption

#print axioms recovered_1

lemma recovered_2
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y) :
    (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) := by
  first
  | exact _root_.iUnion_activeBranchSubdifferential_subset_subdifferential
  | exact _root_.iUnion_activeBranchSubdifferential_subset_subdifferential (F := F) (f := f) (x := x) (hupper := hupper)
  | solve | apply _root_.iUnion_activeBranchSubdifferential_subset_subdifferential <;> assumption

#print axioms recovered_2

theorem recovered_3
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y) :
    convexHull ℝ (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) := by
  first
  | exact _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup
  | exact _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup (F := F) (f := f) (x := x) (hupper := hupper)
  | solve | apply _root_.convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup <;> assumption

#print axioms recovered_3
end



end Recovery_F_d72a42ff8c72ac3e9cb5bdac
