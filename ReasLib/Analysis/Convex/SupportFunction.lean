module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Support function

The support function of a set in a real vector space, its primal realization on a real inner
product space, and the invariance of the primal support function under topological closure and
convex hull.
-/

universe u

open InnerProductSpace (toDualMap)

@[expose] public section

namespace SupportFunction

section Dual

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The support function of a set `C` in a real vector space `E`, the extended-real-valued
function on the dual space `Module.Dual ℝ E` that sends a dual vector `y` to the supremum of the
pairings `y x` over `x ∈ C`. -/
noncomputable def support_function (C : Set E) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup ((fun x : E ↦ (y x : EReal)) '' C)

/-- Evaluating the support function of `C` at a dual vector `y` gives the supremum of the
pairings `y x` over `x ∈ C`. -/
@[simp]
lemma support_function_apply (C : Set E) (y : Module.Dual ℝ E) :
    support_function C y = sSup ((fun x : E ↦ (y x : EReal)) '' C) :=
  rfl

end Dual

section Primal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal support function of a set `C` in a real inner product space, obtained by
evaluating the support function along the Riesz map `toDualMap ℝ E`. -/
noncomputable abbrev support_function_primal (C : Set E) : E → EReal :=
  fun x ↦ support_function C (toDualMap ℝ E x)

/-- Evaluating the primal support function of `C` at `x` is the support function of `C` at the
dual vector corresponding to `x`. -/
@[simp]
theorem support_function_primal_apply (C : Set E) (x : E) :
    support_function_primal C x = support_function C (toDualMap ℝ E x) :=
  rfl

/-- The primal support function equals the supremum of the inner-product pairings with the points
of the set. -/
theorem support_function_eq_sSup (C : Set E) (x : E) :
    support_function_primal C x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C) := by
  simp [support_function_primal, support_function_apply]

/-- Replacing a set by its topological closure does not change its primal support function. -/
lemma support_function_eq_support_function_closure (A : Set E) :
    support_function_primal A = support_function_primal (closure A) := by
  ext x
  rw [support_function_eq_sSup, support_function_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    exact le_sSup ⟨y, subset_closure hyA, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    let f : E → EReal := fun z ↦ (inner ℝ x z : EReal)
    have hf_cont : Continuous f := by
      simpa [f, InnerProductSpace.toDualMap_apply_apply] using
        (continuous_coe_real_ereal.comp (toDualMap ℝ E x).continuous)
    have hsubset : f '' A ⊆ Set.Iic (sSup (f '' A)) := by
      rintro _ ⟨z, hzA, rfl⟩
      exact le_sSup (Set.mem_image_of_mem f hzA)
    have hclosure :
        closure (f '' A) ⊆ Set.Iic (sSup (f '' A)) :=
      closure_minimal hsubset isClosed_Iic
    have hy_mem : f y ∈ closure (f '' A) := by
      exact (image_closure_subset_closure_image hf_cont) ⟨y, hyA, rfl⟩
    exact hclosure hy_mem

/-- Pointwise rewriting companion for closure invariance of the primal support function. -/
@[simp]
theorem support_function_closure_apply (A : Set E) (x : E) :
    support_function_primal (closure A) x = support_function_primal A x := by
  simpa [closure_closure] using
    congrArg (fun f : E → EReal ↦ f x) (support_function_eq_support_function_closure A).symm

/-- Replacing a set by its convex hull does not change its primal support function. -/
lemma support_function_eq_support_function_convexHull (A : Set E) :
    support_function_primal A = support_function_primal (convexHull ℝ A) := by
  ext x
  rw [support_function_eq_sSup, support_function_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    exact le_sSup ⟨y, subset_convexHull ℝ A hyA, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    have hconv :
        ConvexOn ℝ (Set.univ : Set E) (fun z : E ↦ inner ℝ x z) := by
      simpa [InnerProductSpace.toDualMap_apply_apply] using
        LinearMap.convexOn (toDualMap ℝ E x).toLinearMap
          (convex_univ : Convex ℝ (Set.univ : Set E))
    obtain ⟨z, hzA, hzmax⟩ :=
      hconv.exists_ge_of_mem_convexHull (Set.subset_univ A) hyA
    exact
      (show (inner ℝ x y : EReal) ≤ (inner ℝ x z : EReal) from by
        exact_mod_cast hzmax).trans <|
        le_sSup ⟨z, hzA, rfl⟩

/-- Pointwise rewriting companion for convex-hull invariance of the primal support function. -/
@[simp]
theorem support_function_convexHull_apply (A : Set E) (x : E) :
    support_function_primal (convexHull ℝ A) x = support_function_primal A x := by
  simpa [(convex_convexHull ℝ A).convexHull_eq] using
    congrArg (fun f : E → EReal ↦ f x) (support_function_eq_support_function_convexHull A).symm

end Primal

end SupportFunction

end
