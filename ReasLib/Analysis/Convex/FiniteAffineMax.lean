module
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

public section

universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type v}
variable {domain : Set E} {z : E → ℝ} {branches : Finset ι}
variable {affineBranch : ι → E →ᵃ[ℝ] ℝ}

private theorem convexOn_affine_branch (hdomain : Convex ℝ domain) (i : ι) : ConvexOn ℝ domain (affineBranch i) := by
  have hid : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have h := (hid.comp_affineMap (affineBranch i)).subset (by simp) hdomain
  exact h.congr (fun x hx ↦ rfl)

private theorem convexOn_finset_sup_affine_aux (hdomain : Convex ℝ domain) (hbranches : branches.Nonempty) :
    ConvexOn ℝ domain (fun x ↦ branches.sup' hbranches (fun i ↦ affineBranch i x)) := by
  classical
  induction hbranches using Finset.Nonempty.cons_induction with
  | singleton i => simpa using convexOn_affine_branch hdomain i
  | cons i s his hs ih =>
      have hsup : ConvexOn ℝ domain (fun x ↦ max (affineBranch i x) (s.sup' hs (fun j ↦ affineBranch j x))) := by
        apply (convexOn_affine_branch hdomain i).sup ih |>.congr
        intro x hx
        rfl
      refine hsup.congr fun x hx ↦ ?_
      have hcons : (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ affineBranch j x) = max (affineBranch i x) (s.sup' hs (fun j ↦ affineBranch j x)) := by
        simpa using (show (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ affineBranch j x) = (fun j ↦ affineBranch j x) i ⊔ s.sup' hs (fun j ↦ affineBranch j x) from Finset.sup'_cons hs (fun j ↦ affineBranch j x))
      exact hcons.symm

/-- An active branch of a finite affine supremum exists at every point of its domain. -/
theorem exists_mem_eq_finset_sup_affine (hbranches : branches.Nonempty)
    (hmax : ∀ x ∈ domain, z x = branches.sup' hbranches (fun i ↦ affineBranch i x))
    {x : E} (hx : x ∈ domain) :
    ∃ i ∈ branches, z x = affineBranch i x ∧ ∀ j ∈ branches, affineBranch j x ≤ affineBranch i x := by
  obtain ⟨i, hi, hsup⟩ := branches.exists_mem_eq_sup' hbranches (fun j ↦ affineBranch j x)
  refine ⟨i, hi, ?_, ?_⟩
  · calc z x = branches.sup' hbranches (fun j ↦ affineBranch j x) := hmax x hx
         _ = affineBranch i x := hsup
  · intro j hj
    rw [← hsup]
    exact Finset.le_sup' (fun k ↦ affineBranch k x) hj

/-- Every point of the domain has an affine branch attaining the finite supremum. -/
theorem exists_mem_eq_finset_sup_affine_on (hbranches : branches.Nonempty)
    (hmax : ∀ x ∈ domain, z x = branches.sup' hbranches (fun i ↦ affineBranch i x)) :
    ∀ x ∈ domain, ∃ i ∈ branches, z x = affineBranch i x ∧ ∀ j ∈ branches, affineBranch j x ≤ affineBranch i x := by
  intro x hx
  exact exists_mem_eq_finset_sup_affine hbranches hmax hx

/-- A finite supremum of affine real-valued maps is convex on a convex domain. -/
theorem convexOn_of_eq_finset_sup_affine (hbranches : branches.Nonempty)
    (hmax : ∀ x ∈ domain, z x = branches.sup' hbranches (fun i ↦ affineBranch i x))
    (hdomain : Convex ℝ domain) : ConvexOn ℝ domain z :=
  (convexOn_finset_sup_affine_aux hdomain hbranches).congr fun x hx ↦ (hmax x hx).symm

section InnerProduct

open scoped RealInnerProductSpace

/-- The maximum of a nonempty finite family of affine functions given by inner products
and constant offsets is convex on the whole space. -/
theorem convexOn_finset_sup_inner_add_const {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι] [Nonempty ι]
    (a : ι → E) (b : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun s ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ⟪s, a i⟫ + b i)) := by
  let branch (i : ι) : E →ᵃ[ℝ] ℝ :=
    (innerSL ℝ (a i)).toLinearMap.toAffineMap + AffineMap.const ℝ E (b i)
  refine convexOn_of_eq_finset_sup_affine (affineBranch := branch)
    Finset.univ_nonempty ?_ convex_univ
  intro s _
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  funext i
  change ⟪s, a i⟫ + b i = innerSL ℝ (a i) s + b i
  rw [innerSL_apply_apply, real_inner_comm s (a i)]

end InnerProduct
