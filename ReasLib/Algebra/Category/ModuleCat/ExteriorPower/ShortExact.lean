/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Determinant.ExteriorPower
public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.CochainComplex.TwoTerm
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.GradedProjection
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Product coordinates and exterior powers for short exact sequences

For a split short exact sequence `A ⟶ B ⟶ C` of modules, a map into `B` and
its composite into `C` determine a map into `A × C`. Its first component is
obtained by applying the splitting retraction. The splitting isomorphism
`A × C ≅ B` carries this pair of components back to the original map.

The file also shows that a cokernel projection induces a surjection on exterior
powers in every degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Module.Determinant TensorProduct

noncomputable section

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (ModuleCat.{v} R)} {N : ModuleCat.{v} R}

/-- The map from the differential source to the product model of a split short exact row. -/
noncomputable def exteriorComparisonProductLift (s : S.Splitting)
    (dL : N ⟶ S.X₂) (dM : N ⟶ S.X₃) :
    N ⟶ ModuleCat.of R (S.X₁ × S.X₃) :=
  ModuleCat.ofHom (LinearMap.prod (s.r.hom.comp dL.hom) dM.hom)

/-- The split-product lift followed by the product-to-middle isomorphism recovers the middle
differential in a commuting square. -/
theorem exteriorComparisonProductLift_comp (s : S.Splitting)
    (dL : N ⟶ S.X₂) (dM : N ⟶ S.X₃) (hcomm : dL ≫ S.g = dM) :
    exteriorComparisonProductLift s dL dM ≫ s.prodIso.hom = dL := by
  have hfst : s.prodIso.inv ≫ ModuleCat.ofHom (LinearMap.fst R S.X₁ S.X₃) = s.r := by
    change biprod.lift s.r S.g ≫ (ModuleCat.biprodIsoProd S.X₁ S.X₃).hom ≫
      ModuleCat.ofHom (LinearMap.fst R S.X₁ S.X₃) = s.r
    have hf : (ModuleCat.biprodIsoProd S.X₁ S.X₃).hom ≫
        ModuleCat.ofHom (LinearMap.fst R S.X₁ S.X₃) = biprod.fst := by
      rw [← cancel_epi (ModuleCat.biprodIsoProd S.X₁ S.X₃).inv]
      simp
    rw [hf, biprod.lift_fst]
  have hsnd : s.prodIso.inv ≫ ModuleCat.ofHom (LinearMap.snd R S.X₁ S.X₃) = S.g := by
    change biprod.lift s.r S.g ≫ (ModuleCat.biprodIsoProd S.X₁ S.X₃).hom ≫
      ModuleCat.ofHom (LinearMap.snd R S.X₁ S.X₃) = S.g
    have hf : (ModuleCat.biprodIsoProd S.X₁ S.X₃).hom ≫
        ModuleCat.ofHom (LinearMap.snd R S.X₁ S.X₃) = biprod.snd := by
      rw [← cancel_epi (ModuleCat.biprodIsoProd S.X₁ S.X₃).inv]
      simp
    rw [hf, biprod.lift_snd]
  apply (cancel_mono s.prodIso.inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((ModuleCat.Hom.hom (exteriorComparisonProductLift s dL dM)) x : S.X₁ × S.X₃) =
    (ModuleCat.Hom.hom (dL ≫ s.prodIso.inv) x : S.X₁ × S.X₃)
  apply Prod.ext
  · have hcomp : exteriorComparisonProductLift s dL dM ≫
        ModuleCat.ofHom (LinearMap.fst R S.X₁ S.X₃) =
        dL ≫ s.prodIso.inv ≫ ModuleCat.ofHom (LinearMap.fst R S.X₁ S.X₃) := by
      rw [← Category.assoc, Category.assoc, hfst]
      rfl
    exact ConcreteCategory.congr_hom hcomp x
  · have hcomp : exteriorComparisonProductLift s dL dM ≫
        ModuleCat.ofHom (LinearMap.snd R S.X₁ S.X₃) =
        dL ≫ s.prodIso.inv ≫ ModuleCat.ofHom (LinearMap.snd R S.X₁ S.X₃) := by
      rw [← Category.assoc, Category.assoc, hsnd, hcomm]
      rfl
    exact ConcreteCategory.congr_hom hcomp x

/-- The exterior-power map induced by a cokernel projection is surjective. -/
theorem cokernelExteriorPower_surjective (dL : N ⟶ S.X₂) (p : ℕ) :
    Function.Surjective (ModuleCat.exteriorPower.map (cokernel.π dL) p) := by
  exact _root_.exteriorPower.map_surjective
    ((ModuleCat.epi_iff_surjective (cokernel.π dL)).mp inferInstance)

end CategoryTheory.ShortComplex.ShortExact

end
