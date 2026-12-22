/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import Mathlib.Topology.Sheaves.CommRingCat
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Bounds
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Plus
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Minus
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower
public import ReasLib.CategoryTheory.Sites.BoundedCohomologyBasis
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasRinged
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.ModuleSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import Mathlib.CategoryTheory.Adjunction.Triple
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.CategoryTheory.Localization.Opposite
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # Unbounded quasi-coherent descent along fppf hypercoverings -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open Functor
open scoped Simplicial

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.QCohDerived

section DualWitness

universe c₁ c₂ c₃ v₁ v₂ v₃

/-- Opposite universal extension maps give the dual universal maps with their original components. -/
private def dualWitness {C : Type c₁} {D : Type c₂} {H : Type c₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]
    (L : C ⥤ D) (F : C ⥤ H) (T : D ⥤ H) (c : (L ⋙ T).op ⟶ F.op)
    (w : (Functor.RightExtension.mk (L := L.op) (F := F.op) T.op c).IsUniversal) :
    (Functor.LeftExtension.mk T c.removeOp).IsUniversal := by
  let lift (E : Functor.LeftExtension L F) : T ⟶ E.right :=
    (w.lift (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom))).removeOp
  have fac (E : Functor.LeftExtension L F) :
      c.removeOp ≫ Functor.whiskerLeft L (lift E) = E.hom := by
    ext A
    exact congrArg (fun t ↦ (t.app (Opposite.op A)).unop)
      (w.fac (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom)))
  refine IsInitial.ofUniqueHom (fun E ↦ StructuredArrow.homMk (lift E) (fac E)) ?_
  intro E m
  apply StructuredArrow.hom_ext
  have hm : Functor.whiskerLeft L.op (NatTrans.op m.right) ≫ c = (NatTrans.op E.hom) := by
    ext A
    exact congrArg (fun t ↦ (t.app A.unop).op) (StructuredArrow.w m)
  have h := w.hom_ext (hm.trans (w.fac
    (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom))).symm)
  ext A
  exact congrArg (fun t ↦ (t.app (Opposite.op A)).unop) h

end DualWitness

section RightModel

universe w uC vC uD vD wC wD h vH

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

end RightModel
section ExactModel

universe uC vC uD vD h vH

/-- An invertible localization comparison supplies explicit terminal extension maps. -/
private theorem leftOfIso {C : Type uC} {D : Type uD} {H : Type h}
    [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : C ⥤ H) (T : D ⥤ H) (e : L ⋙ T ≅ F) :
    T.IsLeftDerivedFunctor e.hom W := by
  let ff := Localization.fullyFaithfulWhiskeringLeft L W H
  refine ⟨⟨⟨IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk (ff.preimage (E.hom ≫ e.inv)) ?_)
    (fun E φ ↦ ?_)⟩⟩⟩
  · change ((whiskeringLeft _ _ _).obj L).map
      (ff.preimage (E.hom ≫ e.inv)) ≫ e.hom = E.hom
    rw [ff.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply CostructuredArrow.hom_ext
    apply ff.map_injective
    change whiskerLeft L φ.left = ((whiskeringLeft _ _ _).obj L).map
      (ff.preimage (E.hom ≫ e.inv))
    rw [ff.map_preimage]
    apply (cancel_mono e.hom).1
    have hφ : whiskerLeft L φ.left ≫ e.hom = E.hom := CostructuredArrow.w φ
    exact hφ.trans (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

end ExactModel

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial.QCohDerived
