/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion

/-! # Functorial morphisms of big étale ringed topoi -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Big

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Postcomposition admits pointwise right Kan extensions of type-valued presheaves in
universe `u`. -/
instance map_op_hasPointwiseRightKanExtension_typeU (f : Y ⟶ X)
    (P : (Over Y)ᵒᵖ ⥤ Type u) :
    (Over.map f).op.HasPointwiseRightKanExtension P :=
  fun U ↦
    let t := mkInitialOfLeftAdjoint (Over.map f).op (Over.mapPullbackAdj f).op U
    ⟨⟨⟨coneOfDiagramInitial t (StructuredArrow.proj U (Over.map f).op ⋙ P),
      limitOfDiagramInitial t (StructuredArrow.proj U (Over.map f).op ⋙ P)⟩⟩⟩

/-- Postcomposition admits pointwise right Kan extensions of ring-valued presheaves. -/
instance map_op_hasPointwiseRightKanExtension_ringCat (f : Y ⟶ X)
    (P : (Over Y)ᵒᵖ ⥤ RingCat.{u}) :
    (Over.map f).op.HasPointwiseRightKanExtension P :=
  fun U ↦
    let t := mkInitialOfLeftAdjoint (Over.map f).op (Over.mapPullbackAdj f).op U
    ⟨⟨⟨coneOfDiagramInitial t (StructuredArrow.proj U (Over.map f).op ⋙ P),
      limitOfDiagramInitial t (StructuredArrow.proj U (Over.map f).op ⋙ P)⟩⟩⟩

/-- The forgetful functor on rings preserves the right Kan extensions used by `f_big`. -/
instance map_op_forgetRingCat_preservesRightKanExtensions (f : Y ⟶ X) :
    (forget RingCat.{u}).PreservesRightKanExtensions (Over.map f).op :=
  by
    intro P
    apply (config := { allowSynthFailures := true })
      Functor.preservesPointwiseRKEOfHasPointwiseAndPreservesPointwise
    intro U
    apply (config := { allowSynthFailures := true })
      Functor.preservesPointwiseRightKanExtensionAtOfPreservesLimit
    let t := mkInitialOfLeftAdjoint (Over.map f).op (Over.mapPullbackAdj f).op U
    exact @Functor.Initial.preservesLimit_of_comp _ _ _ _
      (Functor.fromPUnit.{0}
        (StructuredArrow.mk ((Over.mapPullbackAdj f).op.unit.app U) :
          StructuredArrow U (Over.map f).op))
      (Functor.initial_fromPUnit_of_isInitial t) _ _
      (StructuredArrow.proj U (Over.map f).op ⋙ P) _ _ (forget RingCat.{u})
      (by infer_instance)

end AlgebraicGeometry.AlgebraicSpace.Etale.Big
