/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.Support
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.FiberComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# The Quot functor map along an open immersion

An open immersion `j : X ⟶ Y` of algebraic spaces over `B` induces a comparison
`X_T ⟶ Y_T` on fibres and a natural transformation
`quot (j ≫ y) (j^* G) ⟶ quot y G`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X Y B : AlgebraicSpace S}

/-- The comparison `X_T ⟶ Y_T` induced by `j : X ⟶ Y` over `B`. -/
def openFiberComparison (j : X ⟶ Y) (y : Y ⟶ B) (σ : SchemeOver B) :
    fiber (j ≫ y) σ ⟶ fiber y σ :=
  pullback.map (j ≫ y) σ.hom y σ.hom j
    (𝟙 ((ofOverFunctor S).obj σ.left)) (𝟙 B) (Category.comp_id (j ≫ y))
    ((Category.comp_id σ.hom).trans (Category.id_comp σ.hom).symm)

/-- The fibre comparison commutes with the projections to `X` and `Y`. -/
theorem openFiberComparison_fst (j : X ⟶ Y) (y : Y ⟶ B) (σ : SchemeOver B) :
    openFiberComparison j y σ ≫ pullback.fst y σ.hom =
      pullback.fst (j ≫ y) σ.hom ≫ j :=
  pullback.lift_fst _ _ _

/-- The fibre comparison commutes with the projections to the test scheme. -/
theorem openFiberComparison_snd (j : X ⟶ Y) (y : Y ⟶ B) (σ : SchemeOver B) :
    openFiberComparison j y σ ≫ pullback.snd y σ.hom =
      pullback.snd (j ≫ y) σ.hom ≫ 𝟙 ((ofOverFunctor S).obj σ.left) :=
  pullback.lift_snd _ _ _

/-- The fibre comparison is the map of pullbacks induced by `j` and the identity
on the test scheme. -/
theorem openFiberComparison_spec (j : X ⟶ Y) (y : Y ⟶ B) (σ : SchemeOver B) :
    openFiberComparison j y σ ≫ pullback.fst y σ.hom =
        pullback.fst (j ≫ y) σ.hom ≫ j ∧
      openFiberComparison j y σ ≫ pullback.snd y σ.hom =
        pullback.snd (j ≫ y) σ.hom :=
  ⟨openFiberComparison_fst j y σ,
    (openFiberComparison_snd j y σ).trans
      (Category.comp_id (pullback.snd (j ≫ y) σ.hom))⟩

/-- A morphism of `Type (u + 1)` functors on schemes over `B` is an open
immersion when it is relatively representable with respect to `uliftYoneda` and
every represented pullback is an open immersion of schemes. -/
def IsOpenImmersionOnSchemesOver {F G : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)}
    (φ : F ⟶ G) : Prop :=
  let P : MorphismProperty (SchemeOver B) :=
    fun _ _ h ↦ AlgebraicGeometry.IsOpenImmersion h.left.left
  P.relative uliftYoneda.{u + 1} φ

end AlgebraicGeometry.AlgebraicSpace.Quot
