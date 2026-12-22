/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback

/-! # Represented-scheme pullback and topology-change comparison

The square of ordinary direct images has explicit section maps in both directions. Its
adjoint inverse-image comparison and the displayed cell resolutions supply the source-facing
comparison on derived quasi-coherent complexes.
-/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf.InternalModule
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

/-- The `Over S` morphism recovered from a morphism of algebraic spaces between schemes
over `S`. -/
def overHomOf {U V : Over S} (φ : ofOver U ⟶ ofOver V) : U ⟶ V :=
  Yoneda.fullyFaithful.preimage (φ : yoneda.obj U ⟶ yoneda.obj V)

/-- The scheme over `S` obtained by pulling an étale object of `ofOver U` back along `h.left`. -/
def ofOverSmallEtalePullbackOver {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) : Over S :=
  Over.mk (pullback.fst h.left (overHomOf W.hom).left ≫ V.hom)

/-- Compatibility of the fibre-product projection with the structure morphisms over `S`. -/
theorem ofOverSmallEtalePullbackHom_w {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    pullback.fst h.left (overHomOf W.hom).left ≫ V.hom =
      (ofOverSmallEtalePullbackOver h W).hom :=
  rfl

/-- The morphism over `S` given by the first projection of the scheme fibre product. -/
def ofOverSmallEtalePullbackHom {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    ofOverSmallEtalePullbackOver h W ⟶ V :=
  Over.homMk (pullback.fst h.left (overHomOf W.hom).left)
    (ofOverSmallEtalePullbackHom_w h W)

/-- Open restriction along a scheme morphism is a morphism of open-cover sites. -/
instance instIsMorphismOfSites_opensMap {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    IsMorphismOfSites (Opens.grothendieckTopology (Y : TopCat))
      (Opens.grothendieckTopology (X : TopCat)) (TopologicalSpace.Opens.map φ.base) :=
  inferInstance

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
