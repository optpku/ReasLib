/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientEquivalence

/-! # Reindexing algebraic-space cotangent complexes on an enlarged étale site -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open HomologicalComplex ComplexShape
open SheafOfModules.RingedSite
open scoped Simplicial

set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent.SiteTransport

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- The topology on the enlarged small étale site induced by the forgetful equivalence. -/
abbrev siteTopology : GrothendieckTopology (AsSmall.{u + 1} (smallEtaleSite X)) :=
  (AsSmall.down.{u, u + 1, u + 1}).inducedTopology (smallEtaleTopology X)

/-- The forgetful functor of the enlarged site is an equivalence. -/
instance down_isEquivalence :
    (AsSmall.down.{u, u + 1, u + 1} (C := smallEtaleSite X)).IsEquivalence :=
  inferInstanceAs ((AsSmall.equiv.{u, u + 1, u + 1}
    (C := smallEtaleSite X)).inverse.IsEquivalence)

/-- The enlarged site is a dense presentation of the native étale site. -/
instance down_isDenseSubsite :
    (AsSmall.equiv.{u, u + 1, u + 1} (C := smallEtaleSite X)).inverse.IsDenseSubsite
      (siteTopology X) (smallEtaleTopology X) := by
  change (AsSmall.down.{u, u + 1, u + 1}).IsDenseSubsite
    ((AsSmall.down.{u, u + 1, u + 1}).inducedTopology (smallEtaleTopology X))
    (smallEtaleTopology X)
  infer_instance

/-- Reindexing commutative-ring sheaves on the enlarged étale site preserves coefficients. -/
def ringReindex : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1} ⥤
    Sheaf (siteTopology X) CommRingCat.{u + 1} :=
  ((AsSmall.equiv.{u, u + 1, u + 1} :
    smallEtaleSite X ≌ AsSmall.{u + 1} (smallEtaleSite X)).sheafCongr
    (smallEtaleTopology X) (siteTopology X) CommRingCat.{u + 1}).functor

/-- Evaluation sends each enlarged-site generator to the native generator of the same section. -/
private def freeCompare (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) :
    CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj ((ringReindex X).obj A)
        ((Under.post (ringReindex X)).obj B) ⟶
      (Under.post (ringReindex X)).obj (CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj A B) :=
  CategoryTheory.Sheaf.FreeAlgebra.evaluation
    ((Under.post (ringReindex X)).obj (CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj A B)) _
    (ObjectProperty.homMk
      ((AsSmall.down.{u, u + 1, u + 1}).op.whiskerLeft
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator A B).hom))

/-- The enlarged free-algebra comonad endofunctor. -/
private abbrev enlargedFree (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :=
  (SheafOfModules.RingedSite.CotangentComplex.freeForgetAdjunction
    ((ringReindex X).obj A)).toComonad.toFunctor

/-- Iterated free-algebra comparison starts at the identity and evaluates unchanged generators. -/
private def resolutionIter (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) : (k : ℕ) →
    ((Endofunctor.iterate (enlargedFree X A) k).obj ((Under.post (ringReindex X)).obj B) ⟶
      (Under.post (ringReindex X)).obj ((Endofunctor.iterate (freeForgetEndo A) k).obj B)) :=
  Nat.rec (𝟙 _) (fun k cmp ↦
    (enlargedFree X A).map cmp ≫
      freeCompare X A ((Endofunctor.iterate (freeForgetEndo A) k).obj B))

end AlgebraicGeometry.AlgebraicSpace.Cotangent.SiteTransport
