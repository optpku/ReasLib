/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.SmallCarrierUniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.DerivedAdeq.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift

/-!
# Pullback of sections over an étale object

Given a morphism `f : T ⟶ S`, a scheme module `F` on `S`, and an étale object
`U` over `S`, `GeometricSections.sectionUnit` pulls sections of `F` over `U`
back to sections over the fiber product `U ×ₛ T` of the module pulled back from
`T`. The construction pulls sections along the projection to `U`, then uses
commutativity of the fiber-product square and compatibility of module pullback
with composition to express the result using the projection to `T`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.StandardTopology
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.AssociatedModule
open CategoryTheory.Functor

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.ModuleComparison

namespace GeometricSections

/-- Pull scheme-module sections through the actual fiber-product projections. -/
def sectionUnit {S T : Scheme.{u}} (f : T ⟶ S) (F : S.Modules)
    (U : S.Etale) :
    Scheme.Modules.globalSections ((Scheme.Modules.pullback U.hom).obj F) ⟶
      Scheme.Modules.globalSections
        ((Scheme.Modules.pullback (pullback.snd U.hom f)).obj
          ((Scheme.Modules.pullback f).obj F)) :=
  let condition : pullback.fst U.hom f ≫ U.hom = pullback.snd U.hom f ≫ f :=
    pullback.condition
  Scheme.Modules.globalSectionsPullbackComp (pullback.fst U.hom f) U.hom F ≫
    eqToHom (congrArg (fun g ↦ Scheme.Modules.globalSections
      ((Scheme.Modules.pullback g).obj F)) condition) ≫
    Scheme.Modules.globalSectionsMap
      ((Scheme.Modules.pullbackComp (pullback.snd U.hom f) f).inv.app F)

end GeometricSections

end AlgebraicGeometry.Scheme.Etale.ModuleComparison
