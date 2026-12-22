/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Etale.Family
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf

/-!
# Covering lifts of 1-morphisms of groupoid fibrations

A 1-morphism `f : X ⟶ Y` of categories fibred in groupoids over `(Sch/S)_fppf`
admits a `τ`-covering lift of an object `y` of `Y` when some `τ`-covering of
the scheme over which `y` lives has objects of `X` whose images under `f` are
`2`-isomorphic to the restrictions of `y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace existsCoveringLift

/-- Membership of an indexed family in the fppf precoverage is the scheme-level
`FppfCovering` predicate. -/
theorem fppfCovering {S : Scheme.{u}} {U : Over S} {ι : Type u}
    (family : ι → Over U.left) :
    Presieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom) ∈
        StandardTopology.fppf.precoverage.coverings U.left ↔
      Scheme.FppfCovering family :=
  Iff.rfl

/-- Membership of an indexed family in the étale precoverage is the scheme-level
`EtaleCovering` predicate. -/
theorem etaleCovering {S : Scheme.{u}} {U : Over S} {ι : Type u}
    (family : ι → Over U.left) :
    Presieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom) ∈
        StandardTopology.etale.precoverage.coverings U.left ↔
      Scheme.EtaleCovering family :=
  Iff.rfl

end existsCoveringLift

end AlgebraicGeometry.Groupoids.Hom
