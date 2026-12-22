/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.AffineRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# The cotangent topology and sheafification

The projection that forgets the polynomial affine target of a presentation
induces a Grothendieck topology on the category of presentations from the
small étale topology. With this topology, presheaves valued in commutative
rings in the successor universe admit sheafification.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ))

/-- The topology on polynomial affine presentations inherited from the small étale site. -/
abbrev topology : GrothendieckTopology (category Λ X) :=
  (forget Λ X).inheritedTopology (smallEtaleTopology X)

/-- The cotangent topology is the inherited topology of the projection to étale charts. -/
theorem topology_eq : topology Λ X = (forget Λ X).inheritedTopology (smallEtaleTopology X) := rfl

/-- Commutative rings in the successor universe admit sheafification on the cotangent site. -/
instance topology_hasSheafify : HasSheafify (topology Λ X) CommRingCat.{u + 1} := by
  exact PullbackFactory.CoefficientSheafification.commRing (topology Λ X)

end AlgebraicGeometry.AlgebraicSpace.Cotangent
