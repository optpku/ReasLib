/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection

/-!
# Forgetting ring structure on the cotangent site

For an algebraic space `X` over `Spec Λ`, a sheaf of commutative rings on the
cotangent site of `X` is still a sheaf when regarded as a presheaf of rings.
On both the cotangent site and the small étale site of `X`, the underlying
presheaf of types of a sheaf of rings is also a sheaf.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Cotangent
variable (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ))

/-- Forgetting commutativity preserves sheaves on the cotangent site. -/
instance topology_hasSheafCompose_comm :
    (topology Λ X).HasSheafCompose (CategoryTheory.forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) := by
  infer_instance

/-- Forgetting ring structure preserves sheaves on the cotangent site. -/
instance topology_hasSheafCompose_forget :
    (topology Λ X).HasSheafCompose (CategoryTheory.forget RingCat.{u + 1}) := by
  infer_instance

/-- Forgetting ring structure preserves sheaves on the small étale site. -/
instance smallEtaleTopology_hasSheafCompose_forget :
    (smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget RingCat.{u + 1}) := by
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.Cotangent
