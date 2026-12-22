/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph

/-!
# Differentials of a groupoid scheme

This module constructs the canonical morphism from the target pullback of the conormal sheaf of
the identity section to the relative differentials of the target map of a groupoid scheme.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.Differentials

/-- The target map followed by the identity section and source map is again the target map. -/
theorem target_comp_identity_comp_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    (G.t.left ≫ G.e.left) ≫ G.s.left = G.t.left := by
  have h_identity_source : G.e.left ≫ G.s.left = 𝟙 G.U.left := by
    simpa using congrArg Over.Hom.left G.identity_source
  simpa [Category.assoc] using congrArg (fun k ↦ G.t.left ≫ k) h_identity_source

/-- The groupoid identity law identifies the two relative-differentials objects used by the
identity-restriction comparison. -/
theorem identityRestrictionTransport_eq {S : Scheme.{u}} (G : GroupoidScheme S) :
    Ω[((G.t.left ≫ G.e.left) ≫ G.s.left).toShHom] = Ω[G.t.left.toShHom] := by
  simpa using congrArg (fun f ↦ Ω[f.toShHom]) (target_comp_identity_comp_source G)

/-- The transport from the relative differentials of `(t ≫ e) ≫ s` to those of `t`. -/
def identityRestrictionTransport {S : Scheme.{u}} (G : GroupoidScheme S) :
    Ω[((G.t.left ≫ G.e.left) ≫ G.s.left).toShHom] ⟶
      Ω[G.t.left.toShHom] :=
  eqToHom (identityRestrictionTransport_eq G)

end AlgebraicGeometry.GroupoidScheme.Differentials
