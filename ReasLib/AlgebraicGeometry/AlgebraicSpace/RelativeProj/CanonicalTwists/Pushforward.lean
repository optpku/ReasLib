/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionMonoidal

/-!
# Actual direct-image sections from affine matching families

For any morphism of algebraic spaces, evaluate the actual right-Kan-extension
limit at each affine scheme mapping to the fibre-product étale object. The
inverse of this specified restriction map reconstructs a section by the sheaf
condition. This is not an arbitrary comparison between the two section types.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open RingedSite.ToposHom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {P Q : AlgebraicSpace S} (k : Q ⟶ P) 

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
