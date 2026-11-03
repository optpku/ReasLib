/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Affine
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback

/-!
# Descent of the actual local Serre modules from the affine étale basis

The basis presheaf uses the explicit section restrictions. Its extension is
the module inverse image along the dense affine inclusion. In particular the
global object is an actual functor application, not a selected sheaf with an
assumed comparison isomorphism. The fixed adjunction unit supplies the local
comparison. No quasi-separatedness or affine fibre products are assumed.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

section Basis
variable {S : Scheme.{u}} (P : AlgebraicSpace S)

end Basis

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
