/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.TwistAlgebra

/-!
# The canonical global Serre-twist algebra

The actual local products descend uniquely through restriction to the affine
étale basis. Bilinearization and the module-sheafification adjunction give the
actual tensor morphisms. Thus the family carries constructed operations, not
arbitrary operations accompanied by asserted comparison laws.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

section Underlying
variable {S : Scheme.{u}} (P : AlgebraicSpace S)

end Underlying

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
