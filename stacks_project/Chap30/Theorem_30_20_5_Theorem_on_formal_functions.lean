/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.FormalFunctions
import StacksCheckRecall

/-!
# Theorem on formal functions

For a proper morphism to the spectrum of a Noetherian ring and a coherent sheaf,
the descended comparisons `Hom.cohomology f F p ⧸ I ^ n • ⊤ ⟶ cohomology I f F p n`
induce an isomorphism from the I-adic completion of `Hom.cohomology f F p` to the
inverse limit of the quotient cohomology tower, and this comparison is a
homeomorphism of the two limit topologies.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace IdealPowerCohomology
namespace Quotient

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/- Theorem 30.20.5 (Theorem on formal functions)
The canonical comparison from completed cohomology to the inverse limit of
ideal-power quotient cohomology is an isomorphism of modules. -/

end Quotient
end IdealPowerCohomology
end AlgebraicGeometry.Scheme.Hom
