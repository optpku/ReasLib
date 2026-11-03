/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.WeilDivisor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.GenericSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.MeromorphicSection.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Transfer

/-!
# First Chern classes of integral fundamental cycles

The divisor of a regular meromorphic section of an invertible module gives a
class in the canonical Chow group in degree one less than the dimension.
This class is independent of the section. The construction uses the generic
fibre of the module on a good integral algebraic space; extending it to more
general ringed sites requires corresponding cycle and Chow group theories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 

end AlgebraicGeometry.AlgebraicSpace.Hom
