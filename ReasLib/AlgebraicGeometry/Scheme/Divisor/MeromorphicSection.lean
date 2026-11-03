/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.MeromorphicSection.RegularAt

/-!
# Weil divisors of nonzero meromorphic sections

A nonzero meromorphic section of an invertible module on a locally Noetherian integral scheme
has an intrinsic order along every prime divisor.  These orders define its Weil divisor and its
class modulo principal Weil divisors.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]

variable (X)

namespace nonzeroMeromorphicSectionWeilDivisorCoeff

end nonzeroMeromorphicSectionWeilDivisorCoeff

end AlgebraicGeometry.Scheme
