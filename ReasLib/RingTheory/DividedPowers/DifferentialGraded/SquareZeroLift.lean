/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Derivation.SquareZero
public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Semilinear
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation.Quotient
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NonnegativeModel
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.OfPredifferential
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.ShiftedHomology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Predifferential
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.BaseChange
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Free
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Quotient
public import ReasLib.RingTheory.RingHom.SquareZero.Quotient

/-!
# Lifting divided-power differentials over principal square-zero extensions

A lift of a free divided-power chain algebra carries a divided-power-compatible
predifferential whose square need not vanish.  Its square is first divided by the chosen kernel
generator on the lifted algebra, producing a derivation on the source annihilator quotient.  The
canonical equivalence of scalar quotients then transports that derivation to the original algebra
modulo the descended annihilator.

The lift and all comparison maps are explicit data.  In particular, the obstruction on the
original quotient is not selected from an existence theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ChainGradedAlgebra
open RingHom.SquareZeroExtension

universe u v w

namespace DividedPowerChainAlgebra

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {f : R' →+* R} [f.IsSquareZeroExtension]
variable {generators : ℕ → Type v}

namespace SquareZeroLift

variable  {g : Generator f}

end SquareZeroLift

end DividedPowerChainAlgebra
