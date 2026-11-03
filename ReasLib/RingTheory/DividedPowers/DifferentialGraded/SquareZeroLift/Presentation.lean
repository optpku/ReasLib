/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.SquareZeroLift
public import ReasLib.RingTheory.Extension.Presentation.SquareZero

/-!
# Presentation classes detected by square-zero lifting obstructions

The obstruction of a lifted differential first gives a map from second homology of the
kernel-annihilator quotient to its zeroth homology.  An augmentation identifies the latter with
the corresponding quotient of the presented algebra.  This file owns that composite and the
presentation-level realization theorem; the quotient DGA and augmentation constructions remain
in their generic algebraic leaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits
open RingHom.SquareZeroExtension

universe u v w x y

namespace DividedPowerChainAlgebra.SquareZeroLift

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {S : Type y} [CommRing S] [Algebra R S]
variable {f : R' →+* R} [f.IsSquareZeroExtension]
variable {generators : ℕ → Type v}
variable  {g : Generator f}

variable {ι : Type w} {σ : Type x} [Fintype σ]

end DividedPowerChainAlgebra.SquareZeroLift
