/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Deformation
import StacksCheckRecall

/-! # Remark 99.7.10 (Deformations of quotients)

The Hom-group from the kernel to the base-ideal tensor acts on quotient lifts.
The checks retain the canonical equalizer, cokernel and splitting constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/- Remark 99.7.10 (Deformations of quotients). -/

/- Remark 99.7.10 (Deformations of quotients): mem_kernelOfHom. -/

/- Remark 99.7.10 (Deformations of quotients): pointOfHom. -/

/- Remark 99.7.10 (Deformations of quotients): pointOfHom_spec. -/

/- Remark 99.7.10 (Deformations of quotients): pointOfHom_rel. -/

/- Remark 99.7.10 (Deformations of quotients): Lift.mkPoint. -/

/- Remark 99.7.10 (Deformations of quotients): Lift.ofHom. -/

/- Remark 99.7.10 (Deformations of quotients): Lift.vadd. -/

/- Remark 99.7.10 (Deformations of quotients): Lift.vsub. -/

/- Remark 99.7.10 (Deformations of quotients): Lift.vsub_spec. -/

end AlgebraicGeometry.AlgebraicSpace.Quot
