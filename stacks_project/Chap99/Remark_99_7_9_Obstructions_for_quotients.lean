/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Obstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Deformation
import StacksCheckRecall
/-! # Remark 99.7.9 (Obstructions for quotients)

The checks retain the canonical constructions and laws. The certificates concern
the specified comparison maps and exact sequences used by inverse constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/- Remark 99.7.9 (Obstructions for quotients). -/

/- Remark 99.7.9 (Obstructions for quotients): instIsFirstOrderThickening_fiberMap. -/

/- Remark 99.7.9 (Obstructions for quotients): epi_idealComparison. -/

/- Remark 99.7.9 (Obstructions for quotients): isIso_tensorIdeal_comparison_fiberF. -/

/- Remark 99.7.9 (Obstructions for quotients): unitSequence_shortExact. -/

/- Remark 99.7.9 (Obstructions for quotients): tensorKernelSequence_shortExact. -/

/- Remark 99.7.9 (Obstructions for quotients): unitSequence_spec. -/

/- Remark 99.7.9 (Obstructions for quotients): tensorKernelSequence_spec. -/

/- Remark 99.7.9 (Obstructions for quotients): preimageSequence_shortExact. -/

/- Remark 99.7.9 (Obstructions for quotients): mixedCanonicalSequence_shortExact. -/

/- Remark 99.7.9 (Obstructions for quotients): canonicalSequence_spec. -/

/- Remark 99.7.9 (Obstructions for quotients): canonicalSequence_shortExact. -/

/- Remark 99.7.9 (Obstructions for quotients): obstruction. -/

/- Remark 99.7.9 (Obstructions for quotients): obstruction_eq. -/

/- Remark 99.7.9 (Obstructions for quotients): obstruction_rel. -/

/- Remark 99.7.9 (Obstructions for quotients): lifts_iff_functor_map. -/

/- Remark 99.7.9 (Obstructions for quotients): lift_isFinitePresentation. -/

end AlgebraicGeometry.AlgebraicSpace.Quot
