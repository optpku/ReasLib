/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Obstruction.Extension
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

/- Remark 99.7.9 (Obstructions for quotients): preimageExtension. -/

/- Remark 99.7.9 (Obstructions for quotients): mixedCanonicalExtension. -/

/- Remark 99.7.9 (Obstructions for quotients): canonicalExtension. -/

end AlgebraicGeometry.AlgebraicSpace.Quot
