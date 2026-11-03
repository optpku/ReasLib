/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.EtaleCohomology.MultiplicativeGroup
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.EtaleCohomology.MultiplicativeGroup
open AlgebraicGeometry.RootsOfUnity AlgebraicGeometry.GroupScheme AlgebraicGeometry.Scheme

universe u

/- Remark 59.69.5 (1): The multiplicative group is the punctured affine line. -/

/- Remark 59.69.5 (2): The multiplicative group is the projective line minus zero and infinity. -/

/- Remark 59.69.5 (3): Kummer cohomology is canonically the cyclic group. -/

/- Remark 59.69.5 (4): The field power cover defines the canonical Kummer class. -/

/- Remark 59.69.5 (5): The canonical comparison sends the Kummer class to one. -/

/- Remark 59.69.5 (6): Field-map pullback preserves the canonical Kummer class. -/

/- Remark 59.69.5 (7): The integral power cover is a roots-of-unity fppf torsor. -/

/- Remark 59.69.5 (8): Constant-coefficient cohomology is canonically the character group. -/

/- Remark 59.69.5 (9): The character comparison commutes with maps of algebraically closed fields. -/

end
