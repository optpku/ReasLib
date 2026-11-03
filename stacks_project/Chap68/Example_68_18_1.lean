/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Fiber
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Pullback

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Pullback

/- Example 68.18.1 (1): the pair-fibre is identified with the spectrum of
the tensor product of the corresponding residue fields. -/

/- Example 68.18.1 (2): the pair-fibre is finite if either residue-field
extension is finite. -/

/- Example 68.18.1 (3): the pair-fibre is finite when the second leg is
quasi-finite at the chosen point. -/

end AlgebraicGeometry.Scheme.Pullback
