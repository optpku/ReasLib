/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} (X T : Over S)

/- The relative Picard presheaf evaluates on `T` as the Picard group of `T ×ₛ X`. -/

/- Definition 44.4.1 (1): the Picard functor of `X ⟶ S` is the fppf sheafification of
the presheaf `T ↦ Pic(T ×ₛ X)`. -/

/- Definition 44.4.1 (2): when the relative Picard functor is representable,
`RelativePicard.scheme X` is a chosen representing `S`-scheme. -/

end AlgebraicGeometry
