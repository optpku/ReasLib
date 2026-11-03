/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced.Singleton

import StacksCheckRecall

/-!
# Reduced singleton algebraic stacks

An algebraic stack over a scheme is reduced with a singleton space of points if
and only if it admits a surjective flat morphism from the spectrum of a field,
and if and only if it admits such a morphism that is moreover locally of finite
type.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsSurjectiveFlatSpecField

end existsSurjectiveFlatSpecField

namespace existsLocallyOfFiniteTypeSurjectiveFlatSpecField

end existsLocallyOfFiniteTypeSurjectiveFlatSpecField

/- Lemma 100.11.2: An algebraic stack is reduced with exactly one point if and
only if it admits a surjective flat field-spectrum cover, equivalently one that
is locally of finite type. -/

end AlgebraicGeometry.AlgebraicStack
