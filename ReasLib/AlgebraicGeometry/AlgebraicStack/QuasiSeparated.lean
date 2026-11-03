/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChangeOfBase
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Absolutely quasi-separated algebraic stacks

An algebraic stack is quasi-separated when its diagonal over `Spec ℤ` is
quasi-compact and quasi-separated as a morphism representable by algebraic spaces.
The absolute base is obtained by postcomposing its projection along the unique
morphism from its base scheme to `Spec ℤ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsQuasiSeparated

end IsQuasiSeparated

end AlgebraicGeometry.AlgebraicStack
