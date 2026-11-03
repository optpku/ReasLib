/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Regular.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothLocal

/-!
# Regular algebraic stacks

An algebraic stack is regular when it admits a surjective smooth atlas from a
regular scheme, in the sense of the smooth-local scheme property `Scheme.Regular`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsRegular

end IsRegular

end AlgebraicGeometry.AlgebraicStack

