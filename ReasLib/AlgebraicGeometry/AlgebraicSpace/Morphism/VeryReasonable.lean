/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.VeryReasonable

/-!
# Very reasonable morphisms

A morphism is very reasonable when the source of every scheme base change is a very
reasonable algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace VeryReasonable

end VeryReasonable

end AlgebraicGeometry.AlgebraicSpace
