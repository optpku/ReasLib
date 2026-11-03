/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Submersive

/-!
# Composition of submersive morphisms of algebraic stacks

The composition of a pair of submersive morphisms of algebraic stacks is
submersive, and the composition of a pair of universally submersive morphisms
of algebraic stacks is universally submersive.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Submersive

end Submersive

namespace UniversallySubmersive

end UniversallySubmersive

end AlgebraicGeometry.AlgebraicStack
