/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective

import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteType.Composition

/-!
# Finite-type points of algebraic stacks

A finite-type point admits a locally-of-finite-type field-valued representative.
Locally-of-finite-type morphisms of algebraic stacks preserve finite-type points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsFiniteTypePoint

end IsFiniteTypePoint

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry.AlgebraicStack
