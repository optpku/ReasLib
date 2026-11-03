/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.DVR
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.DVR.UniquenessAlong
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology

/-!
# Noetherian valuative criterion for separatedness of algebraic stacks

A locally of finite type quasi-separated morphism of algebraic stacks into a
locally Noetherian target is separated as soon as every DVR valuative 2-square
has dotted-arrow category empty or a setoid with exactly one isomorphism class.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Separated

end Separated

end AlgebraicGeometry.AlgebraicStack
