/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Separation axioms for morphisms of algebraic stacks

A morphism of algebraic stacks is DM, quasi-DM, separated, or quasi-separated
according as its relative 2-diagonal is unramified, locally quasi-finite,
proper, or both quasi-compact and quasi-separated, tested on scheme-slice
representing morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace DM

end DM

namespace QuasiDM

end QuasiDM

namespace Separated

end Separated

namespace QuasiSeparated

end QuasiSeparated

end AlgebraicGeometry.AlgebraicStack
