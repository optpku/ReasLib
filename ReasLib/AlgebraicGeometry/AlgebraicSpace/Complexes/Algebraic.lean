/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic


/-!
# Relatively perfect complexes and algebraic stacks

This module reexports the groupoid fibration for relatively perfect complexes on
scheme-valued fibres and the algebraic stack framework for the stack of coherent
sheaves. In that framework, algebraicity requires a diagonal representable by
algebraic spaces and a smooth surjective atlas from a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Complexes

end AlgebraicGeometry.AlgebraicSpace.Complexes
