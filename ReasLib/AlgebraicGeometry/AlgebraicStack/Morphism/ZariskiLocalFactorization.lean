/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

/-!
# Zariski-local factoring through a morphism of algebraic stacks

A morphism of algebraic spaces factors Zariski locally through a 1-morphism of
algebraic stacks if every point of the source has an open neighbourhood on
which the structure map is 2-isomorphic to a composite landing in the stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
