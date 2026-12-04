/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Algebraic

/-!
# Algebraic morphisms of stacks

This module re-exports the theory of algebraic morphisms of stacks in groupoids
on the fppf site of schemes over a base scheme `S`. Such a morphism is algebraic
if its 2-fibre product with each scheme mapping to the target stack is an
algebraic stack over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
