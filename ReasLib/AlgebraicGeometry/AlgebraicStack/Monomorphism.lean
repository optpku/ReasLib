/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.OnSpace
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Equivalence

/-!
# Characterizations of monomorphisms of algebraic stacks

A morphism of algebraic stacks is a monomorphism if and only if it is fully
faithful, if and only if its relative diagonal is an equivalence, if and only
if it becomes a monomorphism of algebraic spaces after one surjective, flat,
locally of finite presentation algebraic-space covering.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace Mono

end Mono

end AlgebraicGeometry.Groupoids.Hom
