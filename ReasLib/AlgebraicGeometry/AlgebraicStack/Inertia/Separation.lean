/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Stable.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation

/-!
# Relative inertia versus the first diagonal

For a morphism of algebraic stacks, scheme-slice separation, quasi-separation,
and local separation of `I_{X/Y} ⟶ X` are equivalent to the same properties of
the first diagonal `Hom.diagonal f`, and to the identity section
`identitySection f : X ⟶ I_{X/Y}` being a closed immersion, quasi-compact, or
an immersion, respectively. Unramifiedness (resp. local quasi-finiteness) of
`I_{X/Y} ⟶ X` is equivalent to `f` being DM (resp. quasi-DM).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.RelativeInertia
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeInertia

end AlgebraicGeometry.AlgebraicStack.RelativeInertia
