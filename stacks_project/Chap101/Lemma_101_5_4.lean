/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Action
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Comparison
import StacksCheckRecall

/-!
# Lemma 101.5.4

For a morphism of algebraic stacks and morphisms from an algebraic space, the
relative automorphism sheaf is a group algebraic space, it sits in a left-exact
sequence of groups, relative isomorphisms arise by cartesian pullback along a
2-morphism, and that relative isomorphism space is a pseudo-torsor for the
relative automorphism sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeIsom

/- Lemma 101.5.4 (1): relative automorphisms form a group algebraic space over Z. -/

/- Lemma 101.5.4 (2): relative automorphisms are the kernel of the canonical map
from absolute automorphisms to automorphisms of their image. -/

/- Lemma 101.5.4 (3): the relative Isom space is the cartesian fibre of the
map between same-base Isom spaces above the section defined by α. -/

/- Lemma 101.5.4 (4): relative isomorphisms with prescribed image form a
pseudo-torsor under relative automorphisms of the second morphism. -/

end AlgebraicGeometry.AlgebraicStack.RelativeIsom
