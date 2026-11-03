/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.CategoryTheory.Monoidal.Mon
public import stacks_project.Chap78.Lemma_78_5_2_Over
public import stacks_project.Chap95.Lemma_95_14_10_SheafTorsors

/-!
# Additive fppf sheaf of a commutative group algebraic space

Scheme-valued points of a commutative group algebraic space, rewritten additively,
form an abelian sheaf on the big fppf site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.SheafTorsors

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

end AlgebraicGeometry.GroupAlgebraicSpace.SheafTorsors

namespace AlgebraicGeometry.GroupAlgebraicSpace

open SheafTorsors

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

end AlgebraicGeometry.GroupAlgebraicSpace

