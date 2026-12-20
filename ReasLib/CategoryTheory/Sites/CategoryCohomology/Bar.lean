/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bar complexes for category cohomology

This file owns the composable-arrow cosimplicial resolution of an additive presheaf.  The
construction is independent of a Grothendieck topology and of derived functors; comparison with
right-derived limits is kept in a separate leaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.CategoryCohomology.Bar

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]

/-- A simplex of the category-cohomology bar construction is a composable chain in `C`. -/
abbrev Chain (C : Type u) [Category.{v} C] (Delta : SimplexCategory) :=
  ComposableArrows C Delta.len

/-- The initial object of a composable chain. -/
abbrev firstObject (C : Type u) [Category.{v} C]
    {Delta : SimplexCategory} (x : Chain C Delta) : C :=
  x.obj 0

/-- Precomposition of a composable chain by a simplex morphism. -/
abbrev precomp (C : Type u) [Category.{v} C]
    {Delta Delta' : SimplexCategory} (f : Delta ⟶ Delta') (x : Chain C Delta') :
    Chain C Delta :=
  (nerve C).map f.op x

/-- The morphism from the initial object of a chain to the initial object of its precomposition. -/
abbrev initialMap (C : Type u) [Category.{v} C]
    {Delta Delta' : SimplexCategory} (f : Delta ⟶ Delta') (x : Chain C Delta') :
    firstObject C x ⟶ firstObject C (precomp C f x) :=
  x.map (show (0 : Fin (Delta'.len + 1)) ⟶ f.toOrderHom 0 from
    homOfLE (Fin.zero_le _))

end CategoryTheory.CategoryCohomology.Bar
