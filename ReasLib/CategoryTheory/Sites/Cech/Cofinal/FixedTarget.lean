/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.ExactComplex
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.AlternatingCofaceMapComplex
public import ReasLib.CategoryTheory.Functor.Exactness.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Pointwise
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Exact
public import Mathlib.Algebra.Homology.Functor
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda.ULift
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Family.Covering
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofinal fixed-target Cech systems

This file packages the hypotheses of Lemma 21.10.9 without requiring finite products in every
slice category.  Each selected covering family carries exactly the iterated fibre-product
witnesses used by its own Cech nerve.  This is the fixed-index-universe (`w`) specialization:
cofinality below ranges over `FormalCoproduct.{w}` covering families.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.Cech.FixedTarget

/-- A covering family together with the iterated fibre products needed for its fixed-target
Cech nerve. -/
@[stacks 03F9 "fixed-target Cech cover"]
structure Cover {C : Type u} [Category.{v} C] (U : C) where
  /-- The underlying indexed family over `U`. -/
  toFormalCoproduct : FormalCoproduct.{w} (Over U)
  /-- The selected family has all products used by its Cech nerve. -/
  [hasIteratedFiberProducts :
    HasIteratedFiberProducts toFormalCoproduct.obj]

attribute [instance] Cover.hasIteratedFiberProducts

/-- The indexed family underlying a fixed-target Cech cover. -/
@[stacks 03F9 "underlying family of a fixed-target Cech cover"]
abbrev Cover.family {C : Type u} [Category.{v} C] {U : C} (cover : Cover.{w} U) :
    cover.toFormalCoproduct.I → Over U :=
  cover.toFormalCoproduct.obj

/-- The degree-`n` indexing type of the intersections of a fixed-target Cech cover. -/
@[stacks 03F9 "intersection indices of a fixed-target Cech cover"]
abbrev Cover.index {C : Type u} [Category.{v} C] {U : C} (cover : Cover.{w} U)
    (n : ℕ) :=
  (familyPower cover.family n).I

/-- The underlying site object of one iterated intersection in a fixed-target Cech cover. -/
@[stacks 03F9 "intersection object of a fixed-target Cech cover"]
abbrev Cover.intersection {C : Type u} [Category.{v} C] {U : C} (cover : Cover.{w} U)
    (n : ℕ) (i : cover.index n) : C :=
  ((familyPower cover.family n).obj i).left

/-- A cofinal collection of fixed-target covers whose targets, original members, and iterated
intersections remain in a chosen family of site objects. Cofinality tests index types in `Type w`.
-/
@[stacks 03F9 "cofinal fixed-target Cech covering system"]
structure CofinalSystem
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (B : Set C) (Cov : ∀ U : C, Set (Cover.{w} U)) : Prop where
  /-- Every selected family is a cover. -/
  coversTop : ∀ ⦃U : C⦄ {cover : Cover.{w} U},
    cover ∈ Cov U → (J.over U).CoversTop cover.family
  /-- The target of every selected cover belongs to `B`. -/
  target_mem : ∀ ⦃U : C⦄ {cover : Cover.{w} U}, cover ∈ Cov U → U ∈ B
  /-- Every original member of a selected cover belongs to `B`.

  This is separate from `intersections_mem`: the selected product used to represent a degree-zero
  intersection is only isomorphic to the original member in general. -/
  members_mem : ∀ ⦃U : C⦄ {cover : Cover.{w} U}, cover ∈ Cov U →
    ∀ i : cover.toFormalCoproduct.I, (cover.family i).left ∈ B
  /-- Every iterated intersection of a selected cover remains in `B`. -/
  intersections_mem : ∀ ⦃U : C⦄ {cover : Cover.{w} U},
    cover ∈ Cov U → ∀ n : ℕ, ∀ i : cover.index n, cover.intersection n i ∈ B
  /-- The selected covers are cofinal among all `w`-universe covering families of each object in
  `B`. This fixed-universe restriction is part of this specialization of the Stacks condition. -/
  cofinal : ∀ ⦃U : C⦄, U ∈ B → ∀ (family : FormalCoproduct.{w} (Over U)),
    (J.over U).CoversTop family.obj →
      ∃ cover : Cover.{w} U,
        cover ∈ Cov U ∧ Nonempty (cover.toFormalCoproduct ⟶ family)

namespace CofinalSystem

end CofinalSystem

namespace IsAcyclic

end IsAcyclic

end CategoryTheory.Sheaf.Cech.FixedTarget
