/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Coverings by the essential image of a morphism of groupoid-fibred categories

The covering predicate is the canonical cover-density property of the
underlying functor on the associated site.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

/-- A morphism of groupoid-fibred categories covers by essential image when its
underlying functor is cover dense for the associated topology. -/
abbrev coversByEssentialImage (f : U ⟶ X) (τ : StandardTopology) : Prop :=
  (toFunctor f).IsCoverDense (X.associatedTopology τ)

end AlgebraicGeometry.GroupoidsOver
