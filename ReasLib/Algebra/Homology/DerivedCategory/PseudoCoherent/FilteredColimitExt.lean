/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Functor
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pseudo-coherence and filtered colimits of derived Ext

For an `m`-pseudo-coherent derived module, the functors `Ext^n(K, -)` commute
with filtered colimits below the boundary degree `-m`, while the comparison is
injective at the boundary.  For bounded-above objects these conditions also
characterize `m`-pseudo-coherence.

@stack 0G8W
@stack 0G8X
-/

noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [Ring R]

/-- The filtered-colimit Ext condition: comparison is invertible below degree `-m` and
monic in degree `-m`. -/
@[stacks 0G8X "filtered-colimit Ext criterion"]
abbrev FilteredColimitExtCriterion
    (K : DerivedCategory (ModuleCat R)) (m : ℤ) : Prop :=
  ∀ ⦃J : Type v⦄ [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat R),
      (∀ n : ℤ, n < -m →
        IsIso (colimit.post F (Ext.addCommGrpFunctor K n))) ∧
      Mono (colimit.post F (Ext.addCommGrpFunctor K (-m)))

namespace IsMPseudoCoherent

-- Proof strategy: choose the bounded finite-free approximation supplied by `hK`, identify Ext
-- below `-m` with Ext from that approximation, and use exactness of filtered colimits together
-- with finite freeness of every term to show that the comparison is invertible.

-- Proof strategy: use the same finite-free approximation as in the strict inequality case; the
-- long exact Ext sequence identifies the boundary comparison with a subobject of the comparison
-- for the approximation, which is invertible because filtered colimits are exact.

-- Proof strategy: for each filtered module diagram, combine
-- `extFilteredColimitComparison_isIso` in every degree below `-m` with
-- `extFilteredColimitComparison_mono` in degree `-m`.

end IsMPseudoCoherent

namespace Minus

/-- The filtered-colimit Ext criterion for an object of the bounded-above derived category. -/
@[stacks 0G8X "bounded-above filtered-colimit Ext criterion"]
abbrev FilteredColimitExtCriterion
    (K : DerivedCategory.Minus (ModuleCat R)) (m : ℤ) : Prop :=
  DerivedCategory.FilteredColimitExtCriterion K.obj m

-- Proof strategy: the forward implication is `IsMPseudoCoherent.filteredColimitExtCriterion`.
-- Conversely, induct on the largest degree with nonzero homology; the boundary monomorphism
-- makes the top homology finite, a finite-free cover lowers the bound, and the strict-degree
-- comparison hypotheses pass to the cone through the long exact Ext sequence.

end Minus

end CategoryTheory.DerivedCategory
