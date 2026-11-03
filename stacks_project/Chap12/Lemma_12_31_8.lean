/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.SetTheory.Ordinal.Basic
public import ReasLib.Algebra.Homology.CochainComplex.WellOrderedLimit
import StacksCheckRecall

/-!
# Lemma 12.31.8

The reusable theorem is indexed by an arbitrary well-ordered type.  This source facade records
its ordinal specialization and the bridge from underlying surjectivity to categorical
epimorphisms in `AddCommGrpCat`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

/- Lemma 12.31.8: if an inverse system of acyclic cochain complexes of abelian groups indexed by
the ordinals below `α` has surjective canonical maps from every stage to the inverse limit over
its strict predecessors in every degree, then its inverse limit is acyclic. -/

/- The stage transition maps form a canonical cone before any predecessor limit is chosen. -/
#check CategoryTheory.Functor.predecessorCone

/- The source's comparison morphism is the category-general predecessor-limit comparison. -/
#check CategoryTheory.Functor.predecessorLimitComparison

/- Its projection formula recovers every transition map from the current stage. -/

/- Its full universal specification is available without unfolding the comparison. -/

