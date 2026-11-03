/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.Section.AffineCriterion
import StacksCheckRecall

/-!
# Lemma 31.29.6

An affine criterion for the isomorphism locus of a rank-one reflexive section.

@stack 0EBR
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

universe u

/- Lemma 31.29.6: For an integral locally Noetherian normal scheme, a coherent rank-one
reflexive module, a section, and its isomorphism-locus open `U`, the inclusion `U.ι` is affine
if and only if every point outside `U` has a positive section power in the maximal ideal times
the corresponding reflexive-power stalk. -/

