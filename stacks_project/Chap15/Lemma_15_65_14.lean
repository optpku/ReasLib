/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Localization.FiniteFamily
import StacksCheckRecall

/-!
# Lemma 15.65.14

@stack 066D

The reusable finite-family criteria are owned by `ReasLib`; this file fixes the two source clauses
and their universes with full-type checks.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DerivedTensorWithAlgebra

universe u v w

/- Lemma 15.65.14 (1): `m`-pseudo-coherence descends from a finite family of principal opens whose
defining elements generate the unit ideal. -/

/- Lemma 15.65.14 (2): pseudo-coherence descends from the same finite principal-open cover. -/

