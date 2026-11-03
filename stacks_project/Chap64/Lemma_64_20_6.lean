/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.AdicTrace

/-!
# Assembling traces of a Cartesian system of perfect complexes

The stages indexed by `n` have coefficients `ZMod (ℓ ^ (n + 1))`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory.IsPerfect

/- Lemma 64.20.6. Compatible perfect prime-adic endomorphisms have an assembled trace,
finite inverse-limit cohomology in finitely many degrees, and the rational trace formula. -/

