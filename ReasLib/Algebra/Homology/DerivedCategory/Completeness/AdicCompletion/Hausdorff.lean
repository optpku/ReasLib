/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.AdicCompletion
public import ReasLib.RingTheory.AdicCompletion.Hausdorff
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic completeness, derived completeness, and separatedness

For a finitely generated ideal, ordinary adic completeness is equivalent to derived completeness
together with adic Hausdorffness.  The second theorem exposes the textbook intersection formula
for Hausdorffness.

@stack 091T
-/

@[expose] public section

universe u v

namespace ModuleCat

variable {A : Type u} [CommRing A]

end ModuleCat
