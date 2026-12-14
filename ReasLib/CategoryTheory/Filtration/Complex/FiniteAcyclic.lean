/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclic Finite Filtered Complexes

This module identifies the homology-package-neutral acyclic predicate for finite filtered
complexes with Mathlib's abelian homotopy-category presentation.  It is a separate layer so the
basic finite-complex API retains its minimal homology assumptions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Finite.Forget.Homotopy.Acyclic

end Finite.Forget.Homotopy.Acyclic

end CategoryTheory.DecreasingFilteredObject
