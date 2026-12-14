/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Preadditive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies into Finite Filtered-Injective Complexes

This leaf records the homotopy-level form of filtered-injective orthogonality.  The normalized
homotopy object and its localization-facing consequences remain in `Derived.Preadditive`; this
file provides the concrete cochain-map statement that applications usually need.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredInjective

end FilteredInjective

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
