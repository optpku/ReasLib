/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.Monoidal.Mon
public import ReasLib.Algebra.Homology.ComplexShapeSigns
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Category
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
import Mathlib.Tactic.CrossRefAttribute

/-!
# Chain differential graded algebras from monoid objects

A monoid object in integer-indexed chain complexes carries exactly the unit, homogeneous
multiplication, and coherence needed for a chain differential graded algebra. The tensor signs on
integer chain degrees are supplied by the lower `Algebra.Homology.ComplexShapeSigns` owner.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

-- The carrier, unit, multiplication, and maps are explicit. Any `sorryAx` dependency is confined
-- to proposition-valued monoid laws, chain compatibility, and functoriality fields.

end ChainDGAlgebra
