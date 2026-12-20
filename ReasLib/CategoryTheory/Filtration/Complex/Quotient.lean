/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Subquotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotients of Filtered Complexes

This module lifts the quotient-by-a-filtration-stage functor from filtered objects to cochain
complexes and exposes the canonical map from the underlying complex to each quotient.
-/

@[expose] public section

open Opposite

open CategoryTheory Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The functor sending a filtered cochain complex to its quotient by `F^p`.

This is the cochain-complex owner for quotient constructions.  Statements about a fixed quotient
should use `quotientFunctor p` and its object/map computations instead of rebuilding
`mapHomologicalComplex` at each use site.
-/
@[stacks 0BKI "filtered-complex quotient functor"]
noncomputable abbrev quotientFunctor (p : ℤ) :
    FilteredComplex A ⥤ CochainComplex A ℤ :=
  (FilteredObject.quot (C := A) (op p)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The quotient cochain complex `K / F^p K`, computed degreewise. -/
@[stacks 0BKI "filtered-complex quotient"]
abbrev quotient (K : FilteredComplex A) (p : ℤ) : CochainComplex A ℤ :=
  (quotientFunctor p).obj K

@[simp]
theorem quotientFunctor_obj (K : FilteredComplex A) (p : ℤ) :
    (quotientFunctor p).obj K = K.quotient p := rfl

/-- The map on quotient complexes induced by a morphism of filtered complexes. -/
@[stacks 0BKI "filtered-complex quotient map"]
abbrev quotientMap {K L : FilteredComplex A} (f : K ⟶ L) (p : ℤ) :
    K.quotient p ⟶ L.quotient p :=
  (quotientFunctor p).map f

@[simp]
theorem quotientFunctor_map {K L : FilteredComplex A} (f : K ⟶ L) (p : ℤ) :
    (quotientFunctor p).map f = K.quotientMap f p := rfl

/-- The filtration subquotient complex `F^p K / F^q K` for `p ≤ q`. -/
@[stacks 0BKI "filtered cochain-complex subquotient"]
abbrev subquotient (K : FilteredComplex A) {p q : ℤ} (hpq : p ≤ q) :
    CochainComplex A ℤ :=
  HomologicalComplex.Filtered.Subquotient.complex K hpq

end CategoryTheory.FilteredComplex
