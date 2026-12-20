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

public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import ReasLib.CategoryTheory.Filtration.Quotient.Comparison

/-!
# Comparisons between quotients of filtered complexes

This file lifts the category-independent comparison between filtration quotients degreewise to
filtered cochain complexes. The resulting API is independent of derived categories and can be
reused by Ext, spectral-sequence, and completion constructions.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open Opposite

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Quotient

/-- Projection from the underlying complex to quotient by `F^p`, natural in the filtered
complex. -/
@[stacks 0BKI "projection to a filtered-complex quotient"]
abbrev fromUnderlying (p : ℤ) :
    (underlyingFunctor : FilteredComplex A ⥤ CochainComplex A ℤ) ⟶ quotientFunctor p :=
  NatTrans.mapHomologicalComplex (FilteredObject.forgetToQuot (op p)) (ComplexShape.up ℤ)

end Quotient

end CategoryTheory.FilteredComplex
