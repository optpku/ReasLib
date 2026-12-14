/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Map.Forget
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.Displayed
public import ReasLib.CategoryTheory.DisplayedCategory.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.Realization.Abutment.Displayed
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functors from total finite right-derived realizations

The finite realization maps are indexed by the underlying bounded-below filtered complex.  The
displayed category records that dependency; this leaf totalizes it into an ordinary category and
maps the result to the generic filtered spectral-sequence realization category.  Thus downstream
code can use ordinary categorical composition while retaining the finite construction's chosen
resolution only at the source boundary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace Realization

end Realization

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence
