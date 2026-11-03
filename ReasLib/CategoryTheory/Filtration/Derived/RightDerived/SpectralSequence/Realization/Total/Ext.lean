/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.Total
public import ReasLib.CategoryTheory.DisplayedCategory.Total.Transport
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extensionality for total unbounded right-derived realizations

The total category is dependent over the filtered-complex base.  These thin aliases expose the
canonical displayed-category extensionality under the realization namespace, so downstream code
does not need to mention the implementation-level displayed owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F]

namespace Total

end Total

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Realization
