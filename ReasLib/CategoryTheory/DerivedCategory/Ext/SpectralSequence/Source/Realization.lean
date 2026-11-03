/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Source
public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Functor.Filtered
public import ReasLib.CategoryTheory.Filtration.Complex.Realization

/-!
# Realizations of source-filtered Ext spectral sequences

The generic filtered-complex realization owns the concrete filtered model and its associated
spectral-sequence map.  This source-facing adapter adds only the selected Ext comparisons and
their variance-correct naturality squares.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext.Source

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Realization

/- The explicit conditions are arguments of this constructor.  The source predicate is kept
   source-faithful; no page-one boundedness is silently promoted to initial-page boundedness. -/

/-! ## Maps -/

/- The inverse form is the computation form normally needed for the contravariant source model. -/

end Realization

end Derived

end CategoryTheory.DerivedCategory.Ext.Source
