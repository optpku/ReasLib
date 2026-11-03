/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Target
public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Functor.Filtered
public import ReasLib.CategoryTheory.Filtration.Complex.Realization

/-!
# Realizations of target-filtered Ext spectral sequences

This leaf is an adapter around the representation-independent filtered-complex realization.
The generic realization remains the owner of filtered complexes, spectral sequences, and their
association maps.  The target specialization only records the two comparisons used by Ext
applications and the naturality conditions needed to transport them across a map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext.Target

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

/- The generic object is deliberately kept behind `original`; this avoids a second owner for the
   filtered complex and its association data. -/

namespace Realization

/- The explicit conditions are intentionally arguments of this constructor.  In particular,
   `IsSpectralSequence.bounded` controls `Page.One.ofZero`, not automatically the initial page
   boundedness required by the generic concrete realization. -/

/-! ## Maps -/

/- The inverse form is the computation form normally needed when a page map is written between
   the selected Ext models rather than between the abstract spectral-sequence entries. -/

end Realization

end Derived

end CategoryTheory.DerivedCategory.Ext.Target
