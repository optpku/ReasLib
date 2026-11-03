/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization.Abutment
public import ReasLib.CategoryTheory.Filtration.Complex.Realization.IsIso

/-!
# Isomorphism transport for realizations with abutments

An abutment comparison is proposition-valued extra structure on a generic realization map.  The
isomorphism status therefore comes from the inherited filtered-complex component and is exposed
here as a small downstream-facing support leaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v v' u u'

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization.WithAbutment.Map

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type u'} [Category.{v'} I]
variable {H : ℤ → (I ⥤ C)}
variable {X Y : I} {f : X ⟶ Y}

end CategoryTheory.FilteredComplex.SpectralSequence.Realization.WithAbutment.Map
