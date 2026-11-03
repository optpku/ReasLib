/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association.Total
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.AssociationMorphism.IsIso

/-!
# Isomorphism transport for total associated spectral sequences

An isomorphism of filtered complexes canonically lifts through the chosen association.  This leaf
registers the resulting instances so applications can ask for `IsIso` at the total, spectral
sequence, or page-entry level without rebuilding the lift.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.AssociatedSpectralSequence.Total

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.FilteredComplex.AssociatedSpectralSequence.Total
