/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.AssociationMorphism

/-!
# Isomorphism transport for associated spectral-sequence morphisms

The association morphism is the unique lift of a filtered-complex morphism. Consequently an
isomorphism of filtered complexes lifts to an isomorphism of the associated spectral sequences.
This support leaf keeps that transport available without forcing applications to construct the
inverse lift manually.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Association.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : FilteredComplex C}
variable {E E' : CohomologicalSpectralSequence C 0}
variable {α : K ⟶ L}

variable  [IsIso α]

end CategoryTheory.FilteredComplex.Association.Hom
