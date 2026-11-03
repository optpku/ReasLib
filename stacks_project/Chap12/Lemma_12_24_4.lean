/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
import StacksCheckRecall

/-!
# Functoriality of the Associated Spectral Sequence

The reusable owner states unique existence of the spectral-sequence morphism induced by a
filtered-complex morphism. It records both the map on associated graded complexes at `E₀` and the
map induced on every explicit `Zᵣ/Bᵣ` page representative.
-/

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : FilteredComplex C}
variable {E E' : CohomologicalSpectralSequence C 0}

variable (α : K ⟶ L)

/- Lemma 12.24.4 (012O): a morphism of filtered complexes induces a unique morphism between the
associated spectral sequences, compatible with their bigradings. -/

