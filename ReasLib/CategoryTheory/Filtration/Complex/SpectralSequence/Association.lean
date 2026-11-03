/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Presentation
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageZeroColumn

/-!
# Spectral Sequences Associated to Filtered Complexes

This file packages the zeroth-page comparison, the resulting first-page comparison, the
canonical identifications `E₀^{p,q} = grᵖ K^{p+q}` and `E₁^{p,q} = H^{p+q}(grᵖ K)` of the
explicit `Zᵣ/Bᵣ` representatives, and the association of a cohomological spectral sequence to a
filtered complex, whose initial-page comparisons are required to be these canonical ones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

/-! ## Canonical identifications of the initial explicit pages -/

/-! ## Canonical passage from one page to the next -/

end FilteredComplex

namespace FilteredComplex

namespace AssociatedSpectralSequence

end AssociatedSpectralSequence

end FilteredComplex

end CategoryTheory
