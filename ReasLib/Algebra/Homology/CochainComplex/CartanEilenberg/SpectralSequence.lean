/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.TotalFunctoriality
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.SpectralSequence
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence

/-!
# Spectral Sequences of Mapped Cartan--Eilenberg Resolutions

This leaf specializes the two standard filtered-total spectral sequences to the termwise image
of a Cartan--Eilenberg resolution.  It removes finite-support bookkeeping from downstream calls
while leaving page identifications and derived-functor comparisons in their finer owner modules.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A} (I : CartanEilenbergResolution K)
variable (F : A ⥤ B) [F.Additive]

namespace SpectralSequence.First

end SpectralSequence.First

namespace SpectralSequence.Second

end SpectralSequence.Second

namespace SpectralSequence.First

end SpectralSequence.First

namespace SpectralSequence.Second

end SpectralSequence.Second

namespace SpectralSequence.First

end SpectralSequence.First

namespace SpectralSequence.Second

end SpectralSequence.Second

end CochainComplex.CartanEilenbergResolution
