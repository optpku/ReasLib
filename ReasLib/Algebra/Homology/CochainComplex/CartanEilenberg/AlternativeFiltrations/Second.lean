/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.AlternativeFiltrations.Realization

/-!
# Second-Page Comparisons for Alternative Cartan--Eilenberg Filtrations

This owner leaf contains the bounded and renumbered comparisons associated with the canonical
truncation filtration and the second Cartan--Eilenberg spectral sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂
open DerivedCategory.TStructure

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CochainComplex.CartanEilenbergResolution.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]

namespace Second

variable [HasInjectiveResolutions A]

namespace Comparison

end Comparison

namespace RenumberedComparison

end RenumberedComparison

end Second

end CochainComplex.CartanEilenbergResolution.SpectralSequence
