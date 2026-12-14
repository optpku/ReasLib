/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Comparison.Resolution
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Map.Definition

/-!
# Finite Right-Derived Realizations from Strict Resolutions

A strict filtered-injective resolution canonically determines the comparison with the pointwise
right-derived values, but it does not determine a spectral sequence associated to its filtered
model.  This leaf therefore retains the associated spectral sequence as explicit data while
installing `Model.Comparison.ofResolution` as the comparison field.

For maps between such realizations, compatibility of the canonical comparisons is automatic.
Only the resolution map and the genuinely data-bearing association morphism remain as inputs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace Realization

namespace Map

end Map

end Realization

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence
