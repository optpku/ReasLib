/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Forget
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Map.Category
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Map.IsIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting maps of finite right-derived realizations

These leaves forget construction-specific finite-resolution data while retaining the generic
filtered spectral-sequence interfaces used by downstream applications.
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

namespace Realization.Map.toWithAbutmentMap

end Realization.Map.toWithAbutmentMap

namespace Realization.Map.toFilteredMap

end Realization.Map.toFilteredMap

namespace Realization.Map.toWithAbutmentMap

end Realization.Map.toWithAbutmentMap

namespace Realization.Map.toFilteredMap

end Realization.Map.toFilteredMap

namespace Realization.Map.toWithAbutmentMap

end Realization.Map.toWithAbutmentMap

namespace Realization.Map.toFilteredMap

end Realization.Map.toFilteredMap

namespace Realization.Map.toWithAbutmentMap

end Realization.Map.toWithAbutmentMap

namespace Realization.Map.toFilteredMap

end Realization.Map.toFilteredMap

namespace Realization.Map.toWithAbutmentMap

end Realization.Map.toWithAbutmentMap

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence
