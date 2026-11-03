/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.SpectralSequence.Basic

/-!
# Functoriality of Right-Derived Spectral-Sequence Realizations

This file is the right-derived naming facade for the neutral functorial-abutment realization API.
It preserves the application-facing `T`/`Q` interface while all map data and categorical
operations are owned by `FilteredComplex.SpectralSequence.Realization.WithAbutment.Map`.
-/

@[expose] public section

open CategoryTheory
noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]

variable (T : A ⥤ B) [T.Additive]
  {E : Type u₃} [Category.{v₃} E]
  (Q : HomotopyCategory.Plus A ⥤ E)
  [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
  [T.toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso A)]

namespace Realization

namespace Map

end Map

end Realization

end CategoryTheory.Functor.RightDerived.SpectralSequence
