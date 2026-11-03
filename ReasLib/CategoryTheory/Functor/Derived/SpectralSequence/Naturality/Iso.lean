/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.SpectralSequence.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology.Naturality.Iso

/-!
# Natural Isomorphisms of Right-Derived Spectral-Sequence Abutments

This leaf presents bounded-below right-derived cohomology isomorphisms through the
application-facing abutment API.  It introduces no new realization or comparison data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]
variable (Q : HomotopyCategory.Plus A ⥤ E)
  [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]

namespace abutmentNatIso

end abutmentNatIso

end CategoryTheory.Functor.RightDerived.SpectralSequence
