/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Extend

@[expose] public section

/-!
# Integer-Indexed Views of Injective Resolutions

This file compares Mathlib's native `ℕ`-indexed injective-resolution cocomplex with its
extension to an `ℤ`-indexed cochain complex.  The comparison is independent of derived functors.
-/

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.InjectiveResolution

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {X : C} (I : InjectiveResolution X)

namespace Restriction

/-- The component comparing the restriction of the integer-indexed extension with the original
injective-resolution cocomplex. -/
noncomputable abbrev componentIso (n : ℕ) :
    (I.cochainComplex.restriction embeddingUpNat).X n ≅ I.cocomplex.X n :=
  I.cochainComplex.restrictionXIso embeddingUpNat
      (i := n) (i' := Int.ofNat n) rfl ≪≫
    I.cochainComplexXIso (Int.ofNat n) n rfl

namespace Map

variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

end Map

end Restriction

end CategoryTheory.InjectiveResolution
