/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Complement

/-! A source-facing bridge for the reusable étale complement API. -/

@[expose] public section

universe u

#check (Algebra.IsEtaleOverComplement :
  {A : Type u} → [CommRing A] → Ideal A → (B : Type u) → [CommRing B] →
    [Algebra A B] → Prop)

