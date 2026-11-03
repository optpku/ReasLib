/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Independence

public section

universe u

namespace RingTheory.Sequence

#check
  (RingTheory.Sequence.IsIndependent :
    {A : Type u} → [CommRing A] → {n : ℕ} → (Fin n → A) → Prop)

end RingTheory.Sequence
