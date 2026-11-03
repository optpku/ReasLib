/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.IdealPower.Limits
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Opposite

universe u

namespace CategoryTheory.CommRingCat.IdealPower.Positive

variable {A : Type u} [CommRing A]

/-- The canonical map from an `I`-adic completion to the positive quotient stage `n`. -/
noncomputable def adicCompletionEvalStage (I : Ideal A) (n : ℕ) :
    CommRingCat.of (AdicCompletion I A) ⟶ stage I n :=
  CommRingCat.ofHom (AdicCompletion.evalₐ I (n + 1))

/-- The ring-homomorphism family extracted from a cone on the positive ideal-power system. -/
noncomputable def adicCompletionConeEvalFamily
    (I : Ideal A) (s : Cone (system I)) (n : ℕ) :
    (s.pt : Type u) →+* A ⧸ I ^ n :=
  match n with
  | 0 =>
    (Ideal.Quotient.factorPow I (Nat.zero_le 1)).comp
      (s.π.app (op 0)).hom
  | n' + 1 => (s.π.app (op n')).hom

end CategoryTheory.CommRingCat.IdealPower.Positive
