/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Unramified.Kaehler
public import ReasLib.RingTheory.Unramified.Closure
public import ReasLib.RingTheory.Unramified.Basic
import StacksCheckRecall

/-!
# Closure and approximation properties of unramified maps

@stack 00UV
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]

/-! Lemma 10.151.3 (00UV): generic closure properties. -/

@[stacks 00UV "unramified base change"]
#check @Algebra.Unramified.baseChange

@[stacks 00UV "composition of unramified maps"]
#check @Algebra.Unramified.comp

@[stacks 00UV "principal localizations are unramified"]
#check @Algebra.Unramified.of_isLocalization_Away

/-! The four Kähler criteria, each in finite-type and finite-presentation form. -/

@[stacks 00UV "closed-fiber Kahler base comparison"]
#check @PrimeSpectrum.Fiber.kaehlerBase

@[stacks 00UV "closed-fiber Kahler residue comparison"]
#check @PrimeSpectrum.Fiber.kaehlerResidue

/-! Local-to-global closure. -/

end Algebra
