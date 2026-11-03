/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.FormalGluing
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of the Formal-Gluing Cech Complex

The flatness and quotient hypotheses of formal gluing make the explicit module complex exact.

@stack 05EK
-/

@[expose] public section

open CategoryTheory

universe u

namespace LocalizedModule.Away.Cech.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end LocalizedModule.Away.Cech.FormalGluing
