/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Neighborhood.LocalConsequences
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# One etale neighborhood of a closed subset

@stack 07M0

Pointwise etale basic-open neighborhoods of a closed subset can be replaced by one principal
localization whose defining element is a unit modulo the closed-subset ideal.
-/

open PrimeSpectrum
open scoped PrimeSpectrum

universe u v

namespace Algebra

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Algebra
