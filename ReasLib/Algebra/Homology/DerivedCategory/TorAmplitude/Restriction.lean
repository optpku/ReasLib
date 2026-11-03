/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.RingHom
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor amplitude under restriction of scalars

@stack 066J
@stack 066K

For an explicit ring homomorphism `f : A →+* B`, restricting a complex with Tor amplitude
`[a, b]` shifts the lower endpoint by a Tor-dimension bound for the target of `f` as an
`A`-module.  The flat case is the degree-zero specialization.  Both statements use the canonical
target module and derived restriction functor, so no ambient `Algebra A B` instance is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.HasTorAmplitudeIn

variable {A B : Type u} [CommRing A] [CommRing B]

/- Proof strategy: compare an `A`-linear tensor test after restriction with a `B`-linear test
whose first factor is derived-extended along `f`; combine the target module's interval
`[-d, 0]` with the interval `[a, b]`. -/

/- Proof strategy: convert `hf` to Tor dimension at most zero for `f.targetModule`, apply
`restrictScalars_of_torDimensionLE` with `d = 0`, and simplify the lower endpoint. -/

end CategoryTheory.DerivedCategory.HasTorAmplitudeIn
