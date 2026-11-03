/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Data.Nat.Prime.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

/-- The canonical morphism `Spec (ZMod p) ⟶ Spec ℤ` induced by `Int.castRingHom (ZMod p)`. -/
def specZModToSpecInt (p : ℕ) :
    Spec (CommRingCat.of (ZMod p)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p)))

/-- The canonical morphism `Spec ℚ ⟶ Spec ℤ` induced by `algebraMap ℤ ℚ`. -/
def specRatToSpecInt :
    Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

/-- The coproduct of `Spec (ZMod p)` over all primes `p`, as a scheme over `Spec ℤ`. -/
def sigmaSpecZMod : Scheme :=
  ∐ fun p : Nat.Primes ↦ Spec (CommRingCat.of (ZMod (p : ℕ)))

/-- The structure morphism `sigmaSpecZMod ⟶ Spec ℤ` obtained by descending the family
`specZModToSpecInt`. -/
def sigmaSpecZModToSpecInt : sigmaSpecZMod ⟶ Spec (CommRingCat.of ℤ) :=
  Sigma.desc fun p : Nat.Primes ↦ specZModToSpecInt (p : ℕ)

end AlgebraicGeometry
