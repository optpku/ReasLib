/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Ring.ULift
public import ReasLib.NumberTheory.Padics.Localization

/-!
# The p-adic base in crystalline cohomology

The affine space and the squared origin have the same base over the
localization of the integers at the chosen prime.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Crystalline

/-- `S = Spec(ℤ_[p])`. -/
abbrev padicBase (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of ℤ_[p])

/-- The structure map `Spec(ℤ_[p]) → Spec(ℤ_(p))` induced by `ℤ_(p) → ℤ_[p]`. -/
def padicBaseStructure (p : ℕ) [Fact p.Prime] :
    padicBase p ⟶ Spec (CommRingCat.of (ULift.{0} (Int.LocalizationAtPrime p))) :=
  let e : ULift.{0} (Int.LocalizationAtPrime p) ≃+* Int.LocalizationAtPrime p :=
    ULift.ringEquiv
  Spec.map (CommRingCat.ofHom ((PadicInt.fromLocalization p).comp e.toRingHom))

end Crystalline
