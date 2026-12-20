/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.GroupScheme
public import ReasLib.RingTheory.Localization.Away.PolynomialPresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Cyclotomic coordinate presentations for group schemes

Over the cyclotomic integer ring with root `ζ`, put `π = ζ - 1`. This module
presents affine schemes `G` and `H` by inverting `1 + πs` and `1 + π^ℓ t` in
their respective polynomial coordinate rings. It gives the polynomial
comultiplication formulas. For parameter `a`, the coordinate is sent to
`x₁ + x₂ + a x₁x₂`, so `1 + ax` maps to the product of the two copies of
the inverted element.

The module also defines the monic polynomial whose roots are the partial
geometric sums of `ζ`, the coordinate quotient defining its zero locus in
`G`, and the product coordinate ring, counit, and inversion of the constant
cyclic group scheme.
-/

@[expose] public section

open Polynomial TensorProduct CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

/-- The cyclotomic integer ring `A = ℤ[ζ]` for a prime `ℓ`. -/
public abbrev cyclotomicIntegers (ℓ : ℕ) : Type :=
  AdjoinRoot (cyclotomic ℓ ℤ)

/-- The uniformizer `π = ζ - 1` in the cyclotomic integers. -/
public noncomputable def presentationPi (ℓ : ℕ) : cyclotomicIntegers ℓ :=
  AdjoinRoot.root (cyclotomic ℓ ℤ) - 1

/-- The monic degree-`ℓ` polynomial `Φ` uniquely determined by
`(π s + 1) ^ ℓ - 1 = π ^ ℓ Φ(s)`. It is the monic polynomial with roots
`σ_i = ∑_{k < i} ζ ^ k = (ζ ^ i - 1) / π`. -/
public noncomputable def presentationPhi (ℓ : ℕ) :
    Polynomial (cyclotomicIntegers ℓ) :=
  ∏ i ∈ Finset.range ℓ,
    (X - C (∑ k ∈ Finset.range i, AdjoinRoot.root (cyclotomic ℓ ℤ) ^ k))

/-- Coordinate ring of `G`: `A[s, 1 / (π s + 1)]`. -/
public noncomputable abbrev presentationGCoord (ℓ : ℕ) : Type :=
  Localization.Away (C (presentationPi ℓ) * X + 1)

/-- Coordinate ring of `H`: `A[t, 1 / (π ^ ℓ t + 1)]`. -/
public noncomputable abbrev presentationHCoord (ℓ : ℕ) : Type :=
  Localization.Away (C (presentationPi ℓ ^ ℓ) * X + 1)

/-- The distinguished coordinate `s` on `G`. -/
public noncomputable def presentationG_s (ℓ : ℕ) : presentationGCoord ℓ :=
  algebraMap (Polynomial (cyclotomicIntegers ℓ)) (presentationGCoord ℓ) X

/-- The distinguished coordinate `t` on `H`. -/
public noncomputable def presentationH_t (ℓ : ℕ) : presentationHCoord ℓ :=
  algebraMap (Polynomial (cyclotomicIntegers ℓ)) (presentationHCoord ℓ) X

/-- `G` as an affine scheme over `Spec A`. -/
public noncomputable def presentationGOver (ℓ : ℕ) :
    Over (Spec (CommRingCat.of (cyclotomicIntegers ℓ))) :=
  Over.mk
    (Spec.map
      (CommRingCat.ofHom
        (algebraMap (cyclotomicIntegers ℓ) (presentationGCoord ℓ))))

/-- `H` as an affine scheme over `Spec A`. -/
public noncomputable def presentationHOver (ℓ : ℕ) :
    Over (Spec (CommRingCat.of (cyclotomicIntegers ℓ))) :=
  Over.mk
    (Spec.map
      (CommRingCat.ofHom
        (algebraMap (cyclotomicIntegers ℓ) (presentationHCoord ℓ))))

/-- Left and right copies of the coordinate `s` in `G ⊗_A G`. -/
public noncomputable def presentationG_sLeft (ℓ : ℕ) :
    presentationGCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationGCoord ℓ :=
  Algebra.TensorProduct.includeLeft (S := cyclotomicIntegers ℓ)
    (presentationG_s ℓ)

/-- Right copy of the coordinate `s` in `G ⊗_A G`. -/
public noncomputable def presentationG_sRight (ℓ : ℕ) :
    presentationGCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationGCoord ℓ :=
  Algebra.TensorProduct.includeRight (R := cyclotomicIntegers ℓ)
    (presentationG_s ℓ)

/-- Image of the denominator `π s + 1` under comultiplication. -/
public noncomputable def presentationGComulDenom (ℓ : ℕ) :
    presentationGCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationGCoord ℓ :=
  1 + presentationPi ℓ •
    (presentationG_sLeft ℓ + presentationG_sRight ℓ +
      presentationPi ℓ • (presentationG_sLeft ℓ * presentationG_sRight ℓ))

/-- Inverse of the comultiplied denominator. -/
public noncomputable def presentationGComulDenomInv (ℓ : ℕ) :
    presentationGCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationGCoord ℓ :=
  Algebra.TensorProduct.includeLeft (S := cyclotomicIntegers ℓ)
      (IsLocalization.Away.invSelf (C (presentationPi ℓ) * X + 1)) *
    Algebra.TensorProduct.includeRight (R := cyclotomicIntegers ℓ)
      (IsLocalization.Away.invSelf (C (presentationPi ℓ) * X + 1))

/-- The polynomial comultiplication of `G` sends `s` to
`s ⊗ 1 + 1 ⊗ s + π (s ⊗ s)`. -/
public noncomputable def presentationGComulPoly (ℓ : ℕ) :
    Polynomial (cyclotomicIntegers ℓ) →ₐ[cyclotomicIntegers ℓ]
      presentationGCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationGCoord ℓ :=
  aeval
    (presentationG_sLeft ℓ + presentationG_sRight ℓ +
      presentationPi ℓ • (presentationG_sLeft ℓ * presentationG_sRight ℓ))

/-- Left and right copies of the coordinate `t` in `H ⊗_A H`. -/
public noncomputable def presentationH_tLeft (ℓ : ℕ) :
    presentationHCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationHCoord ℓ :=
  Algebra.TensorProduct.includeLeft (S := cyclotomicIntegers ℓ)
    (presentationH_t ℓ)

/-- Right copy of the coordinate `t` in `H ⊗_A H`. -/
public noncomputable def presentationH_tRight (ℓ : ℕ) :
    presentationHCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationHCoord ℓ :=
  Algebra.TensorProduct.includeRight (R := cyclotomicIntegers ℓ)
    (presentationH_t ℓ)

/-- Image of the denominator `π ^ ℓ t + 1` under comultiplication. -/
public noncomputable def presentationHComulDenom (ℓ : ℕ) :
    presentationHCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationHCoord ℓ :=
  1 + (presentationPi ℓ ^ ℓ) •
    (presentationH_tLeft ℓ + presentationH_tRight ℓ +
      (presentationPi ℓ ^ ℓ) • (presentationH_tLeft ℓ * presentationH_tRight ℓ))

/-- Inverse of the comultiplied denominator of `H`. -/
public noncomputable def presentationHComulDenomInv (ℓ : ℕ) :
    presentationHCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationHCoord ℓ :=
  Algebra.TensorProduct.includeLeft (S := cyclotomicIntegers ℓ)
      (IsLocalization.Away.invSelf (C (presentationPi ℓ ^ ℓ) * X + 1)) *
    Algebra.TensorProduct.includeRight (R := cyclotomicIntegers ℓ)
      (IsLocalization.Away.invSelf (C (presentationPi ℓ ^ ℓ) * X + 1))

/-- The polynomial comultiplication of `H`. -/
public noncomputable def presentationHComulPoly (ℓ : ℕ) :
    Polynomial (cyclotomicIntegers ℓ) →ₐ[cyclotomicIntegers ℓ]
      presentationHCoord ℓ ⊗[cyclotomicIntegers ℓ] presentationHCoord ℓ :=
  aeval
    (presentationH_tLeft ℓ + presentationH_tRight ℓ +
      (presentationPi ℓ ^ ℓ) • (presentationH_tLeft ℓ * presentationH_tRight ℓ))

/-- Coordinate ring of the finite constant group scheme `underline(Z / ℓ Z)_A`,
as the product ring `A^(ZMod ℓ)`. -/
public abbrev constantZModCoord (ℓ : ℕ) : Type :=
  ZMod ℓ → cyclotomicIntegers ℓ

/-- The constant scheme `Spec (A^(ZMod ℓ))` over `Spec A`, equivalently the
coproduct `∐_{i : ZMod ℓ} Spec A`. -/
public noncomputable def constantZModOver (ℓ : ℕ) :
    Over (Spec (CommRingCat.of (cyclotomicIntegers ℓ))) :=
  Over.mk
    (Spec.map
      (CommRingCat.ofHom
        (algebraMap (cyclotomicIntegers ℓ) (constantZModCoord ℓ))))

/-- The `A`-coordinate of the section `σ_i`, equal to `(ζ ^ i - 1) / π`. -/
public noncomputable def sigmaCoord (ℓ : ℕ) (i : ZMod ℓ) :
    cyclotomicIntegers ℓ :=
  ∑ k ∈ Finset.range i.val, AdjoinRoot.root (cyclotomic ℓ ℤ) ^ k

/-- The closed subscheme `Φ(s) = 0` in `G`. -/
public noncomputable def presentationKernelCoord (ℓ : ℕ) : Type :=
  presentationGCoord ℓ ⧸
    Ideal.span {Polynomial.aeval (presentationG_s ℓ) (presentationPhi ℓ)}

/-- Evaluation at `0` is the counit of the constant group scheme. -/
public noncomputable def constantZModCounit (ℓ : ℕ) :
    constantZModCoord ℓ →+* cyclotomicIntegers ℓ :=
  Pi.evalRingHom (fun _ : ZMod ℓ => cyclotomicIntegers ℓ) 0

/-- Inversion on coproduct components sends `i` to `-i`. -/
public noncomputable def constantZModInvHom (ℓ : ℕ) :
    constantZModCoord ℓ →+* constantZModCoord ℓ :=
  RingHom.pi fun i : ZMod ℓ =>
    Pi.evalRingHom (fun _ : ZMod ℓ => cyclotomicIntegers ℓ) (-i)

end AlgebraicGeometry.GroupScheme
