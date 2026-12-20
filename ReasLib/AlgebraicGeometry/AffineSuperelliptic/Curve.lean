/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# The affine plane curve `y ^ ℓ = x * (x - 1) ^ 3`

This module constructs the affine hypersurface `y ^ ℓ = x * (x - 1) ^ 3` in
`AffineSpaceOverField k 2`, as a scheme over `k`, together with the closed
immersion into affine 2-space.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineSuperelliptic

/-- The plane equation `X 1 ^ ℓ - X 0 * (X 0 - 1) ^ 3` in `k[x, y]`. -/
def relation (k : Type u) [Field k] (ℓ : ℕ) : MvPolynomial (Fin 2) k :=
  X 1 ^ ℓ - X 0 * (X 0 - 1) ^ 3

/-- The principal relation ideal of the affine plane curve. -/
def relationIdeal (k : Type u) [Field k] (ℓ : ℕ) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {relation k ℓ}

/-- The coordinate ring `k[x, y] ⧸ (y ^ ℓ - x * (x - 1) ^ 3)`. -/
abbrev CoordinateRing (k : Type u) [Field k] (ℓ : ℕ) : Type u :=
  MvPolynomial (Fin 2) k ⧸ relationIdeal k ℓ

/-- The class of the first coordinate, corresponding to the source variable `x`. -/
def coordX (k : Type u) [Field k] (ℓ : ℕ) : CoordinateRing k ℓ :=
  Ideal.Quotient.mk (relationIdeal k ℓ) (X 0)

/-- The class of the second coordinate, corresponding to the source variable `y`. -/
def coordY (k : Type u) [Field k] (ℓ : ℕ) : CoordinateRing k ℓ :=
  Ideal.Quotient.mk (relationIdeal k ℓ) (X 1)

/-- The affine scheme `Spec (k[x, y] ⧸ (y ^ ℓ - x * (x - 1) ^ 3)`. -/
def scheme (k : Type u) [Field k] (ℓ : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (CoordinateRing k ℓ))

/-- The structure morphism to `Spec k` induced by `algebraMap k (CoordinateRing k ℓ)`. -/
def toBase (k : Type u) [Field k] (ℓ : ℕ) :
    scheme k ℓ ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (CoordinateRing k ℓ)))

/-- The affine plane curve as a scheme over the field `k`. -/
def over (k : Type u) [Field k] (ℓ : ℕ) : SchemeOverField k :=
  Over.mk (toBase k ℓ)

/-- The closed immersion of the affine plane curve into affine 2-space over `k`. -/
def ι (k : Type u) [Field k] (ℓ : ℕ) : scheme k ℓ ⟶ AffineSpaceOverField k 2 :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relationIdeal k ℓ))) ≫
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.renameEquiv k
        (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2)).toRingEquiv.toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 2)) (CommRingCat.of.{u} k)).inv

end AlgebraicGeometry.AffineSuperelliptic
