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
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation

/-!
# The affine quadric cone `k[x, y, z, w] ⧸ (x * y - z * w)`

The affine hypersurface `x * y - z * w = 0` in affine
4-space over a field is a scheme over that field with a closed
immersion into `AffineSpaceOverField k 4`.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineQuadricCone

/-- The first affine coordinate `x` on `𝔸^4`. -/
def x (k : Type u) [Field k] : MvPolynomial (Fin 4) k :=
  X (0 : Fin 4)

/-- The second affine coordinate `y` on `𝔸^4`. -/
def y (k : Type u) [Field k] : MvPolynomial (Fin 4) k :=
  X (1 : Fin 4)

/-- The third affine coordinate `z` on `𝔸^4`. -/
def z (k : Type u) [Field k] : MvPolynomial (Fin 4) k :=
  X (2 : Fin 4)

/-- The fourth affine coordinate `w` on `𝔸^4`. -/
def w (k : Type u) [Field k] : MvPolynomial (Fin 4) k :=
  X (3 : Fin 4)

/-- The defining equation `x * y - z * w` of the affine quadric cone. -/
def equation (k : Type u) [Field k] : MvPolynomial (Fin 4) k :=
  x k * y k - z k * w k

/-- The principal relation ideal of the affine quadric cone. -/
def relationIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {equation k}

/-- The coordinate ring `k[x, y, z, w] ⧸ (x * y - z * w)`. -/
abbrev CoordinateRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 4) k ⧸ relationIdeal k

/-- The class of `x` in the coordinate ring. -/
def xBar (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (relationIdeal k) (x k)

/-- The class of `y` in the coordinate ring. -/
def yBar (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (relationIdeal k) (y k)

/-- The class of `z` in the coordinate ring. -/
def zBar (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (relationIdeal k) (z k)

/-- The class of `w` in the coordinate ring. -/
def wBar (k : Type u) [Field k] : CoordinateRing k :=
  Ideal.Quotient.mk (relationIdeal k) (w k)

/-- The affine scheme `Spec k[x, y, z, w] ⧸ (x * y - z * w)`. -/
def scheme (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (CoordinateRing k))

/-- The structure morphism of the affine quadric cone to `Spec k`. -/
def toBase (k : Type u) [Field k] :
    scheme k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (CoordinateRing k)))

/-- The affine quadric cone as a scheme over the field `k`. -/
def over (k : Type u) [Field k] : SchemeOverField k :=
  Over.mk (toBase k)

/-- The closed immersion of the affine quadric cone into affine 4-space over `k`. -/
def ι (k : Type u) [Field k] : scheme k ⟶ AffineSpaceOverField k 4 :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relationIdeal k))) ≫
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.renameEquiv k
        (Equiv.ulift : ULift.{u} (Fin 4) ≃ Fin 4)).toRingEquiv.toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 4)) (CommRingCat.of.{u} k)).inv

end AlgebraicGeometry.AffineQuadricCone
