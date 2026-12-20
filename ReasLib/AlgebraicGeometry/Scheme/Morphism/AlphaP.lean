/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.RingTheory.AdjoinRoot
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Root-adjunction covers in characteristic `p`

For a prime `p`, `adjoinRootAlphaPHom` is the morphism
`Spec (R[z] / (z^p - c)) ⟶ Spec R`. In characteristic `p`, an `IsAlphaPCover`
has this form over an affine open cover of the target.

`IsFiniteCompositionOfAlphaPCover` describes finite composites of these covers,
including the identity as the empty composite. `IsIteratedAlphaPCover` requires
such a factorization after restriction to each member of an affine open cover
of the target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The affine `α_p`-cover `Spec(R[z] / (z^p - c)) ⟶ Spec(R)` attached to an
element `c` of a commutative ring `R`. -/
noncomputable def adjoinRootAlphaPHom (R : Type u) [CommRing R] (c : R) :
    Spec (.of (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))) ⟶ Spec (.of R) :=
  Spec.map
    (CommRingCat.ofHom
      (algebraMap R (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))))

/-- A morphism in characteristic `p` is an `α_p`-cover if, locally on the target,
it is the morphism obtained by adjoining a `p`-th root of a function. -/
class IsAlphaPCover {X Y : Scheme.{u}} [Scheme.IsCharP X p] [Scheme.IsCharP Y p]
    (f : X ⟶ Y) : Prop where
  /-- An affine open cover on which the morphism has root-adjunction presentations. -/
  exists_adjoinRoot :
    ∃ (𝒰 : Y.AffineOpenCover.{u}), ∀ i : 𝒰.I₀,
      ∃ (R : Type u) (hR : CommRing R) (c : R)
        (eSrc : (Limits.pullback f (𝒰.f i)) ≅
          Spec (.of (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))))
        (eTgt : 𝒰.openCover.X i ≅ Spec (.of R)),
        eSrc.hom ≫ adjoinRootAlphaPHom p R c =
          𝒰.openCover.pullbackHom f i ≫ eTgt.hom

/-- A finite composition of `α_p`-covers. -/
inductive IsFiniteCompositionOfAlphaPCover :
    {X Y : Scheme.{u}} → (X ⟶ Y) → Prop
  /-- The empty composition is the identity morphism. -/
  | id (X : Scheme.{u}) [Scheme.IsCharP X p] :
      IsFiniteCompositionOfAlphaPCover (𝟙 X)
  /-- A single root-adjunction cover is a finite composition. -/
  | ofAlphaP {X Y : Scheme.{u}} [Scheme.IsCharP X p] [Scheme.IsCharP Y p]
      (f : X ⟶ Y) : IsAlphaPCover p f →
      IsFiniteCompositionOfAlphaPCover f
  /-- Finite compositions are closed under composition. -/
  | comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
      IsFiniteCompositionOfAlphaPCover f →
        IsFiniteCompositionOfAlphaPCover g →
          IsFiniteCompositionOfAlphaPCover (f ≫ g)

/-- An iterated `α_p`-cover is a morphism which, locally on the target, is a
finite composition of `α_p`-covers. -/
class IsIteratedAlphaPCover {X Y : Scheme.{u}} [Scheme.IsCharP X p]
    [Scheme.IsCharP Y p] (f : X ⟶ Y) : Prop where
  /-- Locally on the target, the morphism is a finite composition of `α_p`-covers. -/
  exists_affineCover :
    ∃ (𝒰 : Y.AffineOpenCover.{u}),
      ∀ i : 𝒰.I₀, IsFiniteCompositionOfAlphaPCover p
        (𝒰.openCover.pullbackHom f i)

end AlgebraicGeometry
