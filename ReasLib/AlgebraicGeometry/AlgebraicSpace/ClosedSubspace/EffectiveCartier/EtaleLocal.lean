/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Étale-local characterizations of effective Cartier divisors

Principal closed subschemes and pointed affine étale presentations characterize
when a closed subspace of an algebraic space is an effective Cartier divisor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The principal closed subscheme cut out by a global section `f` of `U`, viewed
over `S`. When `U` is affine with coordinate ring `A`, this is `Spec(A / (f))`. -/
def principalSubschemeOver {S : Scheme.{u}} (U : Over S) (f : Γ(U.left, ⊤)) :
    Over S :=
  Over.mk ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι ≫ U.hom)

/-- The structure morphism of `principalSubschemeOver U f` is the composite of the
principal closed immersion with `U.hom`. -/
theorem principalSubschemeOver_hom {S : Scheme.{u}} (U : Over S)
    (f : Γ(U.left, ⊤)) :
    (principalSubschemeOver U f).hom =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι ≫ U.hom :=
  rfl

/-- The inclusion of the principal closed subscheme cut out by `f` into `U`,
viewed as a morphism of algebraic spaces over `S`. For affine `U = Spec(A)`,
its domain is `Spec(A / (f))`. -/
def principalι {S : Scheme.{u}} (U : Over S) (f : Γ(U.left, ⊤)) :
    ofOver (principalSubschemeOver U f) ⟶ ofOver U :=
  ofOverMap
    (Over.homMk (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι rfl)

/-- `principalι U f` is `ofOverMap` of the `Over S` morphism induced by the
principal closed immersion. -/
theorem principalι_spec {S : Scheme.{u}} (U : Over S) (f : Γ(U.left, ⊤)) :
    principalι U f =
      ofOverMap
        (Over.homMk
          (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι rfl) :=
  rfl

namespace ClosedSubspace

end ClosedSubspace

namespace IsEffectiveCartierDivisor

namespace existsSurjectiveEtaleScheme

end existsSurjectiveEtaleScheme

namespace forallEtaleScheme

end forallEtaleScheme

end IsEffectiveCartierDivisor

end AlgebraicGeometry.AlgebraicSpace
