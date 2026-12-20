/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Limits of affine schemes in locally ringed spaces

The canonical forgetful functor from affine schemes to locally ringed spaces
preserves all small limits; the finite-limit statement in Chapter 26 is an
immediate specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AffineScheme

end AlgebraicGeometry.AffineScheme

namespace AlgebraicGeometry.SpecProduct

/-- The tensor-product spectrum, with its two canonical projections, as a
limiting binary fan. -/
@[stacks 01I4 "product cone of affine spectra"]
noncomputable def limitCone (R S : CommRingCat.{u}) :
    LimitCone (pair (Spec R) (Spec S)) where
  cone := ((CommRingCat.coproductCocone R S).op).map Scheme.Spec
  isLimit :=
    BinaryFan.isLimitMapConeEquiv
      (isLimitOfPreserves Scheme.Spec
        (BinaryCofan.IsColimit.op (CommRingCat.coproductCoconeIsColimit R S)))

end AlgebraicGeometry.SpecProduct

namespace AlgebraicGeometry

/-- Lemma 26.6.7: the categorical product of two affine spectra is the
spectrum of their tensor product over `ℤ`. -/
@[stacks 01I4 "product of affine spectra"]
noncomputable def prodSpecIso (R S : CommRingCat.{u}) :
    Spec R ⨯ Spec S ≅ Spec (CommRingCat.coproductCocone R S).pt :=
  limit.isoLimitCone (SpecProduct.limitCone R S)

end AlgebraicGeometry
