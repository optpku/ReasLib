/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
public import ReasLib.RingTheory.Localization.TotalQuotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic-point coproducts over affine opens

The map from a scheme to the coproduct of the spectra of its generic-point
residue fields gives an explicit algebra structure on sections over the
preimage of an affine open. For a reduced scheme with finitely many components
on compact opens, these sections form the total quotient ring.
-/

@[expose] public section

open scoped AlgebraicGeometry nonZeroDivisors
open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace GenericPointCoproduct.Affine

/-- The algebra structure on sections over an affine preimage induced by the
generic-point coproduct morphism. -/
@[reducible]
noncomputable instance sectionsAlgebra
    {X : Scheme.{u}} (U : X.affineOpens) :
    Algebra Γ(X, (U : X.Opens))
      Γ(genericPointSpectrumCoproduct X,
        genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens)) :=
  ((genericPointSpectrumCoproductTo X).app (U : X.Opens)).hom.toAlgebra

namespace TotalQuotient

end TotalQuotient

end GenericPointCoproduct.Affine

end AlgebraicGeometry
