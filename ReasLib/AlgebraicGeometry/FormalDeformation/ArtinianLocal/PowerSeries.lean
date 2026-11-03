/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Ideal
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension
public import ReasLib.AlgebraicGeometry.FormalDeformation.EssentialSurjection
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Cotangent

/-!
# The square-zero quotient `k⟦X⟧ ⧸ (X ^ 2)` in `ArtinianLocalAlgCat`

With `Λ = PowerSeries k`, the quotient `B = Λ ⧸ (X ^ 2)` is an object of
`ArtinianLocalAlgCat Λ k`, and the lift of `constantCoeff` is the residue morphism
`B ⟶ k`.
-/

@[expose] public section

open CategoryTheory IsLocalRing
open scoped PowerSeries

universe u

noncomputable section

namespace PowerSeries

/-- The algebra structure on the coefficient ring induced by constant coefficient. -/
@[reducible] def constantCoeffAlgebra {k : Type u} [CommRing k] : Algebra (PowerSeries k) k :=
  (constantCoeff : PowerSeries k →+* k).toAlgebra

/-- The coefficient projection makes `k` into a `PowerSeries k`-algebra. -/
instance algebraConstantCoeff {k : Type u} [CommRing k] : Algebra (PowerSeries k) k :=
  constantCoeffAlgebra

/-- The structure map `PowerSeries k →+* k` is `constantCoeff`. -/
theorem algebraMap_eq_constantCoeff {k : Type u} [CommRing k] :
    algebraMap (PowerSeries k) k = constantCoeff := rfl

/-- The principal ideal `(X ^ 2)` in `PowerSeries k`. -/
def xSqIdeal (k : Type u) [CommRing k] : Ideal (PowerSeries k) :=
  Ideal.span {X ^ 2}

/-- `X ^ 2` generates `xSqIdeal k`. -/
theorem xSqIdeal_eq_span (k : Type u) [CommRing k] :
    xSqIdeal k = Ideal.span {X ^ 2} := rfl

end PowerSeries

open PowerSeries

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
