/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Topology.KrullDimension
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Effective Cartier divisor approximations

This file owns finite weighted sums of effective Cartier divisors and the approximation relation
which records equality with a closed subscheme away from codimension two.
-/

@[expose] public section

open AlgebraicGeometry
open Set TopologicalSpace
open scoped BigOperators

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}
variable {ι : Type v}

/-- A subset of the underlying topological space of `X` has irreducible components of codimension
at least `k` if every maximal irreducible closed subset contained in it has `coheight` at least
`k`. -/
def irreducibleComponentsCodimAtLeast (k : ℕ) (F : Set X) : Prop :=
  ∀ Z : IrreducibleCloseds X,
    Maximal (fun Y : IrreducibleCloseds X ↦ (Y : Set X) ⊆ F) Z →
      (k : ℕ∞) ≤ Order.coheight Z

/-- A subset has irreducible components of codimension at least `k` exactly when each maximal
irreducible closed subset that it contains has `coheight` at least `k`. -/
theorem irreducibleComponentsCodimAtLeast_iff (k : ℕ) (F : Set X) :
    irreducibleComponentsCodimAtLeast k F ↔
      ∀ Z : IrreducibleCloseds X,
        Maximal (fun Y : IrreducibleCloseds X ↦ (Y : Set X) ⊆ F) Z →
          (k : ℕ∞) ≤ Order.coheight Z := Iff.rfl

/-- The finite weighted sum of a family of effective Cartier divisors, expressed as the product
of the corresponding powers of ideal-sheaf data. -/
def effectiveCartierDivisorWeightedSum (a : ι →₀ ℕ)
    (D : ι → X.IdealSheafData) : X.IdealSheafData :=
  a.prod (fun i n ↦ D i ^ n)

/-- A finite weighted sum of effective Cartier divisors is the `Finsupp` product of the
corresponding powers of ideal-sheaf data. -/
theorem effectiveCartierDivisorWeightedSum_def (a : ι →₀ ℕ)
    (D : ι → X.IdealSheafData) :
    effectiveCartierDivisorWeightedSum a D = a.prod (fun i n ↦ D i ^ n) := rfl

/-- Two closed subschemes of `X` agree away from codimension `2` if they coincide after
restriction to some open subscheme of `X` whose complement in the support of the second subscheme
has irreducible components of codimension at least `2`. -/
def agreesAwayFromCodimensionTwo (D Z : X.IdealSheafData) : Prop :=
  ∃ U : X.Opens,
    D.comap U.ι = Z.comap U.ι ∧
      irreducibleComponentsCodimAtLeast 2 (((Z.support : Set X) \ (U : Set X)) : Set X)

/-- Two closed subschemes agree away from codimension `2` exactly when they become equal on an
open subscheme whose omitted part of the second support has codimension at least `2`. -/
theorem agreesAwayFromCodimensionTwo_iff (D Z : X.IdealSheafData) :
    D.agreesAwayFromCodimensionTwo Z ↔
      ∃ U : X.Opens,
        D.comap U.ι = Z.comap U.ι ∧
          irreducibleComponentsCodimAtLeast 2 (((Z.support : Set X) \ (U : Set X)) : Set X) := Iff.rfl

namespace EffectiveCartierDivisorApproximation

end EffectiveCartierDivisorApproximation

end AlgebraicGeometry.Scheme.IdealSheafData
