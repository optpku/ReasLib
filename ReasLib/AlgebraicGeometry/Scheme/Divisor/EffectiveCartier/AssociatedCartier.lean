/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.Topology.Sheaves.Glue

/-!
# Cartier divisor associated to an effective Cartier divisor

On an arbitrary scheme, an effective Cartier divisor determines a Cartier divisor
by gluing the local classes of its nonzerodivisor equations in `𝒦_S^⁎ / 𝒪_S^⁎`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}
variable [HasSheafify (Opens.grothendieckTopology S.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology S.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- The meromorphic unit on `U` represented by a meromorphic-function denominator. -/
def meromorphicUnitOfDenominator {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op U))ˣ :=
  let G := S.toLocallyRingedSpace.meromorphicFunctionDenominators
  Units.map
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology S.toTopCat)
          G.localizationPresheaf).app (op U)).hom.toMonoidHom
    (IsLocalization.map_units (G.localizationPresheaf.obj (op U)) ⟨f, hf⟩).unit

/-- An affine local equation consists of an affine open and a specified nonzerodivisor
that generates the ideal of the divisor there. -/
def effectiveCartierLocalEquation (D : S.IdealSheafData) : Type u :=
  Σ U : S.affineOpens,
    {f : Γ(S, U) //
      f ∈ nonZeroDivisors (Γ(S, U)) ∧ D.ideal U = Ideal.span ({f} : Set (Γ(S, U)))}

/-- The open family formed by the support complement and every affine open equipped with
a nonzerodivisor equation for the divisor. -/
def effectiveCartierCover (D : S.IdealSheafData) :
    Option (effectiveCartierLocalEquation D) → S.Opens :=
  fun i ↦
    match i with
    | none => D.support.compl
    | some e => (e.1 : S.Opens)

end AlgebraicGeometry.Scheme
