/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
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
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Point-sum Cartier divisors on curves

The effective divisor `x 1 + ⋯ + x r` on a curve, realized as the product of the
reduced vanishing ideals of a tuple of closed points.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k]

/-- The effective divisor `x 1 + ⋯ + x r` on a curve, as the product of the reduced
vanishing ideals of the closed points `x i`. -/
noncomputable def pointSumDivisor (X : SchemeOverField k) [Curve X] {r : ℕ}
    (x : Fin r → X.left) (hx : ∀ i, x i ∈ closedPoints X.left) :
    X.left.IdealSheafData :=
  (Finset.univ : Finset (Fin r)).prod fun i ↦
    vanishingIdeal ⟨({x i} : Set X.left), hx i⟩

/-- Unfold the point-sum divisor as a finite product of closed-point vanishing ideals. -/
theorem pointSumDivisor_eq (X : SchemeOverField k) [Curve X] {r : ℕ}
    (x : Fin r → X.left) (hx : ∀ i, x i ∈ closedPoints X.left) :
    pointSumDivisor X x hx =
      (Finset.univ : Finset (Fin r)).prod fun i ↦
        vanishingIdeal ⟨({x i} : Set X.left), hx i⟩ :=
  rfl

end AlgebraicGeometry.Curve
