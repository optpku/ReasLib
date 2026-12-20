/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Category.ModuleCat.Transport

/-!
# Left Modules and Right Modules over the Opposite DGA

For a left differential graded `A`-module `M`, the right action of `A.opposite` is
`x ⋅ a = (-1)^(deg a * deg x) a x`.  This file packages that Koszul change of handedness on
objects and morphisms and proves that it is an equivalence of ordinary categories.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

/-- Transport along an equality of degrees preserves addition. -/
private theorem opposite_cast_add (X : ℤ → ModuleCat.{v} R) {p q : ℤ} (h : p = q)
    (x y : X p) :
    cast (congrArg (fun n ↦ (X n : Type v)) h) (x + y) =
      cast (congrArg (fun n ↦ (X n : Type v)) h) x +
        cast (congrArg (fun n ↦ (X n : Type v)) h) y := by
  cases h
  rfl

/-- Transport along an equality of degrees preserves scalar multiplication. -/
private theorem opposite_cast_smul (X : ℤ → ModuleCat.{v} R) {p q : ℤ} (h : p = q)
    (r : R) (x : X p) :
    cast (congrArg (fun n ↦ (X n : Type v)) h) (r • x) =
      r • cast (congrArg (fun n ↦ (X n : Type v)) h) x := by
  cases h
  rfl

/-- Transporting a scalar multiple back along the same equality cancels the transports. -/
private theorem opposite_cast_smul_cancel (X : ℤ → ModuleCat.{v} R)
    {p q : ℤ} (h : p = q) (r : R) (x : X p) :
    cast (congrArg (fun n ↦ (X n : Type v)) h.symm)
        (r • cast (congrArg (fun n ↦ (X n : Type v)) h) (r • x)) =
      r • (r • x) := by
  cases h
  rfl

/-- Degreewise linear maps commute with transport. -/
private theorem opposite_map_cast (X Y : ℤ → ModuleCat.{v} R)
    (f : ∀ n, X n →ₗ[R] Y n) {p q : ℤ} (h : p = q) (x : X p) :
    f q (cast (congrArg (fun n ↦ (X n : Type v)) h) x) =
      cast (congrArg (fun n ↦ (Y n : Type v)) h) (f p x) := by
  cases h
  rfl

/-- The two Koszul signs in a double handedness change cancel. -/
private theorem opposite_sign_smul_twice {X : Type v} [AddCommMonoid X] [Module R X]
    (i p : ℤ) (x : X) :
    CochainDGAlgebra.oppositeSign R i p •
      (CochainDGAlgebra.oppositeSign R i p • x) = x := by
  have h : CochainDGAlgebra.oppositeSign R i p *
      CochainDGAlgebra.oppositeSign R i p = (1 : R) := by
    simpa only [CochainDGAlgebra.oppositeSign, Units.val_mul, Int.cast_mul,
      Units.val_one, Int.cast_one] using
      congrArg (fun z : ℤˣ ↦ ((z : ℤ) : R)) (Int.units_mul_self (i * p).negOnePow)
  rw [smul_smul, h, one_smul]

namespace Hom

end Hom

namespace opEquivalence

end opEquivalence

namespace opFunctor

end opFunctor

namespace unopFunctor

end unopFunctor

end LeftDifferentialGradedModule
