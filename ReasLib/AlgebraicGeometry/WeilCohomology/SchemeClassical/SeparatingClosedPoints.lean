/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Degree-zero cohomology and separation of closed points

The instance `moduleHgrade_of_degreeZero` makes each homogeneous
cohomology group a module over the degree-zero cohomology ring.
Multiplication by a degree-zero element preserves degree by the
graded multiplication law.

The imports also supply the geometric setting for separation of closed
points, including point closures, base change, and graded cycle classes.
-/

@[expose] public section

noncomputable section

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory

open AlgebraicGeometry CategoryTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V},
  (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

/-- Degree-zero cohomology acts on a homogeneous piece by graded multiplication,
using the commutative ring structure on the bidegree `0` piece. -/
instance moduleHgrade_of_degreeZero (X : V) (i : ℤ) :
    Module (Hgrade X (0)) (Hgrade X i) where
  smul a b :=
    ⟨(a : H X) * (b : H X),
      cast (congrArg (fun j => (a : H X) * (b : H X) ∈ Hgrade X j) (zero_add i))
        (SetLike.mul_mem_graded a.2 b.2)⟩
  one_smul b := Subtype.ext (one_mul (b : H X))
  mul_smul a a' b := Subtype.ext (mul_assoc (a : H X) (a' : H X) (b : H X))
  smul_zero a := Subtype.ext (mul_zero (a : H X))
  smul_add a b c := Subtype.ext (mul_add (a : H X) (b : H X) (c : H X))
  add_smul a a' b := Subtype.ext (add_mul (a : H X) (a' : H X) (b : H X))
  zero_smul b := Subtype.ext (zero_mul (b : H X))

end WeilCohomology.SchemeClassicalTheory
