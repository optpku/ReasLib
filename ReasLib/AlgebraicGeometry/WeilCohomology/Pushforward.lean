/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Algebraic setting for cohomological pushforward

For a category of objects with cohomology algebras over a characteristic-zero
field, this module sets up notation for pullback as an algebra homomorphism,
pushforward as a linear map in the opposite direction, and trace as a
linear functional on each cohomology algebra.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v w x

namespace WeilCohomology

variable {V : Type u} [Category.{v} V]
variable {F : Type w} [Field F] [CharZero F]
variable (H : V → Type x) [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
variable (pullback : ∀ {X Y : V}, (X ⟶ Y) → H Y →ₐ[F] H X)
variable (pushforward : ∀ {X Y : V}, (X ⟶ Y) → H X →ₗ[F] H Y)
variable (trace : ∀ X : V, H X →ₗ[F] F)

end WeilCohomology
