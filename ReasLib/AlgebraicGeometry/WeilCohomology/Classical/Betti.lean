/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.Classical

/-!
# Classical Weil cohomology imports for Betti theory

This module re-exports the classical Weil cohomology context for smooth
projective varieties, including the coefficient field, product and point data,
and graded Chow and cohomology algebras used to state the axioms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w x y z v₁ v₂ x₁ x₂

namespace WeilCohomology.ClassicalTheory

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {F : Type v} [Field F] [CharZero F]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable {pointCycle : CHgrade point 0}

variable {F₁ : Type v₁} [Field F₁] [CharZero F₁]
variable {F₂ : Type v₂} [Field F₂] [CharZero F₂]
variable {H₁ : V → Type x₁} {H₂ : V → Type x₂}
variable [∀ X, Ring (H₁ X)] [∀ X, Algebra F₁ (H₁ X)]
variable [∀ X, Ring (H₂ X)] [∀ X, Algebra F₂ (H₂ X)]
variable {Hgrade₁ : ∀ X, ℤ → Submodule F₁ (H₁ X)}
variable {Hgrade₂ : ∀ X, ℤ → Submodule F₂ (H₂ X)}
variable [∀ X, GradedAlgebra (Hgrade₁ X)] [∀ X, GradedAlgebra (Hgrade₂ X)]

end WeilCohomology.ClassicalTheory
