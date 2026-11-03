/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w x

namespace WeilCohomology

variable {V : Type u} [Category.{v} V]
variable {F : Type w} [Field F] [CharZero F]
variable (H : V → Type x) [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
variable (pullback : ∀ {X Y : V}, (X ⟶ Y) → H Y →ₐ[F] H X)
variable (pushforward : ∀ {X Y : V}, (X ⟶ Y) → H X →ₗ[F] H Y)
variable (trace : ∀ X : V, H X →ₗ[F] F)

/- Lemma 45.7.1 (1): assuming data (D1) and (D3) satisfying Poincaré duality (A),
for a morphism `f : X ⟶ Y` of smooth projective varieties the pushforward satisfies
`f₍*₎ (f⁎ b * a) = b * f₍*₎ a`. Here `H X` denotes total cohomology and `trace X`
is the top-degree trace, extended by zero outside the top degree. -/

/- Lemma 45.7.1 (2): assuming data (D1) and (D3) satisfying Poincaré duality (A),
for morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of smooth projective varieties,
pushforward is functorial: `g₍*₎ ∘ f₍*₎ = (f ≫ g)₍*₎`. -/

end WeilCohomology
