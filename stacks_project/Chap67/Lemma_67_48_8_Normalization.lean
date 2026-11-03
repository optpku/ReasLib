/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Coproduct

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-! The reusable relative-normalization and binary-coproduct API is owned by
`ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Coproduct`. -/

#check (IsNormalization :
  ∀ {S : Scheme.{u}} {X Y X' : AlgebraicSpace S},
    (Y ⟶ X) → (Y ⟶ X') → (X' ⟶ X) → Prop)

#check (IsNormalization.of :
  ∀ {S : Scheme.{u}} {X Y X' : AlgebraicSpace S} {f : Y ⟶ X}
    {toN : Y ⟶ X'} {fromN : X' ⟶ X},
    (toN ≫ fromN = f) → IsIntegralHom fromN →
      (∀ {Z : AlgebraicSpace S} (g : Y ⟶ Z) (π : Z ⟶ X) [IsIntegralHom π],
        f = g ≫ π → ∃! h : X' ⟶ Z, toN ≫ h = g ∧ h ≫ π = fromN) →
      IsNormalization f toN fromN)

#check (normalizationCoproductSummand :
  ∀ {S : Scheme.{u}} (X₁ X₂ : AlgebraicSpace S),
    WalkingPair → AlgebraicSpace S)

end AlgebraicGeometry.AlgebraicSpace
