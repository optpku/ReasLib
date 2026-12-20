/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite

/-!
# Relative normalization of algebraic spaces

A factorization `Y ⟶ X' ⟶ X` is a relative normalization of `X` in `Y` when the
map `X' ⟶ X` is integral and initial among integral factorizations of `Y ⟶ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A factorization `toN ≫ fromN = f` exhibits `X'` as the normalization of `X` in `Y`
when `fromN` is integral and initial among integral factorizations of `f`. -/
structure IsNormalization {S : Scheme.{u}} {X Y X' : AlgebraicSpace S}
    (f : Y ⟶ X) (toN : Y ⟶ X') (fromN : X' ⟶ X) : Prop where
  /-- The two maps factor `f`. -/
  factor : toN ≫ fromN = f
  /-- The map from the intermediate space to `X` is integral. -/
  isIntegral : IsIntegralHom fromN
  /-- Any integral factorization of `f` admits a unique comparison morphism from `X'`. -/
  existsUnique_lift : ∀ {Z : AlgebraicSpace S} (g : Y ⟶ Z) (π : Z ⟶ X)
    [IsIntegralHom π], f = g ≫ π → ∃! h : X' ⟶ Z, toN ≫ h = g ∧ h ≫ π = fromN

namespace IsNormalization

/-- A commuting triangle, integrality of `fromN`, and the unique-lift property
assemble into `IsNormalization`. -/
def of {S : Scheme.{u}} {X Y X' : AlgebraicSpace S} {f : Y ⟶ X}
    {toN : Y ⟶ X'} {fromN : X' ⟶ X} (h_factor : toN ≫ fromN = f)
    (h_isIntegral : IsIntegralHom fromN)
    (h_existsUnique_lift :
      ∀ {Z : AlgebraicSpace S} (g : Y ⟶ Z) (π : Z ⟶ X) [IsIntegralHom π],
        f = g ≫ π → ∃! h : X' ⟶ Z, toN ≫ h = g ∧ h ≫ π = fromN) :
    IsNormalization f toN fromN :=
  ⟨h_factor, h_isIntegral, h_existsUnique_lift⟩

end IsNormalization

end AlgebraicGeometry.AlgebraicSpace
