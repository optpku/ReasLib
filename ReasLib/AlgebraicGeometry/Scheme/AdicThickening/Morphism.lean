/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.AdicThickening

/-!
# Base change of morphisms to adic stages

A morphism over `Spec(A)` induces maps between the chosen fibre products
`X ×_S S_n` and `Y ×_S S_n` by `pullback.map`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AdicThickening

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- The base change of a morphism `G : X ⟶ Y` over `Spec(A)` to the adic stage `S_n`. -/
def stageMap {Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of A))
    (fY : Y ⟶ Spec (CommRingCat.of A)) (I : Ideal A) (G : X ⟶ Y)
    (hG : G ≫ fY = fX) (n : ℕ+) : stage fX I n ⟶ stage fY I n :=
  pullback.map fX (toAmbient I n) fY (toAmbient I n) G
    (𝟙 (spec I n)) (𝟙 (Spec (CommRingCat.of A)))
    ((Category.comp_id fX).trans hG.symm)
    ((Category.comp_id (toAmbient I n)).trans (Category.id_comp (toAmbient I n)).symm)

end AlgebraicGeometry.Scheme.AdicThickening
