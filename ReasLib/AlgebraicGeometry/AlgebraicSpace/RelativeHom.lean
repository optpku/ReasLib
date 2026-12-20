/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.Basic

/-!
# Postcomposition and identity sections of relative morphisms

Relative-morphism sheaves admit postcomposition and identity sections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {Z X B : AlgebraicSpace S}

/-- Postcomposition preserves the triangle over the base. -/
theorem postcomp_w (f : X ⟶ Z) (g : Z ⟶ B) {T : Over S}
    (p : Pair g (f ≫ g) T) :
    (BaseChangeMorphism.toMap p.b ≫ f) ≫ g = pullback.fst p.a g ≫ p.a :=
  (Category.assoc (BaseChangeMorphism.toMap p.b) f g).trans
    (BaseChangeMorphism.toMap_comm p.b)

/-- Postcompose a relative morphism with a morphism to `Z`. -/
def postcompPoint (f : X ⟶ Z) (g : Z ⟶ B) {T : Over S}
    (p : Pair g (f ≫ g) T) : Pair g g T :=
  mk p.a (BaseChangeMorphism.ofMap
    (BaseChangeMorphism.toMap p.b ≫ f) (postcomp_w f g p))

/-- The identity of the base change of `Z` defines a relative endomorphism. -/
def idSectionPoint (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) : Pair g g T :=
  mk a (𝟙 (Over.mk (pullback.fst a g)))

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
