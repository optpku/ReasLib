/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Beauville–Laszlo glueing of algebraic spaces

For a ring homomorphism `R → R'` and `f : R`, write `X = Spec R`,
`U = Spec R_f`, `X' = Spec R'`, and `U' = Spec R'_f`. The category
`Spaces(U ← U' → X')` is the categorical pullback of `Over.pullback`
along `U' ⟶ U` and along `U' ⟶ X'`. The canonical functor
`Spaces/X ⥤ Spaces(U ← U' → X')` sends `Y ⟶ X` to
`(U ×_X Y, U' ×_X Y, X' ×_X Y)` by base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

/-- `X = Spec R` as an algebraic space over itself. -/
def space (R : Type u) [CommRing R] : AlgebraicSpace (Spec (CommRingCat.of R)) :=
  ofOver (Over.mk (𝟙 (Spec (CommRingCat.of R))))

/-- `U = Spec R_f` as an algebraic space over `Spec R`. -/
def away {R : Type u} [CommRing R] (f : R) : AlgebraicSpace (Spec (CommRingCat.of R)) :=
  ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))))

/-- `X' = Spec R'` as an algebraic space over `Spec R`. -/
def extension {R : Type u} (R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] :
    AlgebraicSpace (Spec (CommRingCat.of R)) :=
  ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

/-- `U' = Spec R'_f` as an algebraic space over `Spec R`, via the composite
`Spec R'_f ⟶ Spec R' ⟶ Spec R`. -/
def awayExtension {R : Type u} (R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] (f : R) :
    AlgebraicSpace (Spec (CommRingCat.of R)) :=
  ofOver
    (Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away (algebraMap R R' f)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R'))))

/-- The structure morphism `U ⟶ X`. -/
def awayι {R : Type u} [CommRing R] (f : R) : away f ⟶ space R :=
  yoneda.map (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
    (Category.comp_id _))

/-- The structure morphism `X' ⟶ X`. -/
def extensionι {R : Type u} (R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] :
    extension R' ⟶ space R :=
  yoneda.map (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Category.comp_id _))

/-- The structure morphism `U' ⟶ X'`. -/
def awayExtensionι {R : Type u} (R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] (f : R) :
    awayExtension R' f ⟶ extension R' :=
  yoneda.map (Over.homMk
    (Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away (algebraMap R R' f))))) rfl)

end AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing
