/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.FormalSpace.AdicDiagram

/-!
# Affine stages of an I-adic formal spectrum

The `ℕ`-indexed diagram of affine thickenings `Spec(A ⧸ I ^ (n + 1))` over a
scheme `S`, and its Yoneda colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The affine stage `Spec(A ⧸ I ^ (n + 1))` over the base scheme. -/
def powerStage {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) : Over S :=
  AdicPresentation.stage structureHom I n

/-- The morphism from the `n`-th power stage to `Spec(A)` over `S`. -/
def powerStageToSpec {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) :
    powerStage structureHom I n ⟶ Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))) rfl

/-- The transition between quotient-power stages is induced by the quotient factor map. -/
def powerTransition {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) {m n : ℕ} (transitionHom : m ⟶ n) :
    powerStage structureHom I m ⟶ powerStage structureHom I n :=
  AdicPresentation.quotientMap structureHom
    (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom transitionHom)))

/-- The diagram of affine power thickenings indexed by `ℕ`. -/
def powerThickenings {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) : ℕ ⥤ Over S :=
  AdicPresentation.diagram structureHom I

/-- The presheaf colimit of the power-stage Yoneda diagram. -/
def spfAdicCompletion {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) : (Over S)ᵒᵖ ⥤ Type u :=
  colimit (powerThickenings structureHom I ⋙ yoneda)

/-- The cocone leg from the `n`-th power stage to the presheaf colimit. -/
def spfAdicCompletionι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) :
    yoneda.obj (powerStage structureHom I n) ⟶
      spfAdicCompletion structureHom I :=
  colimit.ι (powerThickenings structureHom I ⋙ yoneda) n

end AlgebraicGeometry.AffineFormalAlgebraicSpace
