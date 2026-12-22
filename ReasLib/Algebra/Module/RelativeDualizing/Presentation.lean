/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.BasicOpen
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.QuasiFinite.FiniteType
public import ReasLib.Algebra.Module.RelativeDualizing.Localization
public import ReasLib.RingTheory.RingHom.FiniteType.QuasiFinite

/-!
# Finite models for relative dualizing modules

`Algebra.RelativeDualizingModule.Presentation` packages a factorization
`A ⟶ C ⟶ B` of a ring homomorphism with `C` finite as an `A)-module
and `Spec B ⟶ Spec C` an open immersion.

The file equips localizations of the target away from an element with
algebra structures over both the base and the finite model. It also
provides the underlying ring maps and composition of refinement maps
between finite models over the same base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace Algebra.RelativeDualizingModule

/-- An explicit finite/open presentation of a homomorphism of commutative rings. -/
structure Presentation {A B : CommRingCat.{u}} (phi : A ⟶ B) where
  /-- The finite intermediate algebra. -/
  finiteModel : CommRingCat.{u}
  /-- The map from the base to the finite model. -/
  toFinite : A ⟶ finiteModel
  /-- The map from the finite model to the target. -/
  toTarget : finiteModel ⟶ B
  /-- The two maps factor the presented homomorphism. -/
  fac : toFinite ≫ toTarget = phi
  /-- The intermediate algebra is finite over the base. -/
  finite : @Module.Finite A finiteModel _ _
    (@Algebra.toModule A finiteModel _ _ toFinite.hom.toAlgebra)
  /-- The target spectrum is open in the spectrum of the finite model. -/
  openImmersion : IsOpenImmersion (Spec.map toTarget)

namespace Presentation

/-- Construct a finite/open presentation from explicit ring maps and their defining laws. -/
def of {A B C : CommRingCat.{u}} {phi : A ⟶ B} (toFinite : A ⟶ C)
    (toTarget : C ⟶ B) (fac : toFinite ≫ toTarget = phi)
    (finite : @Module.Finite A C _ _
      (@Algebra.toModule A C _ _ toFinite.hom.toAlgebra))
    (openImmersion : IsOpenImmersion (Spec.map toTarget)) : Presentation phi where
  finiteModel := C
  toFinite := toFinite
  toTarget := toTarget
  fac := fac
  finite := finite
  openImmersion := openImmersion

/-- The canonical base algebra structure on a target localization. -/
@[reducible]
def awayTargetAlgebra {A B : CommRingCat.{u}} (phi : A ⟶ B) (b : B) :
    Algebra A (Localization.Away b) :=
  @OreLocalization.instAlgebra B _ (Submonoid.powers b) _ A _ phi.hom.toAlgebra

/-- The canonical finite-model algebra structure on a target localization. -/
@[reducible]
def awayTargetFiniteAlgebra {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P : Presentation phi) (b : B) : Algebra P.finiteModel (Localization.Away b) :=
  @OreLocalization.instAlgebra B _ (Submonoid.powers b) _ P.finiteModel _
    P.toTarget.hom.toAlgebra

/-- The underlying ring homomorphism of an explicitly based refinement. -/
def refinementRingHom {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P Q : Presentation phi)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra) :
    P.finiteModel →+* Q.finiteModel :=
  @AlgHom.toRingHom A P.finiteModel Q.finiteModel _ _ _
    P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra i

/-- The composite of two explicitly based refinements. -/
def refinementComp {A B : CommRingCat.{u}} {phi : A ⟶ B}
    (P₀ P₁ P₂ : Presentation phi)
    (i₀₁ : @AlgHom A P₀.finiteModel P₁.finiteModel _ _ _
      P₀.toFinite.hom.toAlgebra P₁.toFinite.hom.toAlgebra)
    (i₁₂ : @AlgHom A P₁.finiteModel P₂.finiteModel _ _ _
      P₁.toFinite.hom.toAlgebra P₂.toFinite.hom.toAlgebra) :
    @AlgHom A P₀.finiteModel P₂.finiteModel _ _ _
      P₀.toFinite.hom.toAlgebra P₂.toFinite.hom.toAlgebra :=
  @AlgHom.comp A P₀.finiteModel P₁.finiteModel P₂.finiteModel _ _ _ _
    P₀.toFinite.hom.toAlgebra P₁.toFinite.hom.toAlgebra
    P₂.toFinite.hom.toAlgebra i₁₂ i₀₁

end Presentation

end Algebra.RelativeDualizingModule
