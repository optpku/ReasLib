/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Extension.Generators
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram
public import ReasLib.RingTheory.RingHom.SquareZero.Split
public import Mathlib.Algebra.Torsor.Defs
public import ReasLib.RingTheory.RingHom.SquareZero.Translate

/-!
# Functoriality of square-zero algebra extension classes

Coefficient change and restriction of scalars transport naive cotangent Ext¹ classes.
A compatible map of square-zero algebra extensions exists precisely when their
transported classes agree.
-/

@[expose] public section

noncomputable section

universe u

open Algebra Algebra.Generators Algebra.Extension

namespace RingHom.SquareZeroExtension

section Precomp

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The canonical B-linear map J/J² → K/K² induced by the default generator
hom from the self-presentation of B over A to that of C over A. -/
def extOneNaiveCotangent_precomp :
    (Generators.self A B).toExtension.Cotangent →ₗ[B]
      (Generators.self A C).toExtension.Cotangent :=
  Cotangent.map
    (Hom.toExtensionHom (defaultHom (Generators.self A B) (Generators.self A C)))

end Precomp

section Map

variable {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- Covariant change of coefficients Ext¹_B(NL_{B/A}, M) → Ext¹_B(NL_{B/A}, N)
along a B-linear map c : M →ₗ[B] N. -/
def extOneNaiveCotangent_map (c : M →ₗ[B] N) (ξ : extOneNaiveCotangent A B M) :
    extOneNaiveCotangent A B N :=
  Quotient.liftOn ξ (fun f ↦ extOneNaiveCotangent_mk A B N (c ∘ₗ f)) (by
    intro f g h
    apply (Submodule.Quotient.eq _).mpr
    change
      (LinearMap.range (LinearMap.lcomp B M
        (Generators.self A B).toExtension.cotangentComplex)).quotientRel f g at h
    rw [Submodule.quotientRel_def] at h
    rcases h with ⟨k, hk⟩
    refine ⟨LinearMap.llcomp B _ M N c k, ?_⟩
    ext x
    simp only [LinearMap.lcomp_apply, LinearMap.llcomp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]
    rw [← map_sub, ← LinearMap.sub_apply, ← hk]
    rfl)

end Map

section Comap

/-- Restriction along B → C then precomposition with NL_{B/A} → NL_{C/A},
as a map Ext¹_C(NL_{C/A}, N) → Ext¹_B(NL_{B/A}, N). -/
def extOneNaiveCotangent_comap (B : Type u) {A C N : Type u}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [AddCommGroup N] [Module C N] [Module B N] [IsScalarTower B C N]
    (ζ : extOneNaiveCotangent A C N) : extOneNaiveCotangent A B N :=
  Quotient.liftOn ζ
    (fun f ↦
        extOneNaiveCotangent_mk A B N
        (LinearMap.restrictScalars B f ∘ₗ extOneNaiveCotangent_precomp))
    (by
      intro f g h
      apply (Submodule.Quotient.eq _).mpr
      change
        (LinearMap.range (LinearMap.lcomp C N
          (Generators.self A C).toExtension.cotangentComplex)).quotientRel f g at h
      rw [Submodule.quotientRel_def] at h
      rcases h with ⟨k, hk⟩
      refine ⟨LinearMap.restrictScalars B k ∘ₗ
        CotangentSpace.map
          (Hom.toExtensionHom
            (defaultHom (Generators.self A B) (Generators.self A C))), ?_⟩
      ext x
      simp only [LinearMap.lcomp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.coe_restrictScalars]
      rw [← LinearMap.sub_apply, ← hk]
      rw [CotangentSpace.map_cotangentComplex]
      rfl)

end Comap

section AlgebraMap

variable {A B C M N : Type u}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C]
variable [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable [AddCommGroup N] [Module C N] [Module B N] [Module A N]
variable [IsScalarTower A C N] [IsScalarTower A B N]

namespace RelativeDiagram

variable [IsScalarTower A B C] [IsScalarTower B C N]

end RelativeDiagram

variable [IsScalarTower A B C] [IsScalarTower B C N]

end AlgebraMap

end SquareZeroExtension

end RingHom
