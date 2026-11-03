/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Connection.Affine

@[expose] public section
open AlgebraicGeometry CategoryTheory KaehlerDifferential.DeRham
universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J)
variable [Module Bᵐᵒᵖ (ambientDividedPowerDifferential (A := A) (B := B) δ)]
variable [IsCentralScalar B (ambientDividedPowerDifferential (A := A) (B := B) δ)]

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : S.affineOpens) (a : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen a))
    (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ I.subscheme)
variable (base : Spec (.of B) ⟶ S) (fibre : Spec (.of (B ⧸ J)) ⟶ X)
variable (comm : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ base =
  fibre ≫ x₀ ≫ I.subschemeι)

variable (hJ : ∀ x ∈ J, IsNilpotent x)

variable (hopen : IsOpenImmersion fibre)

