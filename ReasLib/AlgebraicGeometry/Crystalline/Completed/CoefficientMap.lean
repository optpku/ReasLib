/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.StageConnection
public import ReasLib.Algebra.Category.ModuleCat.ReindexedLimit

/-!
# Algebra structures on mapped divided power envelopes

A divided power morphism between the envelopes of two completed crystalline
objects gives the target envelope the structure of an algebra over the source
envelope. The definition `CrystallineCrossStage.envelopeMapAlgebra` equips the
target with this structure via the underlying ring homomorphism.
-/

@[expose] public section
open KaehlerDifferential.DeRham
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CrystallineModuleSheaf CechCrisCover CrystallineStagePDConnection
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace CrystallineCrossStage

variable {p : ℕ} [Fact p.Prime]
variable {A C C' : Type u} [CommRing A] [CommRing C] [CommRing C']
variable [Algebra A C] [Algebra A C']
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable (hIC : Ideal.map (algebraMap A C) IA = ⊥) (hpnil : IsNilpotent (p : C))
variable (hIC' : Ideal.map (algebraMap A C') IA = ⊥) (hpnil' : IsNilpotent (p : C'))
variable {X : Scheme.{u}} (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ I.subscheme)
variable (eX : Spec (.of C) ⟶ X) (eX' : Spec (.of C') ⟶ X)
variable (heX : eX ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))
variable (heX' : eX' ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C')))
variable (hI : I = DividedPowers.affineIdeal (I := IA))
variable (hγ : DividedPowers.IsDPMorphism γA
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
variable (ho : IsOpenImmersion eX) (ho' : IsOpenImmersion eX')
variable (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil)
variable (W : CompletedCrisObject p A IA γA C' (algebraMap A C') hIC' hpnil')
variable (φ : DividedPowers.DPMorphism Z.B.dividedPowers W.B.dividedPowers)
variable (g : C →+* C')
variable (hbase : φ.toRingHom.comp Z.base.toRingHom = W.base.toRingHom)
variable (hquot : W.toC.comp φ.toRingHom = g.comp Z.toC)
variable (hchart : Spec.map (CommRingCat.ofHom g) ≫ eX = eX')

/-- The target envelope is an algebra over the source through its actual
PD morphism. -/
noncomputable abbrev envelopeMapAlgebra : Algebra Z.B W.B := φ.toRingHom.toAlgebra

end CrystallineCrossStage
