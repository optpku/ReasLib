/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.DividedPowers.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Maps between crystalline completion stages

A ring map induces a map from the quotient modulo `p ^ n` to the target
quotient modulo `p ^ m` whenever `m ≤ n`. The module also defines a
monotone source index by adding the target tower's offset, so stages of
completed crystalline objects can be compared when their offsets differ.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

namespace CechCrisCover

/-- A ring map descends from a sufficiently deep source `p`-adic stage.
The inequality is essential when source and target towers have different offsets. -/
theorem adicStage_le_comap {B D : Type u} [CommRing B] [CommRing D]
    (p : ℕ) (f : B →+* D) {n m : ℕ} (hmn : m ≤ n) :
    Ideal.span ({(p : B)} : Set B) ^ n ≤
      (Ideal.span ({(p : D)} : Set D) ^ m).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, map_natCast]
  exact Ideal.pow_le_pow_right hmn

/-- Map between `p`-adic quotient rings at possibly different depths. -/
def adicStageMap {B D : Type u} [CommRing B] [CommRing D]
    (p : ℕ) (f : B →+* D) {n m : ℕ} (hmn : m ≤ n) :
    (B ⧸ Ideal.span ({(p : B)} : Set B) ^ n) →+*
      (D ⧸ Ideal.span ({(p : D)} : Set D) ^ m) :=
  Ideal.quotientMap _ f (adicStage_le_comap p f hmn)

section AffineStage

variable {p : ℕ} [Fact p.Prime]
variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable (hIC : Ideal.map (algebraMap A C) IA = ⊥) (hpnil : IsNilpotent (p : C))
variable {X : Scheme.{u}} (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen f))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom)
variable (x₀ : X ⟶ I.subscheme) (eX : Spec (.of C) ⟶ X)
variable (heX : eX ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))

variable (hI : I = DividedPowers.affineIdeal (I := IA))
variable (hγ : DividedPowers.IsDPMorphism γA
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
variable (ho : IsOpenImmersion eX)
variable (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil)

variable {C' : Type u} [CommRing C'] [Algebra A C']
variable (hIC' : Ideal.map (algebraMap A C') IA = ⊥) (hpnil' : IsNilpotent (p : C'))
variable (W : CompletedCrisObject p A IA γA C' (algebraMap A C') hIC' hpnil')
variable (φ : DividedPowers.DPMorphism Z.B.dividedPowers W.B.dividedPowers)

/-- A sufficiently deep source index for mapping into target stage `e`. -/
noncomputable def crossStageIndex : ℕ →o ℕ where
  toFun e := e + pAdicOffset γA (algebraMap A C') hIC' hpnil' W
  monotone' := fun _ _ h ↦ Nat.add_le_add_right h _

variable (eX' : Spec (.of C') ⟶ X)
variable (heX' : eX' ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C')))
variable (ho' : IsOpenImmersion eX')

variable (g : C →+* C')
variable (hbase : φ.toRingHom.comp Z.base.toRingHom = W.base.toRingHom)
variable (hquot : W.toC.comp φ.toRingHom = g.comp Z.toC)
variable (hchart : Spec.map (CommRingCat.ofHom g) ≫ eX = eX')

end AffineStage

end CechCrisCover
