/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Total
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal
public import Mathlib.Data.Int.Interval

/-!
# Functorial Total Comparisons for Cartan--Eilenberg Resolutions

This file specializes the additive-functor/total comparison to Cartan--Eilenberg resolutions.
It supplies the mapped total automatically and records compatibility with the resolution
augmentation.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
variable {K : CochainComplex.Plus A} (I : CartanEilenbergResolution K)
variable (F : A ⥤ B) [F.Additive]

/-- Extend a finite coproduct by the uniquely determined maps out of zero objects. -/
private theorem MappedTotal.hasCoproduct_of_finite_support
    {C : Type*} [Category C] [HasZeroMorphisms C] [HasFiniteCoproducts C]
    {ι : Type*} (X : ι → C) (hfin : {i | ¬ IsZero (X i)}.Finite) :
    HasCoproduct X := by
  classical
  let S := {i : ι // ¬ IsZero (X i)}
  letI : Fintype S := hfin.fintype
  let Y : S → C := fun i => X i.1
  let c : Cofan X := Cofan.mk (∐ Y)
    (fun i => if h : ¬ IsZero (X i) then Sigma.ι Y ⟨i, h⟩ else 0)
  apply HasColimit.mk
  refine ⟨c, Cofan.IsColimit.mk c
    (fun s => Sigma.desc (fun i : S => s.inj i.1)) ?_ ?_⟩
  · intro s i
    change (if h : ¬ IsZero (X i) then (Sigma.ι Y ⟨i, h⟩ : X i ⟶ ∐ Y) else 0) ≫
      Sigma.desc (fun j : S => s.inj j.1) = s.inj i
    by_cases hi : ¬ IsZero (X i)
    · simp only [dite_eq_left hi, Sigma.ι_comp_desc]
    · exact (not_not.mp hi).eq_of_src _ _
  · intro s m hm
    change (m : (∐ Y) ⟶ s.pt) = Sigma.desc (fun i : S => s.inj i.1)
    apply Sigma.hom_ext (f := Y)
    rintro ⟨i, hi⟩
    rw [Sigma.ι_comp_desc]
    have h := hm i
    change (if h : ¬ IsZero (X i) then
      (Sigma.ι Y ⟨i, h⟩ : X i ⟶ ∐ Y) else 0) ≫ m = s.inj i at h
    rw [dite_eq_left hi] at h
    exact h

/-- Applying an additive functor termwise preserves the finite antidiagonal support of a
Cartan--Eilenberg double complex. -/
@[stacks 015J "finite support of the mapped Cartan-Eilenberg double complex"]
theorem MappedTotal.support_finite :
    HomologicalComplex₂.AntidiagonalSupport.Finite (I.mapBicomplex F) := by
  obtain ⟨a, ha⟩ := I.horizontalPlus
  letI : CochainComplex.IsStrictlyGE I.bicomplex a := ha
  intro n
  refine (Set.finite_Icc a n).subset ?_
  intro p hp
  change ¬ IsZero (F.obj ((I.bicomplex.X p).X (n - p))) at hp
  constructor
  · by_contra hpa
    have hz := CochainComplex.isZero_of_isStrictlyGE I.bicomplex a p
      (lt_of_not_ge hpa)
    exact hp (F.map_isZero
      ((HomologicalComplex.eval A (up ℤ) (n - p)).map_isZero hz))
  · by_contra hpn
    have hn : n - p < 0 := by omega
    have hz := CochainComplex.isZero_of_isStrictlyGE
      (I.columnResolution p).cochainComplex 0 (n - p) hn
    exact hp (F.map_isZero (hz.of_iso
      ((HomologicalComplex.eval A (up ℤ) (n - p)).mapIso (I.columnIso p).symm)))

/-- The termwise image of a Cartan--Eilenberg double complex has a coproduct total, since its
antidiagonal support remains finite. -/
@[stacks 015J "total existence for the mapped Cartan-Eilenberg double complex"]
instance MappedTotal.hasTotal :
    (I.mapBicomplex F).HasTotal (up ℤ) := by
  intro n
  let T := {ij : ℤ × ℤ // ij.1 + ij.2 = n}
  let X : T → B := fun ij => ((I.mapBicomplex F).X ij.1.1).X ij.1.2
  change HasCoproduct X
  apply MappedTotal.hasCoproduct_of_finite_support X
  refine Set.Finite.of_injOn (f := fun ij : T => ij.1.1) ?_ ?_
    (MappedTotal.support_finite I F n)
  · intro ij hij
    have hq : n - ij.1.1 = ij.1.2 := by have := ij.2; omega
    change ¬ IsZero (((I.mapBicomplex F).X ij.1.1).X (n - ij.1.1))
    change ¬ IsZero (((I.mapBicomplex F).X ij.1.1).X ij.1.2) at hij
    simpa only [hq] using hij
  · intro ij _ kl _ h
    apply Subtype.ext
    apply Prod.ext h
    have hi : ij.1.1 + ij.1.2 = n := ij.2
    have hk : kl.1.1 + kl.1.2 = n := kl.2
    change ij.1.1 = kl.1.1 at h
    omega

end CochainComplex.CartanEilenbergResolution
