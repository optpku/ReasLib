/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Tactic.CrossRefAttribute
import Mathlib.RingTheory.Unramified.LocalStructure
public import ReasLib.Algebra.Category.CommAlgCat.Over.Target
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale
public import ReasLib.RingTheory.Etale.Essential
public import ReasLib.RingTheory.Localization.AtPrime.ResidueField
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.LocalRing.ResidueField.Model
public import ReasLib.RingTheory.Henselian.StrictHenselization.ResidueCoordinate
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

@[expose] public section

/-!
# Pointed-etale presentations of strict henselizations

This leaf is the reusable presentation layer for a strict henselization.  The
pointed-etale category and its prime-localization diagram are owned by
CommAlgCat.Over.Etale.Localization; this file only records the residue-field
coordinates, the lifting predicate, and the resulting presentation interface.

The coordinate on the source is canonical: it is induced by the map
R → K whose kernel is p.  The coordinate on the target strict henselization
is supplied explicitly, since an identification of its residue field with an
external field is not canonical.

@stack 04GW
-/

open CategoryTheory
open CategoryTheory.Limits
open IsLocalRing
open Polynomial

universe u v

noncomputable section

namespace IsStrictHenselizationOf.PointedEtale

private theorem simpleRoot_eq_of_residue_eq
    {T : Type*} [CommRing T] [IsLocalRing T]
    (P : T[X]) {a b : T} (ha : P.eval a = 0) (hb : P.eval b = 0)
    (hd : IsUnit (P.derivative.eval a)) (hr : residue T a = residue T b) : a = b := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hda : P.derivative.eval a = Q.eval a := by
    rw [hQ]
    simp
  rw [hda] at hd
  have hrQ : residue T (Q.eval b) = residue T (Q.eval a) := by
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply, hr]
  have hu : IsUnit (Q.eval b) := (residue_ne_zero_iff_isUnit _).mp
    (hrQ ▸ (residue_ne_zero_iff_isUnit _).mpr hd)
  have hz : (b - a) * Q.eval b = 0 := by
    simpa [hQ] using hb
  exact (sub_eq_zero.mp (hu.mul_left_eq_zero.mp hz)).symm

-- Use Mathlib instances to keep this proof independent of the deferred essentially-etale bridge.
attribute [-instance] Algebra.EssEtale.of_etale in
private theorem etaleHom_ext
    {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] [IsLocalRing T] [Algebra.Etale R A]
    (f g : A →ₐ[R] T) (h : ∀ a, residue T (f a) = residue T (g a)) : f = g := by
  have hstd (P : StandardEtalePair R) (f g : P.Ring →ₐ[R] T)
      (h : ∀ a, residue T (f a) = residue T (g a)) : f = g := by
    apply P.hom_ext
    let Q := P.map (algebraMap R T)
    have hf : Q.HasMap (f P.X) := (P.hasMap_X.map f).map_algebraMap
    have hg : Q.HasMap (g P.X) := (P.hasMap_X.map g).map_algebraMap
    exact simpleRoot_eq_of_residue_eq Q.f
      (by simpa [Polynomial.aeval_def] using hf.1)
      (by simpa [Polynomial.aeval_def] using hg.1)
      (by simpa [Polynomial.aeval_def] using hf.isUnit_derivative_f) (h P.X)
  let q := RingHom.ker ((residue T).comp f.toRingHom)
  haveI : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, hstds⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
  letI : Algebra.IsStandardEtale R (Localization.Away s) := hstds
  have hf : IsUnit (f s) := (residue_ne_zero_iff_isUnit _).mp hs
  have hg : IsUnit (g s) := (residue_ne_zero_iff_isUnit _).mp (h s ▸ hs)
  let fs : Localization.Away s →ₐ[R] T := IsLocalization.Away.liftAlgHom s hf (f := f)
  let gs : Localization.Away s →ₐ[R] T := IsLocalization.Away.liftAlgHom s hg (f := g)
  have hres : (residue T).comp fs.toRingHom = (residue T).comp gs.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext a
    simpa [fs, gs, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] using h a
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := R) (S := Localization.Away s)
  have he : fs.comp P.equivRing.symm.toAlgHom = gs.comp P.equivRing.symm.toAlgHom :=
    hstd P.P _ _ (fun a => DFunLike.congr_fun hres (P.equivRing.symm a))
  have he' : fs = gs := by
    apply AlgHom.ext
    intro a
    simpa using AlgHom.congr_fun he (P.equivRing a)
  ext a
  have hh := AlgHom.congr_fun he' (algebraMap A (Localization.Away s) a)
  simpa [fs, gs, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] using hh

private theorem exists_standard_residue_lift
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [HenselianLocalRing T]
    (P : StandardEtalePair R) (τ : P.Ring →ₐ[R] ResidueField T) :
    ∃ f : P.Ring →ₐ[R] T, ∀ a, residue T (f a) = τ a := by
  let Q := P.map (algebraMap R T)
  have hκ : Q.HasMap (τ P.X) := (P.hasMap_X.map τ).map_algebraMap
  have hd : aeval (τ P.X) Q.f.derivative ≠ 0 :=
    isUnit_iff_ne_zero.mp hκ.isUnit_derivative_f
  obtain ⟨a, ha, hres⟩ := ((HenselianLocalRing.TFAE T).out 1 2 rfl rfl).mp
    (inferInstance : HenselianLocalRing T) Q.f Q.monic_f (τ P.X) hκ.1 hd
  have hmap : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · simpa [Q, StandardEtalePair.map, Polynomial.IsRoot, Polynomial.aeval_def] using ha
    · apply (residue_ne_zero_iff_isUnit _).mp
      have hg : aeval (τ P.X) Q.g ≠ 0 := isUnit_iff_ne_zero.mp hκ.2
      have hEval := Polynomial.aeval_algHom_apply
        (Ideal.Quotient.mkₐ T (maximalIdeal T)) a Q.g
      have hg' : residue T (aeval (R := T) a Q.g) ≠ 0 := by
        change (Ideal.Quotient.mkₐ T (maximalIdeal T)) (aeval a Q.g) ≠ 0
        rw [← hEval]
        change aeval (residue T a) Q.g ≠ 0
        rw [hres]
        exact hg
      simpa [Q, StandardEtalePair.map, Polynomial.aeval_def] using hg'
  refine ⟨P.lift a hmap, ?_⟩
  have he : (IsScalarTower.toAlgHom R T (ResidueField T)).comp (P.lift a hmap) = τ := by
    apply P.hom_ext
    simpa using hres
  exact fun b => AlgHom.congr_fun he b

-- Use Mathlib instances to keep this proof independent of the deferred essentially-etale bridge.
attribute [-instance] Algebra.EssEtale.of_etale in
private theorem exists_etale_residue_lift
    {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] [HenselianLocalRing T] [Algebra.Etale R A]
    (τ : A →ₐ[R] ResidueField T) :
    ∃ f : A →ₐ[R] T, ∀ a, residue T (f a) = τ a := by
  let q := RingHom.ker τ.toRingHom
  haveI : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, hstds⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
  letI : Algebra.IsStandardEtale R (Localization.Away s) := hstds
  let τs : Localization.Away s →ₐ[R] ResidueField T :=
    IsLocalization.Away.liftAlgHom s (isUnit_iff_ne_zero.mpr hs) (f := τ)
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := R) (S := Localization.Away s)
  obtain ⟨f, hf⟩ := exists_standard_residue_lift P.P (τs.comp P.equivRing.symm.toAlgHom)
  refine ⟨(f.comp P.equivRing.toAlgHom).comp
    (IsScalarTower.toAlgHom R A (Localization.Away s)), ?_⟩
  intro a
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, hf,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  simp [τs, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]

section

variable {R : Type u} [CommRing R]
variable {K : Type v} [Field K] [Algebra R K]
variable {p : Ideal R} [p.IsPrime]
variable (hbase : RingHom.ker (algebraMap R K) = p)

/-! ### Target coordinate and lifting predicate -/

namespace Coordinate

variable {Rsh : Type v} [CommRing Rsh]
variable [Algebra (Localization.AtPrime p) Rsh]
variable [IsStrictHenselizationOf (Localization.AtPrime p) Rsh]

/- The generic owner supplies the maximal-ideal coordinate.  This thin
specialization keeps the source-facing namespace stable while avoiding a
second structure definition. -/

end Coordinate

/-! ### The lift API -/

namespace Lift

variable {Rsh : Type v} [CommRing Rsh]
variable [Algebra (Localization.AtPrime p) Rsh]
variable [IsStrictHenselizationOf (Localization.AtPrime p) Rsh]

variable (A : CommAlgCat.Over.Etale.category R K)

/- The two defining fields above are exposed individually; this proposition is
the compact source-facing form used by the universal-property theorem. -/

end Lift

/-! ### The localized presentation -/

namespace Presentation

variable {Rsh : Type v} [CommRing Rsh]
variable [Algebra (Localization.AtPrime p) Rsh]
variable [IsStrictHenselizationOf (Localization.AtPrime p) Rsh]

/-! ### The source presentation -/

/-- The `R`-algebra structure on a strict henselization of `Rₚ`, obtained by
restriction along `R → Rₚ`.  It is a named value rather than a global
instance because it competes with any independently supplied `R`-algebra
structure on the same carrier. -/
@[stacks 04GW "source algebra of a pointed-etale presentation"]
noncomputable abbrev sourceAlgebra :
    Algebra R Rsh :=
  Algebra.restrictScalars R (Localization.AtPrime p) Rsh

/-- The target strict henselization regarded as an object of `CommAlgCat R`
via `sourceAlgebra`. -/
@[stacks 04GW "source object of a pointed-etale presentation"]
noncomputable abbrev sourceObject :
    CommAlgCat R :=
  letI : Algebra R Rsh := sourceAlgebra (R := R) (p := p) (Rsh := Rsh)
  CommAlgCat.of R Rsh

end Presentation

end

end IsStrictHenselizationOf.PointedEtale
