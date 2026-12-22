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
import ReasLib.RingTheory.Henselian.Henselization.Comparison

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
  have : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, hstds⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
  let : Algebra.IsStandardEtale R (Localization.Away s) := hstds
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
