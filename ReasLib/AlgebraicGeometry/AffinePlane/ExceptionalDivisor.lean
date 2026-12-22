/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.Blowup
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# Exceptional divisor of the affine-plane blowup

The standard blowup of the affine plane at the origin, its exceptional fibre,
and the ideal sheaf and degree statements attached to that fibre.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.AffinePlaneBlowup

/-- The polynomial coordinate ring `k[x, y]` of the affine plane. -/
abbrev coordinateRing (k : Type u) [Field k] : Type u :=
  PuncturedAffineSpace.coordinateRing (Fin 2) k

/-- The affine plane `A²_k = Spec(k[x, y])`. -/
abbrev affinePlane (k : Type u) [Field k] : Scheme.{u} :=
  PuncturedAffineSpace.coordinateSpectrum (Fin 2) k

/-- The origin ideal `m = (x, y)` in `k[x, y]`. -/
abbrev originIdeal (k : Type u) [Field k] : Ideal (coordinateRing k) :=
  PuncturedAffineSpace.originIdeal (Fin 2) k

/-- The origin of `A²_k`, as the prime spectrum point cut out by `m`. -/
abbrev origin (k : Type u) [Field k] : affinePlane k :=
  PuncturedAffineSpace.coordinateOrigin (Fin 2) k

/-- The origin ideal is the span of the two coordinate functions `X 0` and `X 1`. -/
theorem originIdeal_eq_span (k : Type u) [Field k] :
    originIdeal k = Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
  let J : Ideal (coordinateRing k) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1}
  have hX (i : Fin 2) : MvPolynomial.X i ∈ J := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Ideal.subset_span (by simp)
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact Ideal.subset_span (by simp)
  have hfactor : Ideal.Quotient.mk J =
      ((Ideal.Quotient.mk J).comp MvPolynomial.C).comp
        (PuncturedAffineSpace.evalAtOrigin (Fin 2) k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change Ideal.Quotient.mk J (MvPolynomial.C r) =
        Ideal.Quotient.mk J (MvPolynomial.C
          (MvPolynomial.eval₂ (algebraMap k k) (fun _ : Fin 2 ↦ 0) (MvPolynomial.C r)))
      rw [MvPolynomial.eval₂_C]
      rfl
    · intro i
      change Ideal.Quotient.mk J (MvPolynomial.X i) =
        Ideal.Quotient.mk J (MvPolynomial.C
          (MvPolynomial.eval₂ (algebraMap k k) (fun _ : Fin 2 ↦ 0) (MvPolynomial.X i)))
      rw [MvPolynomial.eval₂_X, map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX i)
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hp' : PuncturedAffineSpace.evalAtOrigin (Fin 2) k p = 0 := hp
    calc
      Ideal.Quotient.mk J p = Ideal.Quotient.mk J
          (MvPolynomial.C (PuncturedAffineSpace.evalAtOrigin (Fin 2) k p)) :=
        RingHom.congr_fun hfactor p
      _ = 0 := by rw [hp', map_zero, map_zero]
  · refine Ideal.span_le.mpr ?_
    rintro p (rfl | rfl) <;> exact MvPolynomial.eval₂_X _ _ _

/-- The blowup `X = Proj(⨁ n, m^n)` of the affine plane in the origin. -/
abbrev scheme (k : Type u) [Field k] : Scheme.{u} :=
  Proj (ReesAlgebra.Grading.grade (originIdeal k))

/-- Constants in `k`, as elements of the residue field of the origin. -/
def originIdealResidueFieldFromBase (k : Type u) [Field k] :
    k →+* (origin k).asIdeal.ResidueField :=
  (algebraMap (coordinateRing k ⧸ (origin k).asIdeal)
      ((origin k).asIdeal.ResidueField)).comp
    ((Ideal.Quotient.mk (origin k).asIdeal).comp (algebraMap k (coordinateRing k)))

/-- The residue field of the origin ideal maps back to the polynomial base ring. -/
def originIdealResidueFieldToBase (k : Type u) [Field k] :
    (origin k).asIdeal.ResidueField →+* k :=
  IsFractionRing.lift
    (A := coordinateRing k ⧸ (origin k).asIdeal) (K := (origin k).asIdeal.ResidueField)
    (g := RingHom.kerLift (PuncturedAffineSpace.evalAtOrigin (Fin 2) k))
    (RingHom.kerLift_injective (PuncturedAffineSpace.evalAtOrigin (Fin 2) k))

/-- Sending a scalar into the residue field and then back to `k` is the identity on `k`. -/
theorem originIdealResidueFieldToBase_comp_fromBase (k : Type u) [Field k] :
    (originIdealResidueFieldToBase k).comp (originIdealResidueFieldFromBase k) =
      RingHom.id k := by
  apply RingHom.ext
  intro r
  change IsFractionRing.lift
      (A := coordinateRing k ⧸ (origin k).asIdeal) (K := (origin k).asIdeal.ResidueField)
      (g := RingHom.kerLift (PuncturedAffineSpace.evalAtOrigin (Fin 2) k))
      (RingHom.kerLift_injective (PuncturedAffineSpace.evalAtOrigin (Fin 2) k))
      (algebraMap (coordinateRing k ⧸ (origin k).asIdeal) ((origin k).asIdeal.ResidueField)
        (Ideal.Quotient.mk (origin k).asIdeal (algebraMap k (coordinateRing k) r))) = r
  rw [IsFractionRing.lift_algebraMap]
  change PuncturedAffineSpace.evalAtOriginAlgHom (Fin 2) k
    (algebraMap k (coordinateRing k) r) = r
  exact (PuncturedAffineSpace.evalAtOriginAlgHom (Fin 2) k).commutes r

/-- Sending a residue-field element to `k` and then back is the identity on the residue field. -/
theorem originIdealResidueFieldFromBase_comp_toBase (k : Type u) [Field k] :
    (originIdealResidueFieldFromBase k).comp (originIdealResidueFieldToBase k) =
      RingHom.id _ := by
  apply RingHom.ext
  intro r
  apply (originIdealResidueFieldToBase k).injective
  exact RingHom.congr_fun (originIdealResidueFieldToBase_comp_fromBase k)
    (originIdealResidueFieldToBase k r)

/-- The residue field of the origin ideal is canonically identified with `k`. -/
def originIdealResidueFieldEquiv (k : Type u) [Field k] :
    (origin k).asIdeal.ResidueField ≃+* k :=
  RingEquiv.ofRingHom (originIdealResidueFieldToBase k) (originIdealResidueFieldFromBase k)
    (originIdealResidueFieldToBase_comp_fromBase k) (originIdealResidueFieldFromBase_comp_toBase k)

/-- The residue field of the origin point of `A²_k` is canonically `k`. -/
def originResidueFieldIso (k : Type u) [Field k] :
    (affinePlane k).residueField (origin k) ≅ CommRingCat.of k :=
  (Scheme.Spec.residueFieldIso (.of (coordinateRing k)) (origin k)).trans
    (originIdealResidueFieldEquiv k).toCommRingCatIso

/-- The inverse of `originResidueFieldIso` is the constant-polynomial section. -/
theorem originResidueFieldIso_inv (k : Type u) [Field k] :
    (originResidueFieldIso k).inv =
      CommRingCat.ofHom (originIdealResidueFieldFromBase k) ≫
        (Scheme.Spec.residueFieldIso (.of (coordinateRing k)) (origin k)).inv := rfl

/-- The constant-polynomial section sends a scalar to the class of its constant polynomial. -/
theorem originIdealResidueFieldFromBase_apply (k : Type u) [Field k] (r : k) :
    originIdealResidueFieldFromBase k r =
      algebraMap (coordinateRing k ⧸ (origin k).asIdeal) ((origin k).asIdeal.ResidueField)
        (Ideal.Quotient.mk (origin k).asIdeal (algebraMap k (coordinateRing k) r)) := rfl

end AlgebraicGeometry.AffinePlaneBlowup
