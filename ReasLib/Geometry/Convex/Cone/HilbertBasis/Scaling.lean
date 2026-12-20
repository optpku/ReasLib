/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.HilbertBasis
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Defs
import ReasLib.Geometry.Convex.Cone.Hull
import ReasLib.Geometry.Convex.Conic
import ReasLib.Optimization.IntegerProgramming.CommonDenominator
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling generators to obtain Hilbert bases

Taking integer parts of the coefficients in a conic representation leaves an integral
remainder in a bounded coordinate box when the generators and the represented point
are integral. The finitely many possible remainders, together with the original
generators, give a finite integral Hilbert basis.

Every finite rational family becomes a rational Hilbert basis after division by a
suitable positive integer. Further division by a positive integer preserves this
property, so one common denominator works for every subset of the rows of a rational
matrix.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.6 and 4.12.
-/


public section

open scoped BigOperators

namespace PointedCone

variable {m n : ℕ}

/-- Once a rational family is a Hilbert basis, any further uniform
positive integer down-scaling is still a Hilbert basis. -/
lemma IsRationalHilbertBasis.pnat_inv_smul
    {ι : Type*}
    {a : ι → Fin n → ℚ}
    (k : ℕ+)
    (ha : PointedCone.IsRationalHilbertBasis a) :
    PointedCone.IsRationalHilbertBasis (fun i ↦ ((k : ℚ)⁻¹) • a i) := by
  intro z hz
  classical
  rcases (Conic.mem_cone_iff.mp hz) with ⟨s, r, hr_mem, coeff, hcoeff_nonneg, hz_eq⟩
  let idx : Fin s → ι := fun j ↦ Classical.choose (hr_mem j)
  have hidx : ∀ j : Fin s, r j = ((k : ℚ)⁻¹) • a (idx j) := by
    intro j
    exact (Classical.choose_spec (hr_mem j)).symm
  have hz_mem_unscaled_selected :
      (fun i ↦ (z i : ℚ)) ∈
        (PointedCone.hull ℚ (Set.range fun j : Fin s ↦ a (idx j)) : Set (Fin n → ℚ)) := by
    -- Repackage the scaled conic witness as a conic witness for the unscaled selected family.
    refine PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mpr
      ⟨(fun j ↦ coeff j * (k : ℚ)⁻¹), (fun j ↦ mul_nonneg (hcoeff_nonneg j) (by positivity)), ?_⟩
    ext t
    calc
      (fun i ↦ (z i : ℚ)) t = (∑ j : Fin s, coeff j • r j) t := by
        simpa using congrFun hz_eq t
      _ = ∑ j : Fin s, coeff j * r j t := by
            simp [Pi.smul_apply]
      _ = ∑ j : Fin s, coeff j * ((((k : ℚ)⁻¹) • a (idx j)) t) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [hidx j]
      _ = ∑ j : Fin s, (coeff j * (k : ℚ)⁻¹) * a (idx j) t := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [Pi.smul_apply, mul_assoc]
      _ = (∑ j : Fin s, (coeff j * (k : ℚ)⁻¹) • a (idx j)) t := by
            simp [Pi.smul_apply]
  have hz_mem_unscaled :
      (fun i ↦ (z i : ℚ)) ∈ (PointedCone.hull ℚ (Set.range a) : Set (Fin n → ℚ)) := by
    -- Enlarge from the selected subfamily back to the original family.
    refine
      (show
        (PointedCone.hull ℚ (Set.range fun j : Fin s ↦ a (idx j)) : Set (Fin n → ℚ)) ⊆
          (PointedCone.hull ℚ (Set.range a) : Set (Fin n → ℚ)) from ?_) hz_mem_unscaled_selected
    exact Submodule.span_mono <| by
      intro y hy
      rcases hy with ⟨j, rfl⟩
      exact ⟨idx j, rfl⟩
  rcases ha z hz_mem_unscaled with ⟨u, hu_eq⟩
  refine ⟨(k : ℕ) • u, ?_⟩
  have hscaled_eq :
      u.sum (fun i c ↦ c • a i) =
        ((k : ℕ) • u).sum (fun i c ↦ c • (((k : ℚ)⁻¹) • a i)) := by
    have hsum_scaled :
        ((k : ℕ) • u).sum (fun i c ↦ c • (((k : ℚ)⁻¹) • a i)) =
          u.sum (fun i c ↦ (k * c) • (((k : ℚ)⁻¹) • a i)) := by
      -- Push the scalar multiplication on the `ℕ`-valued witness inside the `Finsupp.sum`.
      refine Finsupp.sum_smul_index ?_
      intro i
      simp
    calc
      u.sum (fun i c ↦ c • a i)
          = u.sum (fun i c ↦ (k * c) • (((k : ℚ)⁻¹) • a i)) := by
              refine Finsupp.sum_congr ?_
              intro i hi
              ext t
              simp [nsmul_eq_mul, Pi.smul_apply, mul_assoc, mul_left_comm, mul_comm]
      _ = ((k : ℕ) • u).sum (fun i c ↦ c • (((k : ℚ)⁻¹) • a i)) := hsum_scaled.symm
  exact hu_eq.trans hscaled_eq

/-- Divisibility of positive integer scalings transports the
Hilbert-basis property from a coarser scaling to any finer scaling. -/
lemma IsRationalHilbertBasis.of_scaling_dvd
    {ι : Type*}
    {r : ι → Fin n → ℚ}
    {k₁ k₂ : ℕ+}
    (hdiv : (k₁ : ℕ) ∣ (k₂ : ℕ))
    (hk₁ : PointedCone.IsRationalHilbertBasis (fun i ↦ ((k₁ : ℚ)⁻¹) • r i)) :
    PointedCone.IsRationalHilbertBasis (fun i ↦ ((k₂ : ℚ)⁻¹) • r i) := by
  rcases hdiv with ⟨d, hd⟩
  have hd_pos : 0 < d := by
    have hk₂_pos : 0 < (k₂ : ℕ) := k₂.pos
    by_contra hd_zero
    simp [hd_zero, hd] at hk₂_pos
  let d' : ℕ+ := ⟨d, hd_pos⟩
  have hscaled :
      PointedCone.IsRationalHilbertBasis
        (fun i ↦ ((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i)) :=
    IsRationalHilbertBasis.pnat_inv_smul d' hk₁
  -- Rewrite the two-step scaling as the single scaling by `k₂ = k₁ * d`.
  simpa [d', hd, smul_smul, mul_comm, mul_left_comm, mul_assoc, ← mul_inv_rev] using hscaled

/-- One integral cone point becomes an integral combination after
clearing the denominators of a finite conic witness. -/
lemma exists_scaled_combination_of_integral_point
    {ι : Type*}
    [Fintype ι]
    (r : ι → Fin n → ℚ)
    (z : Fin n → ℤ)
    (hz : (fun i ↦ (z i : ℚ)) ∈ (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ))) :
    ∃ k : ℕ+, ∃ u : ι →₀ ℕ,
      (fun i ↦ (z i : ℚ)) =
        u.sum (fun i c ↦ c • (((k : ℚ)⁻¹) • r i)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rcases PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mp hz with ⟨coeff, hcoeff_nonneg, hz_eq⟩
  let coeffFin : Fin (Fintype.card ι) → ℚ := fun j ↦ coeff (e.symm j)
  let d : ℕ := rational_vector_common_denominator coeffFin
  have hd_ne_zero : d ≠ 0 := rational_vector_common_denominator_ne_zero coeffFin
  let k : ℕ+ := ⟨d, Nat.pos_of_ne_zero hd_ne_zero⟩
  let uInt : ι → ℤ := fun i ↦ common_denominator_scaled_vector coeffFin (e i)
  have huInt_nonneg : ∀ i : ι, 0 ≤ uInt i := by
    intro i
    -- The cleared coefficient is a positive multiple of the original nonnegative coefficient.
    have hcoord :=
      congrFun (common_denominator_scaled_vector_eq_smul coeffFin) (e i)
    have hcoord_nonneg_q : 0 ≤ (uInt i : ℚ) := by
      rw [show (uInt i : ℚ) = (((k : ℕ) : ℚ) * coeff i) by
            simpa [uInt, coeffFin, k, d, Pi.smul_apply] using hcoord]
      exact mul_nonneg (by positivity) (hcoeff_nonneg i)
    exact_mod_cast hcoord_nonneg_q
  let uFun : ι → ℕ := fun i ↦ Int.toNat (uInt i)
  let u : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm uFun
  have hu_cast : ∀ i : ι, ((u i : ℕ) : ℚ) = (k : ℚ) * coeff i := by
    intro i
    have hcoord :=
      congrFun (common_denominator_scaled_vector_eq_smul coeffFin) (e i)
    calc
      ((u i : ℕ) : ℚ) = (Int.toNat (uInt i) : ℚ) := by
            simp [u, uFun]
      _ = (uInt i : ℚ) := by
            exact_mod_cast (Int.toNat_of_nonneg (huInt_nonneg i))
      _ = (k : ℚ) * coeff i := by
            simpa [uInt, coeffFin, k, d, Pi.smul_apply] using hcoord
  have hk_ne : (k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt k.pos)
  have hcoeff_scaled : ∀ i : ι, coeff i = ((u i : ℕ) : ℚ) * ((k : ℚ)⁻¹) := by
    intro i
    calc
      coeff i = (k : ℚ)⁻¹ * ((k : ℚ) * coeff i) := by
            field_simp [hk_ne]
      _ = ((u i : ℕ) : ℚ) * ((k : ℚ)⁻¹) := by
            rw [hu_cast i]
            ring
  refine ⟨k, u, ?_⟩
  -- Rewrite the cleared integer coefficients as a `Finsupp` witness over one scaled family.
  ext t
  calc
    (fun i ↦ (z i : ℚ)) t = (∑ i : ι, coeff i • r i) t := by
      simpa using congrFun hz_eq t
    _ = ∑ i : ι, coeff i * r i t := by
          simp [Pi.smul_apply]
    _ = ∑ i : ι, (((u i : ℕ) : ℚ) * ((k : ℚ)⁻¹)) * r i t := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [hcoeff_scaled i]
    _ = ∑ i : ι, (((u i : ℕ) • (((k : ℚ)⁻¹) • r i)) : Fin n → ℚ) t := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [nsmul_eq_mul, Pi.smul_apply, mul_assoc, mul_comm]
    _ = (u.sum (fun i c ↦ c • (((k : ℚ)⁻¹) • r i))) t := by
          symm
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_apply]

/-- A witness over one positive scaling lifts to any finer scaling
whose denominator is a multiple of the first one. -/
lemma exists_scaled_combination_of_scaling_dvd
    {ι : Type*}
    {r : ι → Fin n → ℚ}
    {z : Fin n → ℚ}
    {k₁ k₂ : ℕ+}
    (hdiv : (k₁ : ℕ) ∣ (k₂ : ℕ))
    {u : ι →₀ ℕ}
    (hu :
      z = u.sum (fun i c ↦ c • (((k₁ : ℚ)⁻¹) • r i))) :
    ∃ u' : ι →₀ ℕ,
      z = u'.sum (fun i c ↦ c • (((k₂ : ℚ)⁻¹) • r i)) := by
  rcases hdiv with ⟨d, hd⟩
  have hd_pos : 0 < d := by
    have hk₂_pos : 0 < (k₂ : ℕ) := k₂.pos
    by_contra hd_zero
    simp [hd_zero, hd] at hk₂_pos
  let d' : ℕ+ := ⟨d, hd_pos⟩
  refine ⟨(d : ℕ) • u, ?_⟩
  have hscaled_eq :
      u.sum (fun i c ↦ c • (((k₁ : ℚ)⁻¹) • r i)) =
        ((d : ℕ) • u).sum
          (fun i c ↦ c • (((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i))) := by
    have hsum_scaled :
        ((d : ℕ) • u).sum (fun i c ↦ c • (((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i))) =
          u.sum (fun i c ↦ (d * c) • (((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i))) := by
      -- Push the witness scaling inside the finite sum once.
      refine Finsupp.sum_smul_index ?_
      intro i
      simp
    calc
      u.sum (fun i c ↦ c • (((k₁ : ℚ)⁻¹) • r i))
          = u.sum (fun i c ↦ (d * c) • (((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i))) := by
              refine Finsupp.sum_congr ?_
              intro i hi
              ext t
              have hd'_ne : (d' : ℚ) ≠ 0 := by
                exact_mod_cast (Nat.ne_of_gt hd_pos)
              have hscalar :
                  ((u i : ℕ) : ℚ) = (((d * u i : ℕ) : ℚ) * ((d' : ℚ)⁻¹)) := by
                rw [show (d' : ℚ) = (d : ℚ) by rfl, Nat.cast_mul]
                field_simp [hd'_ne]
              calc
                (((u i : ℕ) • (((k₁ : ℚ)⁻¹) • r i)) : Fin n → ℚ) t
                    = (((u i : ℕ) : ℚ) * (((k₁ : ℚ)⁻¹) * r i t)) := by
                        simp [nsmul_eq_mul, Pi.smul_apply]
                _ = ((((d * u i : ℕ) : ℚ) * ((d' : ℚ)⁻¹)) * (((k₁ : ℚ)⁻¹) * r i t)) := by
                        rw [hscalar]
                _ = (((d * u i : ℕ) • (((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i))) : Fin n → ℚ) t := by
                        simp [nsmul_eq_mul, Pi.smul_apply, mul_assoc]
      _ = ((d : ℕ) • u).sum
            (fun i c ↦ c • (((d' : ℚ)⁻¹) • (((k₁ : ℚ)⁻¹) • r i))) := hsum_scaled.symm
  -- Rewrite the two-step scaling as the single target scaling `k₂`.
  simpa [d', hd, smul_smul, mul_comm, mul_left_comm, mul_assoc, ← mul_inv_rev] using
    hu.trans hscaled_eq

/-- Finitely many integral cone points share one positive
integer denominator that turns all of them into integral combinations of the down-scaled family. -/
lemma exists_common_scaling_of_integral_points
    {ι : Type*}
    [Fintype ι]
    {t : ℕ}
    (r : ι → Fin n → ℚ)
    (s : Fin t → Fin n → ℤ)
    (hs :
      ∀ j : Fin t,
        (fun i ↦ (s j i : ℚ)) ∈ (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ))) :
    ∃ k : ℕ+,
      ∀ j : Fin t, ∃ u : ι →₀ ℕ,
        (fun i ↦ (s j i : ℚ)) =
          u.sum (fun i c ↦ c • (((k : ℚ)⁻¹) • r i)) := by
  classical
  have hwitness :
      ∀ j : Fin t, ∃ k : ℕ+, ∃ u : ι →₀ ℕ,
        (fun i ↦ (s j i : ℚ)) =
          u.sum (fun i c ↦ c • (((k : ℚ)⁻¹) • r i)) := by
    intro j
    -- Clear denominators separately for each residue witness first.
    exact exists_scaled_combination_of_integral_point r (s j) (hs j)
  let kWitness : Fin t → ℕ+ := fun j ↦ Classical.choose (hwitness j)
  let k : ℕ+ := ⟨∏ j : Fin t, (kWitness j : ℕ), by
    exact Finset.prod_pos fun j _ ↦ (kWitness j).pos⟩
  refine ⟨k, ?_⟩
  intro j
  have hu_j :
      (fun i ↦ (s j i : ℚ)) =
        (Classical.choose (Classical.choose_spec (hwitness j))).sum
          (fun i c ↦ c • (((kWitness j : ℚ)⁻¹) • r i)) := by
    exact Classical.choose_spec (Classical.choose_spec (hwitness j))
  have hdiv : (kWitness j : ℕ) ∣ (k : ℕ) := by
    dsimp [k]
    exact Finset.dvd_prod_of_mem (fun l : Fin t ↦ (kWitness l : ℕ)) (by simp)
  -- Upgrade the witness from its individual denominator to the common product denominator.
  exact exists_scaled_combination_of_scaling_dvd (r := r) (z := fun i ↦ (s j i : ℚ)) hdiv hu_j

/-- Splitting a rational cone witness into floors and fractional parts
produces an integral remainder whose rational realization has coefficients in `[0,1)`. -/
lemma exists_fract_remainder_of_integral_point
    {q : ℕ}
    (a : Fin q → Fin n → ℤ)
    {z : Fin n → ℤ}
    (hz :
      (fun t ↦ (z t : ℚ)) ∈
        (PointedCone.hull ℚ (Set.range fun j : Fin q ↦ fun t ↦ (a j t : ℚ)) :
          Set (Fin n → ℚ))) :
    ∃ coeff : Fin q → ℚ, ∃ μ₀ : Fin q →₀ ℕ, ∃ ρ : Fin n → ℤ,
      (∀ j, 0 ≤ coeff j) ∧
        z = μ₀.sum (fun j c ↦ c • a j) + ρ ∧
          (fun t ↦ (ρ t : ℚ)) =
            ∑ j : Fin q, Int.fract (coeff j) • (fun t ↦ (a j t : ℚ)) ∧
              (∀ j, 0 ≤ Int.fract (coeff j)) ∧
                (∀ j, Int.fract (coeff j) < 1) := by
  obtain ⟨coeff, hcoeff_nonneg, hz_eq⟩ :=
    PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mp hz
  let μNat : Fin q → ℕ := fun j ↦ Int.toNat (Int.floor (coeff j))
  let μ₀ : Fin q →₀ ℕ := Finsupp.equivFunOnFinite.symm μNat
  have hμCast : ∀ j : Fin q, ((μ₀ j : ℕ) : ℚ) = (Int.floor (coeff j) : ℚ) := by
    intro j
    have hfloor_nonneg : 0 ≤ Int.floor (coeff j) := Int.floor_nonneg.mpr (hcoeff_nonneg j)
    calc
      ((μ₀ j : ℕ) : ℚ) = (Int.toNat (Int.floor (coeff j)) : ℚ) := by
            simp [μ₀, μNat]
      _ = (Int.floor (coeff j) : ℚ) := by
            exact_mod_cast (Int.toNat_of_nonneg hfloor_nonneg)
  have hμ₀Q_eq :
      (fun t ↦ ((μ₀.sum (fun j c ↦ c • a j)) t : ℚ)) =
        ∑ j : Fin q, (Int.floor (coeff j) : ℚ) • (fun t ↦ (a j t : ℚ)) := by
    ext t
    calc
      ((μ₀.sum (fun j c ↦ c • a j)) t : ℚ)
          = ∑ j : Fin q, ((μ₀ j : ℕ) : ℚ) * (a j t : ℚ) := by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_apply]
              simp
      _ = ∑ j : Fin q, (Int.floor (coeff j) : ℚ) * (a j t : ℚ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hμCast j]
      _ = (∑ j : Fin q, (Int.floor (coeff j) : ℚ) • (fun s ↦ (a j s : ℚ))) t := by
            simp [Pi.smul_apply]
  let ρ : Fin n → ℤ := z - μ₀.sum (fun j c ↦ c • a j)
  refine ⟨coeff, μ₀, ρ, hcoeff_nonneg, ?_, ?_, ?_, ?_⟩
  · -- The remainder is exactly what is left after removing the floor witness.
    ext t
    simp [ρ, sub_eq_add_neg, add_left_comm]
  · -- The rational remainder is represented by the fractional parts of the cone coefficients.
    ext t
    calc
      (ρ t : ℚ) = (z t : ℚ) - ((μ₀.sum (fun j c ↦ c • a j)) t : ℚ) := by
        simp [ρ]
      _ = (∑ j : Fin q, coeff j * (a j t : ℚ)) -
            ∑ j : Fin q, (Int.floor (coeff j) : ℚ) * (a j t : ℚ) := by
              rw [congrFun hz_eq t, congrFun hμ₀Q_eq t]
              simp [Pi.smul_apply]
      _ = ∑ j : Fin q,
            (coeff j - (Int.floor (coeff j) : ℚ)) * (a j t : ℚ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = ∑ j : Fin q, Int.fract (coeff j) * (a j t : ℚ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hdecomp :
                coeff j - (Int.floor (coeff j) : ℚ) = Int.fract (coeff j) := by
              linarith [Int.floor_add_fract (coeff j)]
            simp [hdecomp]
      _ = (∑ j : Fin q, Int.fract (coeff j) • (fun s ↦ (a j s : ℚ))) t := by
            simp [Pi.smul_apply]
  · -- Fractional parts are nonnegative.
    intro j
    exact Int.fract_nonneg (coeff j)
  · -- Fractional parts stay strictly below `1`.
    intro j
    exact Int.fract_lt_one (coeff j)

/-- A `[0,1]`-weighted integral combination stays between the sums of
the negative and positive coordinate parts. -/
lemma weighted_int_sum_mem_Icc
    {q : ℕ}
    (a : Fin q → ℤ)
    (coeff : Fin q → ℚ)
    (hcoeff_nonneg : ∀ j : Fin q, 0 ≤ coeff j)
    (hcoeff_le_one : ∀ j : Fin q, coeff j ≤ 1) :
    (∑ j : Fin q, coeff j * (a j : ℚ)) ∈
      Set.Icc
        (∑ j : Fin q, ((min (a j) 0 : ℤ) : ℚ))
        (∑ j : Fin q, ((max (a j) 0 : ℤ) : ℚ)) := by
  constructor
  · -- Bound each summand below by its negative part, then sum the inequalities.
    refine Finset.sum_le_sum fun j _ ↦ by
      by_cases haj : a j ≤ 0
      · have hajQ : (a j : ℚ) ≤ 0 := by
          exact_mod_cast haj
        have hmul : (a j : ℚ) ≤ coeff j * (a j : ℚ) := by
          nlinarith [hcoeff_le_one j, hajQ]
        simpa [min_eq_left haj] using hmul
      · have h0aj : 0 ≤ a j := le_of_lt (lt_of_not_ge haj)
        have h0ajQ : (0 : ℚ) ≤ (a j : ℚ) := by
          exact_mod_cast h0aj
        have hmul : (0 : ℚ) ≤ coeff j * (a j : ℚ) :=
          mul_nonneg (hcoeff_nonneg j) h0ajQ
        simpa [min_eq_right h0aj] using hmul
  · -- Bound each summand above by its positive part, then sum the inequalities.
    refine Finset.sum_le_sum fun j _ ↦ by
      by_cases haj : 0 ≤ a j
      · have hajQ : (0 : ℚ) ≤ (a j : ℚ) := by
          exact_mod_cast haj
        have hmul : coeff j * (a j : ℚ) ≤ (a j : ℚ) := by
          nlinarith [hcoeff_nonneg j, hcoeff_le_one j, hajQ]
        simpa [max_eq_left haj] using hmul
      · have haj' : a j ≤ 0 := le_of_lt (lt_of_not_ge haj)
        have hajQ : (a j : ℚ) ≤ 0 := by
          exact_mod_cast haj'
        have hmul : coeff j * (a j : ℚ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hcoeff_nonneg j) hajQ
        simpa [max_eq_right haj'] using hmul

/-- A closed integer coordinate box admits a finite enumeration whose image is the whole box. -/
lemma exists_fin_enumeration_int_box
    (lower upper : Fin n → ℤ) :
    ∃ t : ℕ, ∃ s : Fin t → Fin n → ℤ,
      (∀ j i, s j i ∈ Set.Icc (lower i) (upper i)) ∧
        ∀ ρ : Fin n → ℤ,
          (∀ i, ρ i ∈ Set.Icc (lower i) (upper i)) →
            ∃ j : Fin t, s j = ρ := by
  classical
  let box : Set (Fin n → ℤ) := {ρ | ∀ i, ρ i ∈ Set.Icc (lower i) (upper i)}
  have hboxFinite : box.Finite := by
    -- Finite products of finite coordinate intervals are finite.
    simpa [box, Set.pi] using
      (Set.Finite.pi' (t := fun i : Fin n ↦ Set.Icc (lower i) (upper i))
        fun i ↦ Set.finite_Icc (lower i) (upper i))
  obtain ⟨t, s, hs_inj, hs_range⟩ := hboxFinite.fin_param
  refine ⟨t, s, ?_, ?_⟩
  · -- Every enumerated vector belongs to the prescribed coordinate box.
    intro j i
    have hs_mem : s j ∈ box := by
      rw [← hs_range]
      exact ⟨j, rfl⟩
    exact hs_mem i
  · -- Every boxed vector appears somewhere in the finite parametrization.
    intro ρ hρ
    have hρ_mem : ρ ∈ box := hρ
    rw [← hs_range] at hρ_mem
    exact hρ_mem

/-- A finite integral family admits finitely many bounded integral
remainders that cover every integral point of its cone after removing a nonnegative integral part.
-/
lemma exists_finite_integral_remainders
    {q : ℕ}
    (a : Fin q → Fin n → ℤ) :
    ∃ t : ℕ, ∃ s : Fin t → Fin n → ℤ,
      (∀ j : Fin t,
        (fun i ↦ (s j i : ℚ)) ∈
          (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
            Set (Fin n → ℚ))) ∧
        ∀ z : Fin n → ℤ,
          (fun i ↦ (z i : ℚ)) ∈
            (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
              Set (Fin n → ℚ)) →
            ∃ j : Fin t, ∃ μ : Fin q →₀ ℕ,
              z = s j + μ.sum (fun l c ↦ c • a l) := by
  classical
  let lower : Fin n → ℤ := fun i ↦ ∑ l : Fin q, min (a l i) 0
  let upper : Fin n → ℤ := fun i ↦ ∑ l : Fin q, max (a l i) 0
  obtain ⟨tBox, sBox, hsBox_mem, hsBox_cover⟩ :=
    exists_fin_enumeration_int_box lower upper
  let remainderIndex : Set (Fin tBox) :=
    {j |
      (fun i ↦ (sBox j i : ℚ)) ∈
        (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
          Set (Fin n → ℚ))}
  obtain ⟨t, e, he_inj, he_range⟩ := (Set.toFinite remainderIndex).fin_param
  let s : Fin t → Fin n → ℤ := fun j ↦ sBox (e j)
  refine ⟨t, s, ?_, ?_⟩
  · -- The filtered enumeration keeps exactly the bounded remainders that still lie in the cone.
    intro j
    have hej : e j ∈ remainderIndex := by
      rw [← he_range]
      exact ⟨j, rfl⟩
    exact hej
  · intro z hz
    obtain ⟨coeff, μ₀, ρ, hcoeff_nonneg, hz_split, hρ_eq, hfract_nonneg, hfract_lt_one⟩ :=
      exists_fract_remainder_of_integral_point a hz
    have hρ_mem :
        (fun i ↦ (ρ i : ℚ)) ∈
          (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
            Set (Fin n → ℚ)) := by
      -- The fractional remainder is itself a nonnegative conic combination of the generators.
      refine PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mpr
        ⟨(fun l ↦ Int.fract (coeff l)), (fun l ↦ hfract_nonneg l), ?_⟩
      simpa using hρ_eq
    have hρ_box :
        ∀ i : Fin n, ρ i ∈ Set.Icc (lower i) (upper i) := by
      intro i
      have hcoordBox :=
        weighted_int_sum_mem_Icc
          (fun l : Fin q ↦ a l i)
          (fun l ↦ Int.fract (coeff l))
          hfract_nonneg
          (fun l ↦ (hfract_lt_one l).le)
      have hcoordEq :
          (ρ i : ℚ) = ∑ l : Fin q, Int.fract (coeff l) * (a l i : ℚ) := by
        simpa [Pi.smul_apply] using congrFun hρ_eq i
      rw [← hcoordEq] at hcoordBox
      rcases hcoordBox with ⟨hl, hu⟩
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    rcases hsBox_cover ρ hρ_box with ⟨jBox, hjBox⟩
    have hjBox_mem : jBox ∈ remainderIndex := by
      change (fun i ↦ (sBox jBox i : ℚ)) ∈
        (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
          Set (Fin n → ℚ))
      simpa [hjBox] using hρ_mem
    have hjBox_range : jBox ∈ Set.range e := by
      rw [he_range]
      exact hjBox_mem
    rcases hjBox_range with ⟨j, rfl⟩
    refine ⟨j, μ₀, ?_⟩
    -- Put the chosen remainder back into the floor/fract decomposition of `z`.
    simpa [s, hjBox, add_comm, add_left_comm, add_assoc] using hz_split

/-- The rational cone generated by a finite family of integer vectors has a finite family
of integer vectors in the same cone that generates every integer point by a natural
linear combination. -/
theorem exists_finite_integral_hilbert_basis
    {q : ℕ} (a : Fin q → Fin n → ℤ) :
    ∃ t : ℕ, ∃ h : Fin t → Fin n → ℤ,
      (∀ j : Fin t, (fun i ↦ (h j i : ℚ)) ∈
        (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
          Set (Fin n → ℚ))) ∧
      ∀ z : Fin n → ℤ,
        (fun i ↦ (z i : ℚ)) ∈
          (PointedCone.hull ℚ (Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) :
            Set (Fin n → ℚ)) →
        ∃ μ : Fin t →₀ ℕ, z = μ.sum (fun j c ↦ c • h j) := by
  classical
  obtain ⟨t, s, hs_mem, hs_cover⟩ := exists_finite_integral_remainders a
  let h : Fin (t + q) → Fin n → ℤ := Fin.append s a
  refine ⟨t + q, h, ?_, ?_⟩
  · intro j
    -- Each new basis vector is either a cone remainder or an original generator.
    refine Fin.addCases ?_ ?_ j
    · intro k
      simpa [h] using hs_mem k
    · intro k
      simpa [h] using
        (PointedCone.subset_hull
          (s := Set.range fun l : Fin q ↦ fun u ↦ (a l u : ℚ)) ⟨k, rfl⟩)
  · intro z hz
    obtain ⟨j, μ, hz_split⟩ := hs_cover z hz
    let coeff : Fin (t + q) → ℕ := Fin.append (Pi.single j 1) (fun k ↦ μ k)
    let ν : Fin (t + q) →₀ ℕ := Finsupp.equivFunOnFinite.symm coeff
    refine ⟨ν, ?_⟩
    -- Splitting the final finite sum recovers the selected remainder and the old generators.
    ext i
    have hzeroH : ∀ j : Fin (t + q), (0 : ℕ) • h j = 0 := by
      intro j
      simp
    have hzeroA : ∀ j : Fin q, (0 : ℕ) • a j = 0 := by
      intro j
      simp
    have hμCoord :
        (μ.sum (fun j c ↦ c • a j)) i = ∑ j : Fin q, μ j * a j i := by
      rw [Finsupp.sum_fintype _ _ hzeroA, Finset.sum_apply]
      simp
    have hzCoord := congrFun hz_split i
    simp only [Pi.add_apply] at hzCoord
    rw [hμCoord] at hzCoord
    rw [Finsupp.sum_fintype _ _ hzeroH, Fin.sum_univ_add]
    simp only [nsmul_eq_mul, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply]
    simpa [ν, coeff, h, Pi.single_apply] using hzCoord

/-- Reindexing a rational family by an equivalence preserves the
Hilbert-basis property. -/
lemma isRationalHilbertBasis_comp_equiv_iff
    {ι κ : Type*}
    (e : ι ≃ κ)
    (a : κ → Fin n → ℚ) :
    PointedCone.IsRationalHilbertBasis (a ∘ e) ↔ PointedCone.IsRationalHilbertBasis a := by
  constructor
  · intro h z hz
    have hz' :
        (fun i ↦ (z i : ℚ)) ∈
          (PointedCone.hull ℚ (Set.range (a ∘ e)) : Set (Fin n → ℚ)) := by
      simpa [Function.comp, Set.range_comp] using hz
    rcases h z hz' with ⟨u, hu⟩
    refine ⟨u.mapDomain e, ?_⟩
    -- Push the finitely supported witness through the index equivalence once.
    calc
      (fun i ↦ (z i : ℚ))
          = u.sum (fun i c ↦ c • a (e i)) := hu
      _ = (u.mapDomain e).sum (fun k c ↦ c • a k) := by
            symm
            simpa [Finsupp.linearCombination_apply] using
              (Finsupp.linearCombination_mapDomain
                (R := ℕ) (v' := a) e u)
  · intro h z hz
    have hz' :
        (fun i ↦ (z i : ℚ)) ∈
          (PointedCone.hull ℚ (Set.range a) : Set (Fin n → ℚ)) := by
      simpa [Function.comp, Set.range_comp] using hz
    rcases h z hz' with ⟨u, hu⟩
    refine ⟨u.mapDomain e.symm, ?_⟩
    -- The reverse transport uses the inverse equivalence on witnesses.
    calc
      (fun i ↦ (z i : ℚ))
          = u.sum (fun k c ↦ c • a k) := hu
      _ = (u.mapDomain e.symm).sum (fun i c ↦ c • a (e i)) := by
            symm
            simpa [Finsupp.linearCombination_apply] using
              (Finsupp.linearCombination_mapDomain
                (R := ℕ) (v' := fun i : ι ↦ a (e i)) e.symm u)

/-- Every finite integral family admits a positive integer scaling whose
rational realization is a Hilbert basis. -/
lemma exists_isRationalHilbertBasis_scale_integral
    {ι : Type*}
    [Fintype ι]
    (a : ι → Fin n → ℤ) :
    ∃ k : ℕ+,
      PointedCone.IsRationalHilbertBasis
        (fun i ↦ ((k : ℚ)⁻¹) • (fun t ↦ (a i t : ℚ))) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let aFin : Fin (Fintype.card ι) → Fin n → ℤ := fun j ↦ a (e.symm j)
  obtain ⟨t, s, hs_mem, hs_cover⟩ := exists_finite_integral_remainders aFin
  obtain ⟨k, hk⟩ :=
    exists_common_scaling_of_integral_points
      (fun i : Fin (Fintype.card ι) ↦ fun t ↦ (aFin i t : ℚ))
      s
      hs_mem
  refine ⟨k, ?_⟩
  have hFin :
      PointedCone.IsRationalHilbertBasis
        (fun i : Fin (Fintype.card ι) ↦ ((k : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ))) := by
    intro z hz
    have hz_unscaled :
        (fun i ↦ (z i : ℚ)) ∈
          (PointedCone.hull ℚ (Set.range fun i : Fin (Fintype.card ι) ↦ fun t ↦ (aFin i t : ℚ)) :
            Set (Fin n → ℚ)) := by
      rcases (Conic.mem_cone_iff.mp hz) with ⟨m, r', hr_mem, coeff, hcoeff_nonneg, hz_eq⟩
      let idx : Fin m → Fin (Fintype.card ι) := fun j ↦ Classical.choose (hr_mem j)
      have hidx :
          ∀ j : Fin m,
            r' j = ((k : ℚ)⁻¹) • (fun t ↦ (aFin (idx j) t : ℚ)) := by
        intro j
        exact (Classical.choose_spec (hr_mem j)).symm
      have hz_selected :
          (fun i ↦ (z i : ℚ)) ∈
            (PointedCone.hull ℚ (Set.range fun j : Fin m ↦ fun t ↦ (aFin (idx j) t : ℚ)) :
              Set (Fin n → ℚ)) := by
        refine PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mpr
          ⟨(fun j ↦ coeff j * (k : ℚ)⁻¹), (fun j ↦ mul_nonneg (hcoeff_nonneg j) (by positivity)), ?_⟩
        ext t
        calc
          (fun i ↦ (z i : ℚ)) t = (∑ j : Fin m, coeff j • r' j) t := by
            simpa using congrFun hz_eq t
          _ = ∑ j : Fin m, coeff j * r' j t := by
                simp [Pi.smul_apply]
          _ = ∑ j : Fin m, coeff j * ((((k : ℚ)⁻¹) • (fun t ↦ (aFin (idx j) t : ℚ))) t) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [hidx j]
          _ = ∑ j : Fin m, (coeff j * (k : ℚ)⁻¹) * (aFin (idx j) t : ℚ) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [Pi.smul_apply, mul_assoc]
          _ = (∑ j : Fin m, (coeff j * (k : ℚ)⁻¹) •
                (fun t ↦ (aFin (idx j) t : ℚ))) t := by
                simp [Pi.smul_apply]
      refine
        (show
          (PointedCone.hull ℚ (Set.range fun j : Fin m ↦ fun t ↦ (aFin (idx j) t : ℚ)) :
            Set (Fin n → ℚ)) ⊆
            (PointedCone.hull ℚ
              (Set.range fun i : Fin (Fintype.card ι) ↦ fun t ↦ (aFin i t : ℚ)) :
                Set (Fin n → ℚ)) from ?_) hz_selected
      exact Submodule.span_mono <| by
        intro y hy
        rcases hy with ⟨j, rfl⟩
        exact ⟨idx j, rfl⟩
    rcases hs_cover z hz_unscaled with ⟨j, μ, hz_split⟩
    rcases hk j with ⟨u, hu⟩
    have hμ_unit :
        (fun t ↦ ((μ.sum (fun i c ↦ c • aFin i)) t : ℚ)) =
          μ.sum
            (fun i c ↦ c • (((1 : ℕ+) : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ))) := by
      -- Regard the integral part as a witness at denominator `1`.
      ext t
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_apply]
      simp [nsmul_eq_mul, Pi.smul_apply]
    rcases
        exists_scaled_combination_of_scaling_dvd
          (r := fun i : Fin (Fintype.card ι) ↦ fun t ↦ (aFin i t : ℚ))
          (z := fun t ↦ ((μ.sum (fun i c ↦ c • aFin i)) t : ℚ))
          (k₁ := 1)
          (k₂ := k)
          (one_dvd (k : ℕ))
          hμ_unit with
      ⟨μ', hμ'⟩
    refine ⟨u + μ', ?_⟩
    have hz_cast :
        (fun t ↦ (z t : ℚ)) =
          (fun t ↦ (s j t : ℚ)) +
            (fun t ↦ ((μ.sum (fun i c ↦ c • aFin i)) t : ℚ)) := by
      -- Cast the integer remainder decomposition coordinatewise to `ℚ`.
      ext t
      change (z t : ℚ) = (s j t : ℚ) + ((μ.sum (fun i c ↦ c • aFin i)) t : ℚ)
      exact_mod_cast congrFun hz_split t
    calc
      (fun t ↦ (z t : ℚ))
          = (fun t ↦ (s j t : ℚ)) +
              (fun t ↦ ((μ.sum (fun i c ↦ c • aFin i)) t : ℚ)) := hz_cast
      _ = u.sum
            (fun i c ↦ c • (((k : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ)))) +
            μ'.sum
              (fun i c ↦ c • (((k : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ)))) := by
            rw [hu, hμ']
      _ = (u + μ').sum
            (fun i c ↦ c • (((k : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ)))) := by
            symm
            rw [Finsupp.sum_add_index]
            · intro i
              simp
            · intro i c₁ c₂
              simp [add_smul]
  -- Transport the indexed `Fin` witness back to the original family.
  have htransport :=
    (isRationalHilbertBasis_comp_equiv_iff e
      (fun i : Fin (Fintype.card ι) ↦ ((k : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ)))).2 hFin
  have hfamily :
      ((fun i : Fin (Fintype.card ι) ↦ ((k : ℚ)⁻¹) • (fun t ↦ (aFin i t : ℚ))) ∘ e) =
        (fun i : ι ↦ ((k : ℚ)⁻¹) • (fun t ↦ (a i t : ℚ))) := by
    funext i
    simp [aFin]
  simpa [hfamily] using htransport

/-- Every finite rational family admits some positive integer scaling
whose generators form a Hilbert basis. -/
lemma exists_isRationalHilbertBasis_scale
    {ι : Type*}
    [Fintype ι]
    (r : ι → Fin n → ℚ) :
    ∃ k : ℕ+, PointedCone.IsRationalHilbertBasis (fun i ↦ ((k : ℚ)⁻¹) • r i) := by
  classical
  let d : ι → ℕ := fun i ↦ rational_vector_common_denominator (r i)
  have hd_ne_zero : ∀ i : ι, d i ≠ 0 := by
    intro i
    exact rational_vector_common_denominator_ne_zero (r i)
  let D : ℕ+ := ⟨∏ i : ι, d i, by
    exact Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (hd_ne_zero i)⟩
  have hdiv : ∀ i : ι, d i ∣ (D : ℕ) := by
    intro i
    dsimp [D]
    exact Finset.dvd_prod_of_mem (fun j : ι ↦ d j) (by simp)
  choose q hq using hdiv
  let a : ι → Fin n → ℤ := fun i ↦ q i • common_denominator_scaled_vector (r i)
  have ha_eq :
      ∀ i : ι, (fun t ↦ (a i t : ℚ)) = (D : ℚ) • r i := by
    intro i
    -- Multiply the vector-specific common-denominator clearing by the remaining quotient to reach
    -- the global common denominator `D`.
    calc
      (fun t ↦ (a i t : ℚ))
          = (q i : ℚ) • (fun t ↦ (common_denominator_scaled_vector (r i) t : ℚ)) := by
              ext t
              simp [a, Pi.smul_apply, nsmul_eq_mul]
      _ = (q i : ℚ) • ((rational_vector_common_denominator (r i) : ℚ) • r i) := by
            rw [common_denominator_scaled_vector_eq_smul]
      _ = (D : ℚ) • r i := by
            rw [smul_smul]
            rw [hq i, Nat.cast_mul, mul_comm]
  obtain ⟨k, hk⟩ := exists_isRationalHilbertBasis_scale_integral a
  have hscaled :
      PointedCone.IsRationalHilbertBasis
        (fun i ↦ ((D : ℚ)⁻¹) • (((k : ℚ)⁻¹) • (fun t ↦ (a i t : ℚ)))) :=
    IsRationalHilbertBasis.pnat_inv_smul D hk
  refine ⟨k, ?_⟩
  have hfamily :
      (fun i ↦ ((D : ℚ)⁻¹) • (((k : ℚ)⁻¹) • (fun t ↦ (a i t : ℚ)))) =
        (fun i ↦ ((k : ℚ)⁻¹) • r i) := by
    funext i
    have hD_ne : (D : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt D.pos)
    calc
      ((D : ℚ)⁻¹) • (((k : ℚ)⁻¹) • (fun t ↦ (a i t : ℚ)))
          = ((D : ℚ)⁻¹) • (((k : ℚ)⁻¹) • ((D : ℚ) • r i)) := by
              rw [ha_eq i]
      _ = ((D : ℚ)⁻¹) • ((D : ℚ) • (((k : ℚ)⁻¹) • r i)) := by
            have hcomm :
                ((k : ℚ)⁻¹) • ((D : ℚ) • r i) =
                  (D : ℚ) • (((k : ℚ)⁻¹) • r i) := by
              simp [smul_smul, mul_comm]
            rw [hcomm]
      _ = ((k : ℚ)⁻¹) • r i := by
            simp [inv_smul_smul₀ hD_ne]
  simpa [hfamily] using hscaled

/-- A single positive integer denominator makes every subfamily of the rational rows of `A`
into a Hilbert basis after division by that denominator. -/
lemma exists_isRationalHilbertBasis_scale_all_subsets
    (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ k : ℕ+, ∀ S : Set (Fin m),
      PointedCone.IsRationalHilbertBasis (fun i : S ↦ ((k : ℚ)⁻¹) • A i.1) := by
  classical
  -- First choose one scaling witness for each subset of rows.
  have hsubset :
      ∀ S : Set (Fin m),
        ∃ k : ℕ+, PointedCone.IsRationalHilbertBasis (fun i : S ↦ ((k : ℚ)⁻¹) • A i.1) := by
    intro S
    exact exists_isRationalHilbertBasis_scale (fun i : S ↦ A i.1)
  let kS : Set (Fin m) → ℕ+ := fun S ↦ Classical.choose (hsubset S)
  let k : ℕ+ := ⟨∏ S : Set (Fin m), (kS S : ℕ), by
    exact Finset.prod_pos fun S _ ↦ (kS S).pos⟩
  refine ⟨k, ?_⟩
  intro S
  have hbase :
      PointedCone.IsRationalHilbertBasis (fun i : S ↦ ((kS S : ℚ)⁻¹) • A i.1) :=
    Classical.choose_spec (hsubset S)
  have hdiv : (kS S : ℕ) ∣ (k : ℕ) := by
    dsimp [k]
    exact Finset.dvd_prod_of_mem (fun T : Set (Fin m) ↦ (kS T : ℕ)) (by simp)
  -- The product scaling is a further down-scaling of the subset-specific witness.
  exact IsRationalHilbertBasis.of_scaling_dvd (r := fun i : S ↦ A i.1) hdiv hbase

end PointedCone
