/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
import Mathlib.Data.Finset.Union

/-!
# Signs under real polynomial specialization

Two ring homomorphisms into the reals that agree on the signs of a polynomial's
coefficients through its natural degree give specializations with the same natural
degree and leading coefficient sign. For a finite family, a single finite set of
coefficients suffices to control both quantities for every member. A real polynomial
of natural degree zero has the sign of its leading coefficient at every point.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Agreement of signs on the bounded
coefficient list fixes the specialized degree and leading coefficient sign. -/
lemma natDegree_eq_and_sign_leadingCoeff_eq_of_sign_coeff_map_eq (p : R[X]) (φ ψ : R →+* ℝ)
    (h : ∀ i ≤ p.natDegree, SignType.sign (φ (p.coeff i)) = SignType.sign (ψ (p.coeff i))) :
    (p.map φ).natDegree = (p.map ψ).natDegree ∧
      SignType.sign (p.map φ).leadingCoeff = SignType.sign (p.map ψ).leadingCoeff := by
  -- Above the formal degree every coefficient vanishes in both specializations.
  have hs (i : ℕ) : SignType.sign ((p.map φ).coeff i) = SignType.sign ((p.map ψ).coeff i) := by
    rw [coeff_map, coeff_map]
    rcases le_or_gt i p.natDegree with hi | hi
    · exact h i hi
    · rw [coeff_eq_zero_of_natDegree_lt hi, φ.map_zero, ψ.map_zero]
  -- A coefficient with sign zero on either side is zero on the other side too.
  have hz (i : ℕ) : (p.map φ).coeff i = 0 ↔ (p.map ψ).coeff i = 0 := by
    rw [← sign_eq_zero_iff (a := (p.map φ).coeff i), hs, sign_eq_zero_iff]
  have hdeg : (p.map φ).natDegree = (p.map ψ).natDegree := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ (hz i).mpr (coeff_eq_zero_of_natDegree_lt hi))
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ (hz i).mp (coeff_eq_zero_of_natDegree_lt hi))
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, leadingCoeff, hdeg]
  exact hs _

/-- A finite family has a common finite
coefficient-sign refinement of all specialized degree and leading-sign strata. -/
lemma exists_degreeAndLeadingSign_certificate {ι : Type*} [Fintype ι] (family : ι → R[X]) :
    ∃ certificate : Finset R, ∀ φ ψ : R →+* ℝ,
      (∀ c ∈ certificate, SignType.sign (φ c) = SignType.sign (ψ c)) → ∀ i,
        ((family i).map φ).natDegree = ((family i).map ψ).natDegree ∧
        SignType.sign ((family i).map φ).leadingCoeff =
          SignType.sign ((family i).map ψ).leadingCoeff := by
  classical
  -- Take the union of the coefficient lists through each polynomial's formal degree.
  let coefficients (i : ι) := (Finset.range ((family i).natDegree + 1)).image (family i).coeff
  refine ⟨Finset.univ.biUnion coefficients, fun φ ψ hagree i ↦
    natDegree_eq_and_sign_leadingCoeff_eq_of_sign_coeff_map_eq (family i) φ ψ (fun k hk ↦ hagree _ ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.mpr hk)⟩

/-- For a real polynomial of natural degree zero, the sign of its evaluation
at every real point equals the sign of its leading coefficient. -/
lemma eval_sign_eq_leadingCoeff_sign_of_natDegree_zero {p : ℝ[X]} (hp : p.natDegree = 0) (x : ℝ) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  -- Degree zero includes the zero polynomial; the constant term handles both cases.
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hp
  rw [eval_C, leadingCoeff_C]

end Polynomial
