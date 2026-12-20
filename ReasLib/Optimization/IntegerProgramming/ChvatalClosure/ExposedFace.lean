/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints
public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Optimization.IntegerProgramming.IntegralPresentation
import ReasLib.Optimization.LinearProgramming.Duality
import all ReasLib.Optimization.LinearProgramming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chvátal closure on exposed faces

Taking the pure-integer Chvátal closure of an exposed face of a rational
polyhedron agrees with intersecting the closure of the polyhedron with that
face. The identity also holds after any finite number of closure steps.
For a valid inequality with integral coefficients and bound, an empty equality
face permits a Chvátal step that reduces the bound by one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

open scoped BigOperators Matrix

public section

namespace ChvatalClosure

variable {n : ℕ}

/-- For a system with integer matrix and right-hand side, the pure-integer Chvátal closure of
an active-constraint face equals the closure of the feasible region intersected with that face. -/
lemma pureInteger_eq_inter_of_activeConstraintFace
    {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (I : Set (Fin m)) :
    ChvatalClosure.pureInteger
        (active_constraint_face (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) I) =
      ChvatalClosure.pureInteger
          (primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ))) ∩
        active_constraint_face (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) I := by
  classical
  let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  let bReal : Fin m → ℝ := fun i ↦ (b i : ℝ)
  let Aaux : Matrix (Fin (m + m)) (Fin n) ℝ := activeConstraintFaceMatrix AReal I
  let baux : Fin (m + m) → ℝ := activeConstraintFaceRhs bReal I
  have hFaceEq :
      active_constraint_face AReal bReal I = primal_feasible_region Aaux baux :=
    active_constraint_face_eq_polyhedronAux AReal bReal I
  have hAmbientClosure :
      ChvatalClosure.pureInteger (primal_feasible_region AReal bReal) =
        chvatalClosure AReal bReal Finset.univ :=
    ChvatalClosure.pureInteger_eq_matrix AReal bReal
  have hFaceClosure :
      ChvatalClosure.pureInteger (active_constraint_face AReal bReal I) =
        chvatalClosure Aaux baux Finset.univ := by
    rw [hFaceEq]
    exact ChvatalClosure.pureInteger_eq_matrix Aaux baux
  ext x
  rw [hFaceClosure, hAmbientClosure, Set.mem_inter_iff,
    chvatalClosure.mem_iff, chvatalClosure.mem_iff]
  constructor
  · intro hx
    have hxFace : x ∈ active_constraint_face AReal bReal I := by
      simpa [hFaceEq] using hx.1
    refine ⟨?_, hxFace⟩
    refine ⟨mem_polyhedron_of_mem_active_constraint_face hxFace, ?_⟩
    intro v hv
    let uLift : Fin (m + m) → ℝ := Fin.append v (fun _ : Fin m ↦ 0)
    have huLiftCast : ∀ i : Fin m, uLift (Fin.castAdd m i) = v i := by
      intro i
      simpa [uLift] using (Fin.append_left v (fun _ : Fin m ↦ 0) i)
    have huLiftNat : ∀ i : Fin m, uLift (Fin.natAdd m i) = 0 := by
      intro i
      simpa [uLift] using (Fin.append_right v (fun _ : Fin m ↦ 0) i)
    have huLiftRow : uLift ᵥ* Aaux = v ᵥ* AReal := by
      funext j
      calc
        (uLift ᵥ* Aaux) j
            = ∑ i : Fin m, uLift (Fin.castAdd m i) * AReal i j +
                ∑ i : Fin m, uLift (Fin.natAdd m i) * Aaux (Fin.natAdd m i) j := by
                  simp [Aaux, Matrix.vecMul, dotProduct, Fin.sum_univ_add,
                    activeConstraintFaceMatrix_castAdd]
        _ = ∑ i : Fin m, v i * AReal i j + ∑ i : Fin m, 0 := by
              congr 1
              · refine Finset.sum_congr rfl ?_
                intro i hi
                rw [huLiftCast i]
              · refine Finset.sum_congr rfl ?_
                intro i hi
                rw [huLiftNat i]
                simp
        _ = (v ᵥ* AReal) j := by
              simp [Matrix.vecMul, dotProduct]
    have huLiftRhs : uLift ⬝ᵥ baux = v ⬝ᵥ bReal := by
      calc
        uLift ⬝ᵥ baux
            = ∑ i : Fin m, uLift (Fin.castAdd m i) * bReal i +
                ∑ i : Fin m, uLift (Fin.natAdd m i) * baux (Fin.natAdd m i) := by
                  simp [baux, dotProduct, Fin.sum_univ_add, activeConstraintFaceRhs_castAdd]
        _ = ∑ i : Fin m, v i * bReal i + ∑ i : Fin m, 0 := by
              congr 1
              · refine Finset.sum_congr rfl ?_
                intro i hi
                rw [huLiftCast i]
              · refine Finset.sum_congr rfl ?_
                intro i hi
                rw [huLiftNat i]
                simp
        _ = v ⬝ᵥ bReal := by
              simp [dotProduct]
    have huLift : IsChvatalMultiplier Aaux Finset.univ uLift := by
      rw [isChvatalMultiplier_univ_iff] at hv ⊢
      constructor
      · intro p
        refine Fin.addCases ?_ ?_ p
        · intro i
          simpa [huLiftCast i] using hv.1 i
        · intro i
          rw [huLiftNat i]
      · intro j
        rcases hv.2 j with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        simpa [huLiftRow] using hz
    -- Every ambient Chvátal cut is already one of the auxiliary face-system cuts.
    simpa [huLiftRow, huLiftRhs] using hx.2 uLift huLift
  · rintro ⟨hxAmbient, hxFace⟩
    refine ⟨?_, ?_⟩
    · rw [← hFaceEq]
      exact hxFace
    intro u hu
    rw [isChvatalMultiplier_univ_iff] at hu
    let yPrime : Fin m → ℝ := fun i ↦ if i ∈ I then 0 else u (Fin.castAdd m i)
    let yDouble : Fin m → ℝ := fun i ↦
      if i ∈ I then u (Fin.castAdd m i) - u (Fin.natAdd m i) else 0
    let uFrac : Fin m → ℝ := fun i ↦ Int.fract (yDouble i)
    let uCorr : Fin m → ℝ := yPrime + uFrac
    let w : Fin m → ℤ := fun i ↦ Int.floor (yDouble i)
    have hxFaceEq :
        ∀ i : Fin m, i ∈ I → (AReal *ᵥ x) i = bReal i :=
      (mem_active_constraint_face_iff.mp hxFace).1
    have hyDouble_zero : ∀ i : Fin m, i ∉ I → yDouble i = 0 := by
      intro i hi
      simp [yDouble, hi]
    have hw_zero : ∀ i : Fin m, i ∉ I → w i = 0 := by
      intro i hi
      simp [w, hyDouble_zero i hi]
    have huSplitRow :
        u ᵥ* Aaux = yPrime ᵥ* AReal + yDouble ᵥ* AReal := by
      funext j
      -- Split the auxiliary multiplier into the inactive ambient part and the signed active part.
      calc
        (u ᵥ* Aaux) j
            = ∑ i : Fin m, u (Fin.castAdd m i) * AReal i j +
                ∑ i : Fin m, u (Fin.natAdd m i) * Aaux (Fin.natAdd m i) j := by
                  simp [Aaux, activeConstraintFaceMatrix, Matrix.vecMul, dotProduct,
                    Fin.sum_univ_add]
        _ = ∑ i : Fin m,
              (u (Fin.castAdd m i) * AReal i j + u (Fin.natAdd m i) * Aaux (Fin.natAdd m i) j) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin m, (yPrime i * AReal i j + yDouble i * AReal i j) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hiI : i ∈ I
              · rw [show Aaux (Fin.natAdd m i) = -AReal i by
                      simpa [Aaux] using activeConstraintFaceMatrix_natAdd_of_mem AReal I i hiI]
                simp [yPrime, yDouble, hiI]
                ring_nf
              · rw [show Aaux (Fin.natAdd m i) = 0 by
                      simpa [Aaux] using activeConstraintFaceMatrix_natAdd_of_not_mem AReal I i hiI]
                simp [yPrime, yDouble, hiI]
        _ = (yPrime ᵥ* AReal) j + (yDouble ᵥ* AReal) j := by
              simp [Matrix.vecMul, dotProduct, Finset.sum_add_distrib]
    have huSplitRhs :
        u ⬝ᵥ baux = yPrime ⬝ᵥ bReal + yDouble ⬝ᵥ bReal := by
      -- The same block split applies to the right-hand side.
      calc
        u ⬝ᵥ baux
            = ∑ i : Fin m, u (Fin.castAdd m i) * bReal i +
                ∑ i : Fin m, u (Fin.natAdd m i) * baux (Fin.natAdd m i) := by
                  simp [baux, activeConstraintFaceRhs, dotProduct, Fin.sum_univ_add]
        _ = ∑ i : Fin m,
              (u (Fin.castAdd m i) * bReal i + u (Fin.natAdd m i) * baux (Fin.natAdd m i)) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin m, (yPrime i * bReal i + yDouble i * bReal i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hiI : i ∈ I
              · rw [show baux (Fin.natAdd m i) = -bReal i by
                      simpa [baux] using activeConstraintFaceRhs_natAdd_of_mem bReal I i hiI]
                simp [yPrime, yDouble, hiI]
                ring_nf
              · rw [show baux (Fin.natAdd m i) = 0 by
                      simpa [baux] using activeConstraintFaceRhs_natAdd_of_not_mem bReal I i hiI]
                simp [yPrime, yDouble, hiI]
        _ = yPrime ⬝ᵥ bReal + yDouble ⬝ᵥ bReal := by
              simp [dotProduct, Finset.sum_add_distrib]
    have huCorr_nonneg : ∀ i : Fin m, 0 ≤ uCorr i := by
      intro i
      by_cases hi : i ∈ I
      · simp [uCorr, yPrime, uFrac, hi, Int.fract_nonneg]
      · have huCast : 0 ≤ u (Fin.castAdd m i) := hu.1 (Fin.castAdd m i)
        simp [uCorr, yPrime, yDouble, uFrac, hi, huCast]
    have huCorrRow :
        uCorr ᵥ* AReal = u ᵥ* Aaux - fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ) := by
      -- The corrected ambient multiplier subtracts the integer floor combination of the rows.
      calc
        uCorr ᵥ* AReal = yPrime ᵥ* AReal + uFrac ᵥ* AReal := by
          rw [show uCorr = yPrime + uFrac by rfl, Matrix.add_vecMul]
        _ = yPrime ᵥ* AReal +
              (yDouble ᵥ* AReal - fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ)) := by
              have hfrac : uFrac ᵥ* AReal =
                  yDouble ᵥ* AReal - fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ) :=
                fract_vecMul_eq_sub_floor A yDouble
              rw [hfrac]
        _ = (yPrime ᵥ* AReal + yDouble ᵥ* AReal) - fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ) := by
              funext j
              simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        _ = u ᵥ* Aaux - fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ) := by
              rw [huSplitRow]
    have huCorrRhs :
        uCorr ⬝ᵥ bReal = u ⬝ᵥ baux - ((w ⬝ᵥ b : ℤ) : ℝ) := by
      calc
        uCorr ⬝ᵥ bReal = yPrime ⬝ᵥ bReal + uFrac ⬝ᵥ bReal := by
          rw [show uCorr = yPrime + uFrac by rfl, add_dotProduct]
        _ = yPrime ⬝ᵥ bReal + (yDouble ⬝ᵥ bReal - ((w ⬝ᵥ b : ℤ) : ℝ)) := by
              have hfrac : uFrac ⬝ᵥ bReal = yDouble ⬝ᵥ bReal - ((w ⬝ᵥ b : ℤ) : ℝ) :=
                fract_dotProduct_eq_sub_floor b yDouble
              rw [hfrac]
        _ = (yPrime ⬝ᵥ bReal + yDouble ⬝ᵥ bReal) - ((w ⬝ᵥ b : ℤ) : ℝ) := by
              ring
        _ = u ⬝ᵥ baux - ((w ⬝ᵥ b : ℤ) : ℝ) := by
              rw [huSplitRhs]
    have huCorrInt : ∀ j : Fin n, ∃ z : ℤ, (uCorr ᵥ* AReal) j = (z : ℝ) := by
      intro j
      rcases hu.2 j with ⟨z, hz⟩
      refine ⟨z - (w ᵥ* A) j, ?_⟩
      have hcoord := congrFun huCorrRow j
      calc
        (uCorr ᵥ* AReal) j
            = (u ᵥ* Aaux) j - (((w ᵥ* A) j : ℤ) : ℝ) := by
                simpa using hcoord
        _ = (z : ℝ) - (((w ᵥ* A) j : ℤ) : ℝ) := by rw [hz]
        _ = ((z - (w ᵥ* A) j : ℤ) : ℝ) := by simp
    have huCorr : IsChvatalMultiplier AReal Finset.univ uCorr := by
      rw [isChvatalMultiplier_univ_iff]
      exact ⟨huCorr_nonneg, huCorrInt⟩
    have hShiftEval :
        (fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ)) ⬝ᵥ x = ((w ⬝ᵥ b : ℤ) : ℝ) := by
      -- The floor-shift row is supported on the active indices, so it evaluates to the same
      -- integer combination of the active right-hand sides on every point of the face.
      calc
        (fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ)) ⬝ᵥ x
            = ((fun i ↦ (w i : ℝ)) ᵥ* AReal) ⬝ᵥ x := by
                congr 1
                funext j
                simp [AReal, Matrix.vecMul, dotProduct]
        _ = (fun i ↦ (w i : ℝ)) ⬝ᵥ (AReal *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec]
        _ = (fun i ↦ (w i : ℝ)) ⬝ᵥ bReal := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hiI : i ∈ I
              · rw [hxFaceEq i hiI]
              · have hwi : w i = 0 := hw_zero i hiI
                simp [hwi]
        _ = ((w ⬝ᵥ b : ℤ) : ℝ) := by
              simp [bReal, dotProduct]
    have huCorrEval :
        (uCorr ᵥ* AReal) ⬝ᵥ x = (u ᵥ* Aaux) ⬝ᵥ x - ((w ⬝ᵥ b : ℤ) : ℝ) := by
      calc
        (uCorr ᵥ* AReal) ⬝ᵥ x
            = (u ᵥ* Aaux - fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ)) ⬝ᵥ x := by
                rw [huCorrRow]
        _ = (u ᵥ* Aaux) ⬝ᵥ x - (fun j ↦ (((w ᵥ* A) j : ℤ) : ℝ)) ⬝ᵥ x := by
              rw [sub_dotProduct]
        _ = (u ᵥ* Aaux) ⬝ᵥ x - ((w ⬝ᵥ b : ℤ) : ℝ) := by
              rw [hShiftEval]
    have hFloorCorr :
        (((⌊uCorr ⬝ᵥ bReal⌋ : ℤ) : ℝ)) =
          ((⌊u ⬝ᵥ baux⌋ : ℤ) : ℝ) - ((w ⬝ᵥ b : ℤ) : ℝ) := by
      rw [huCorrRhs]
      calc
        (((⌊u ⬝ᵥ baux - ((w ⬝ᵥ b : ℤ) : ℝ)⌋ : ℤ) : ℝ))
            = (((Int.floor (u ⬝ᵥ baux) - (w ⬝ᵥ b)) : ℤ) : ℝ) := by
                exact_mod_cast (Int.floor_sub_intCast (u ⬝ᵥ baux) (w ⬝ᵥ b))
        _ = ((⌊u ⬝ᵥ baux⌋ : ℤ) : ℝ) - ((w ⬝ᵥ b : ℤ) : ℝ) := by
              simp
    have hCorrectedCut :
        (u ᵥ* Aaux) ⬝ᵥ x - ((w ⬝ᵥ b : ℤ) : ℝ) ≤
          ((⌊u ⬝ᵥ baux⌋ : ℤ) : ℝ) - ((w ⬝ᵥ b : ℤ) : ℝ) := by
      calc
        (u ᵥ* Aaux) ⬝ᵥ x - ((w ⬝ᵥ b : ℤ) : ℝ)
            = (uCorr ᵥ* AReal) ⬝ᵥ x := by
                rw [huCorrEval]
        _ ≤ ((⌊uCorr ⬝ᵥ bReal⌋ : ℤ) : ℝ) := hxAmbient.2 uCorr huCorr
        _ = ((⌊u ⬝ᵥ baux⌋ : ℤ) : ℝ) - ((w ⬝ᵥ b : ℤ) : ℝ) := hFloorCorr
    -- The corrected ambient cut implies the original auxiliary cut after canceling the same
    -- integer floor shift on both sides.
    linarith

/-- The pure-integer Chvátal closure of an exposed face of a rational polyhedron equals the
closure of the polyhedron intersected with the face. -/
lemma pureInteger_eq_inter_of_isExposed
    (P F : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P)
    (hF_face : IsExposed ℝ P F) :
    ChvatalClosure.pureInteger F =
      ChvatalClosure.pureInteger P ∩ F := by
  by_cases hF_empty : F = ∅
  · -- The empty-face case is immediate because the closure predicate keeps ambient membership.
    rw [hF_empty]
    ext x
    rw [ChvatalClosure.mem_pureInteger_iff]
    simp
  · have hF_nonempty : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
    obtain ⟨m, A, b, hP_eq⟩ := is_rational_polyhedron_iff.mp hP_rational
    obtain ⟨Aint, bint, hIntegralEq⟩ :=
      RationalMatrixPolyhedron.exists_int_system A b
    have hPIntegral :
        P =
          primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := by
      rw [hP_eq]
      exact hIntegralEq
    have hFIntegral :
        IsExposed ℝ
          (primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)))
          F := by
      simpa [hPIntegral] using hF_face
    obtain ⟨I, hI⟩ :=
      exists_eq_active_constraint_face_of_isExposed
        (Aint.map (Int.castRingHom ℝ))
        (fun i ↦ (bint i : ℝ))
        F
        hFIntegral
        hF_nonempty
    -- Apply the active-row law to the integral presentation of the exposed face.
    simpa [hPIntegral, hI] using
      pureInteger_eq_inter_of_activeConstraintFace Aint bint I

/-- For any exposed face `F` of a rational polyhedron `P`, the `s`-th pure-integer Chvátal
closure of `F` is the intersection of the `s`-th closure of `P` with `F`. -/
theorem iterate_pureInteger_eq_inter_of_isExposed
    (P F : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P)
    (hF_face : IsExposed ℝ P F)
    (s : ℕ) :
    (ChvatalClosure.pureInteger^[s]) F =
      (ChvatalClosure.pureInteger^[s]) P ∩ F := by
  induction s generalizing P F with
  | zero =>
      ext x
      constructor
      · intro hx
        exact ⟨hF_face.subset hx, hx⟩
      · intro hx
        exact hx.2
  | succ s ih =>
      by_cases hF_empty : F = ∅
      · -- The empty-face case is trivial because every iterate of `∅` is still `∅`.
        have hClosureEmpty : ChvatalClosure.pureInteger (∅ : Set (Fin n → ℝ)) = ∅ := by
          ext x
          rw [ChvatalClosure.mem_pureInteger_iff]
          simp
        rw [hF_empty, Function.iterate_succ_apply, hClosureEmpty,
          iterate_pureInteger_empty]
        simp
      · have hF_nonempty : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
        obtain ⟨c, δ, hvalid, hF_eq⟩ := hF_face.exists_eq_face_set_of_nonempty hF_nonempty
        let Q : Set (Fin n → ℝ) := ChvatalClosure.pureInteger P
        have hQ_rational : is_rational_polyhedron Q := by
          simpa [Q, Function.iterate_succ_apply] using
            isRationalPolyhedron_iterate_pureInteger P hP_rational 1
        have hQ_subset : Q ⊆ P := pureInteger_subset P
        have hQ_face : IsExposed ℝ Q (Q ∩ F) := by
          -- Keep the exposing inequality fixed and restrict only the ambient set.
          rw [hF_eq]
          exact isExposed_inter_face_set_of_valid_inequality hQ_subset hvalid
        have hOneStep :
            ChvatalClosure.pureInteger F =
              ChvatalClosure.pureInteger P ∩ F :=
          pureInteger_eq_inter_of_isExposed P F hP_rational hF_face
        calc
          (ChvatalClosure.pureInteger^[s + 1]) F
              = (ChvatalClosure.pureInteger^[s]) (ChvatalClosure.pureInteger F) := by
                  rw [Function.iterate_succ_apply]
          _ = (ChvatalClosure.pureInteger^[s]) (Q ∩ F) := by
                simpa [Q] using congrArg (ChvatalClosure.pureInteger^[s]) hOneStep
          _ = (ChvatalClosure.pureInteger^[s]) Q ∩ (Q ∩ F) := by
                exact ih Q (Q ∩ F) hQ_rational hQ_face
          _ = (ChvatalClosure.pureInteger^[s]) Q ∩ F := by
                ext x
                constructor
                · rintro ⟨hxCut, hxFace⟩
                  exact ⟨hxCut, hxFace.2⟩
                · intro hx
                  exact ⟨hx.1, iterate_pureInteger_subset Q s hx.1, hx.2⟩
          _ = (ChvatalClosure.pureInteger^[s + 1]) P ∩ F := by
                simp [Q, Function.iterate_succ_apply]

/-- On a rational polyhedron `P`, if the equality face of a valid integral inequality
with bound `d` is empty, one pure-integer Chvátal closure step makes `d - 1` valid
for the same row. -/
theorem valid_pred_of_empty_face
    (P : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P)
    {cInt : Fin n → ℤ}
    {d : ℤ}
    (hvalid :
      is_valid_inequality P (fun j ↦ (cInt j : ℝ)) (d : ℝ))
    (hFace_empty :
      face_set P (fun j ↦ (cInt j : ℝ)) (d : ℝ) = ∅) :
    is_valid_inequality
      (ChvatalClosure.pureInteger P)
      (fun j ↦ (cInt j : ℝ))
      ((d - 1 : ℤ) : ℝ) := by
  classical
  by_cases hP_empty : P = ∅
  · apply is_valid_inequality_iff.mpr
    intro x hx
    have hxP : x ∈ P := (ChvatalClosure.mem_pureInteger_iff.mp hx).1
    rw [hP_empty] at hxP
    have hxFalse : False := (Set.mem_empty_iff_false x).mp hxP
    exact hxFalse.elim
  · have hP_nonempty : P.Nonempty := Set.nonempty_iff_ne_empty.mpr hP_empty
    rcases is_rational_polyhedron_iff.mp hP_rational with ⟨m, A, b, hP_eq⟩
    let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.castHom ℝ)
    let bReal : Fin m → ℝ := fun i ↦ (b i : ℝ)
    have hPrimal : P = primal_feasible_region AReal bReal := hP_eq
    have hPrimal_nonempty : (primal_feasible_region AReal bReal).Nonempty :=
      hPrimal ▸ hP_nonempty
    have hDual_nonempty :
        Set.Nonempty (dual_feasible_region AReal (fun j ↦ (cInt j : ℝ))) := by
      refine
        (LinearProgramming.dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions
          AReal (fun j ↦ (cInt j : ℝ))).2 ?_
      intro r hr
      have hrP : r ∈ recessionCone ℝ P := by
        rw [hPrimal,
          polyhedron_recessionCone_eq_homogeneous_solution_set AReal bReal hPrimal_nonempty]
        exact hr
      exact validIneq_nonpositive_on_recessionCone hP_nonempty hvalid hrP
    obtain ⟨xStar, hxStar, hGreatest⟩ :=
      linear_programming_duality_primal_optimum_exists
        AReal
        bReal
        (fun j ↦ (cInt j : ℝ))
        hPrimal_nonempty
        hDual_nonempty
    have hxStarP : xStar ∈ P := hPrimal ▸ hxStar
    have hvalidStar :
        is_valid_inequality P (fun j ↦ (cInt j : ℝ))
          ((fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar) := by
      apply is_valid_inequality_iff.mpr
      intro x hx
      have hxPrimal : x ∈ primal_feasible_region AReal bReal := hPrimal ▸ hx
      have hxObjective :
          (fun j ↦ (cInt j : ℝ)) ⬝ᵥ x =
            (fun j ↦ (cInt j : ℝ)) ⬝ᵥ x := rfl
      exact hGreatest.2 ⟨x, hxPrimal, hxObjective⟩
    have hStar_le : (fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar ≤ (d : ℝ) :=
      is_valid_inequality_iff.mp hvalid hxStarP
    have hStar_ne : (fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar ≠ (d : ℝ) := by
      intro hEq
      have hxFace : xStar ∈ face_set P (fun j ↦ (cInt j : ℝ)) (d : ℝ) := by
        refine (mem_face_set_iff).2 ?_
        refine ⟨hxStarP, ?_⟩
        simpa using hEq
      rw [hFace_empty] at hxFace
      exact (Set.mem_empty_iff_false xStar).mp hxFace
    have hStar_lt : (fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar < (d : ℝ) :=
      lt_of_le_of_ne hStar_le hStar_ne
    have hfloor_lt : Int.floor ((fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar) < d :=
      Int.floor_lt.2 hStar_lt
    have hfloor_le : Int.floor ((fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar) ≤ d - 1 := by
      omega
    apply is_valid_inequality_iff.mpr
    intro x hx
    have hxCut :=
      (ChvatalClosure.mem_pureInteger_iff.mp hx).2 cInt
        (((fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar)) hvalidStar
    have hfloorCast :
        (Int.floor ((fun j ↦ (cInt j : ℝ)) ⬝ᵥ xStar) : ℝ) ≤
          ((d - 1 : ℤ) : ℝ) := by
      exact_mod_cast hfloor_le
    exact le_trans hxCut hfloorCast

end ChvatalClosure
