/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.NonnegativePolyhedron
public import ReasLib.Optimization.IntegerProgramming.Integral
import ReasLib.Analysis.Convex.MatrixPolyhedron.EncodingBounds
import ReasLib.Analysis.Convex.MatrixPolyhedron.ExposedFace
import ReasLib.Analysis.Convex.MatrixPolyhedron.Vertex
import ReasLib.Optimization.IntegerProgramming.CommonDenominator
import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron
import ReasLib.Optimization.IntegerProgramming.IntervalPolyhedron
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer decomposition property

A set has the integer decomposition property if each integer point in its
`k`-fold dilate is a sum of `k` integer points of the original set, for every
positive integer `k`. For a rational polyhedron of the form `x ≥ 0`, `A x ≤ b`,
this property yields an integer point in every nonempty exposed face and hence
implies integrality. Such a system has the decomposition property when `A` is
totally unimodular and `b` is integral.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

open scoped BigOperators Matrix Pointwise

namespace ReasLib.Optimization.IntegerProgramming

variable {m n : ℕ}

/-- A positive natural multiple of a rational vector is an integer vector after
clearing its coordinate denominators. -/
private lemma exists_nat_int_multiple_of_ratVector
    (v : Fin n → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∃ z : Fin n → ℤ,
      (fun j ↦ (z j : ℝ)) = fun j ↦ (k : ℝ) * (v j : ℝ) := by
  -- Unpack the existing `ℕ+` witness and keep only its positivity proof.
  rcases exists_posNat_int_multiple_of_ratVector v with ⟨k, z, hz⟩
  exact ⟨k, k.2, z, hz⟩

/-- The integer decomposition property: every integral point of a positive integral dilate of `P`
decomposes as a sum of the same number of integral points of `P`. -/
@[expose] def HasIntegerDecompositionProperty
    {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  let integerPoints : Set (ι → ℝ) :=
    Set.range (fun z : ι → ℤ ↦ fun i ↦ (z i : ℝ))
  ∀ k : ℕ+, ∀ x ∈ (((k : ℕ) : ℝ) • P ∩ integerPoints),
      ∃ y : Fin k → ι → ℝ,
        (∀ t : Fin k, y t ∈ P ∩ integerPoints) ∧
        x = fun j ↦ ∑ t : Fin k, y t j

/-- An integer point in the `k`-fold dilate of a set with the integer decomposition property
is the coordinatewise sum of `k` integer points of that set. -/
theorem HasIntegerDecompositionProperty.decompose
    {ι : Type*} {P : Set (ι → ℝ)} (hP : HasIntegerDecompositionProperty P)
    (k : ℕ+) {x : ι → ℝ}
    (hx : x ∈ (((k : ℕ) : ℝ) • P) ∩ Set.range (fun z : ι → ℤ ↦ fun i ↦ (z i : ℝ))) :
    ∃ y : Fin k → ι → ℝ,
      (∀ t : Fin k, y t ∈ P ∩ Set.range (fun z : ι → ℤ ↦ fun i ↦ (z i : ℝ))) ∧
      x = fun j ↦ ∑ t : Fin k, y t j :=
  hP k x hx

/-- A sum over `Fin k` splits into the `0`th term and the remaining
indices. -/
private lemma finSum_eq_head_add_tail
    {k : ℕ+} (f : Fin k → ℝ) :
    (∑ t : Fin k, f t) =
      f 0 + Finset.sum (Finset.univ.erase (0 : Fin k)) f := by
  -- Peel off the distinguished index `0` from the finite sum.
  simpa [add_comm] using
    (Finset.sum_erase_add
      (s := Finset.univ)
      (a := (0 : Fin k))
      (f := f)
      (Finset.mem_univ (0 : Fin k))).symm

/-- Averaging the tail terms of a `Fin k`-family of points in the
nonnegative rational polyhedron stays inside that polyhedron. -/
private lemma tailAverage_mem_nonnegativeRationalPolyhedron
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {k : ℕ+}
    (hk_gt_one : 1 < (k : ℕ))
    {y : Fin k → Fin n → ℝ}
    (hyP : ∀ t : Fin k, y t ∈ nonnegativeRationalPolyhedron A b) :
    (fun j ↦
      (Finset.sum (Finset.univ.erase (0 : Fin k)) (fun t ↦ y t j)) /
        ((((k : ℕ) - 1 : ℕ) : ℝ)) ) ∈
      nonnegativeRationalPolyhedron A b := by
  let tail : Finset (Fin k) := Finset.univ.erase (0 : Fin k)
  let denom : ℝ := ((((k : ℕ) - 1 : ℕ) : ℝ))
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    exact_mod_cast Nat.sub_pos_of_lt hk_gt_one
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  have hweights :
      Finset.sum tail (fun _ ↦ (1 / denom : ℝ)) = 1 := by
    have hcard : tail.card = (k : ℕ) - 1 := by
      simp [tail]
    have hdenom_eq : (((k : ℕ) - 1 : ℕ) : ℝ) = denom := by
      rfl
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hdenom_eq]
    field_simp [hdenom_ne]
  have hcomb :
      Finset.sum tail (fun t ↦ (1 / denom : ℝ) • y t) ∈
        nonnegativeRationalPolyhedron A b := by
    -- Apply convexity to the equal-weight tail barycenter.
    refine (nonnegativeRationalPolyhedron_convex A b).sum_mem ?_ hweights ?_
    · intro t ht
      positivity
    · intro t ht
      exact hyP t
  have hsum_smul :
      Finset.sum tail (fun t ↦ (1 / denom : ℝ) • y t) =
        (1 / denom : ℝ) • Finset.sum tail y := by
    simpa using (Finset.smul_sum (s := tail) (r := (1 / denom : ℝ)) (f := y)).symm
  have hrepr :
      (1 / denom : ℝ) • Finset.sum tail y =
        fun j ↦ Finset.sum tail (fun t ↦ y t j) / denom := by
    -- Rewrite the vector-valued barycenter coordinatewise as the displayed tail average.
    ext j
    simp [Pi.smul_apply, div_eq_mul_inv, mul_comm]
  have hcomb' :
      (fun j ↦ Finset.sum tail (fun t ↦ y t j) / denom) ∈
        nonnegativeRationalPolyhedron A b := by
    rwa [hsum_smul, hrepr] at hcomb
  simpa [tail, denom] using hcomb'

/-- After clearing denominators, the original rational point is the
convex combination of the first IDP summand and the average of the remaining summands. -/
private lemma eq_head_add_tailAverage_of_smul_eq_sum
    {k : ℕ+} {x : Fin n → ℝ} {y : Fin k → Fin n → ℝ}
    (hk_gt_one : 1 < (k : ℕ))
    (hsum : (((k : ℕ) : ℝ) • x) = fun j ↦ ∑ t : Fin k, y t j) :
    x =
      (1 / (((k : ℕ) : ℝ))) • y 0 +
        (((((k : ℕ) - 1 : ℕ) : ℝ) / (((k : ℕ) : ℝ))) •
          (fun j ↦
            (Finset.sum (Finset.univ.erase (0 : Fin k)) (fun t ↦ y t j)) /
              (((((k : ℕ) - 1 : ℕ) : ℝ))))) := by
  let tail : Finset (Fin k) := Finset.univ.erase (0 : Fin k)
  let tailDen : ℝ := ((((k : ℕ) - 1 : ℕ) : ℝ))
  have hk_pos : 0 < (k : ℕ) := lt_trans Nat.zero_lt_one hk_gt_one
  have hkReal_ne : (((k : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hk_pos
  have htailDen_pos : 0 < tailDen := by
    dsimp [tailDen]
    exact_mod_cast Nat.sub_pos_of_lt hk_gt_one
  have htailDen_ne : tailDen ≠ 0 := ne_of_gt htailDen_pos
  ext j
  have hsum_split :
      (∑ t : Fin k, y t j) = y 0 j + Finset.sum tail (fun t ↦ y t j) := by
    simpa [tail] using finSum_eq_head_add_tail (f := fun t : Fin k ↦ y t j)
  have hcoord :
      (((k : ℕ) : ℝ) * x j) = y 0 j + Finset.sum tail (fun t ↦ y t j) := by
    -- Split the cleared-denominator identity into the head summand and the remaining tail terms.
    have hcoord' := congrArg (fun f : Fin n → ℝ ↦ f j) hsum
    calc
      (((k : ℕ) : ℝ) * x j) = ∑ t : Fin k, y t j := by
        simpa [Pi.smul_apply] using hcoord'
      _ = y 0 j + Finset.sum tail (fun t ↦ y t j) := hsum_split
  have hx_as_div :
      x j = (y 0 j + Finset.sum tail (fun t ↦ y t j)) / (((k : ℕ) : ℝ)) := by
    -- Divide the cleared-denominator identity by `k`.
    refine (eq_div_iff hkReal_ne).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcoord
  have hcoord_repr :
      x j =
        (1 / (((k : ℕ) : ℝ))) * y 0 j +
          (((((k : ℕ) - 1 : ℕ) : ℝ) / (((k : ℕ) : ℝ))) *
            (Finset.sum tail (fun t ↦ y t j) / tailDen)) := by
    calc
      x j = (y 0 j + Finset.sum tail (fun t ↦ y t j)) / (((k : ℕ) : ℝ)) := hx_as_div
      _ =
          (1 / (((k : ℕ) : ℝ))) * y 0 j +
            (((((k : ℕ) - 1 : ℕ) : ℝ) / (((k : ℕ) : ℝ))) *
              (Finset.sum tail (fun t ↦ y t j) / tailDen)) := by
            field_simp [hkReal_ne, htailDen_ne]
            ring
  simpa [tail, tailDen, Pi.smul_apply] using hcoord_repr

/-- Once an extreme face of the nonnegative rational polyhedron contains
a rational point, the integer decomposition property produces an integral point on that same face.
Clear denominators and use extremality on the first summand and the average of the rest. -/
private lemma exists_integer_point_of_ratPoint_in_extremeFace
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Set (Fin n → ℝ)} {x : Fin n → ℝ} {v : Fin n → ℚ}
    (hF : IsExtreme ℝ (nonnegativeRationalPolyhedron A b) F)
    (hxF : x ∈ F)
    (hv : x = fun j ↦ (v j : ℝ))
    (hIDP : HasIntegerDecompositionProperty (nonnegativeRationalPolyhedron A b)) :
    ∃ y ∈ F, y ∈ integerVectors n := by
  rcases exists_nat_int_multiple_of_ratVector v with ⟨k, hk_pos, z, hz⟩
  let kp : ℕ+ := ⟨k, hk_pos⟩
  let zR : Fin n → ℝ := fun j ↦ (z j : ℝ)
  have hxP : x ∈ nonnegativeRationalPolyhedron A b := hF.subset hxF
  have hkR_ne : (k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hk_pos
  have hz_smul : zR = (k : ℝ) • x := by
    -- Clearing denominators turns `x` into the integral point `zR = k • x`.
    funext j
    simpa [zR, hv, Pi.smul_apply] using congrFun hz j
  have hz_mem_scaled :
      zR ∈ (((k : ℕ) : ℝ) • nonnegativeRationalPolyhedron A b) ∩
        Set.range (fun w : Fin n → ℤ ↦ fun j ↦ (w j : ℝ)) := by
    refine ⟨⟨x, hxP, hz_smul.symm⟩, ⟨z, rfl⟩⟩
  rcases hIDP.decompose kp (x := zR) (by simpa [kp] using hz_mem_scaled) with ⟨y, hy, hsum⟩
  have hyP :
      ∀ t : Fin kp, y t ∈ nonnegativeRationalPolyhedron A b := fun t ↦ (hy t).1
  have hyInt : ∀ t : Fin kp, y t ∈ integerVectors n := by
    intro t
    -- The local `integerPoints` in `HasIntegerDecompositionProperty` is exactly `integerVectors n`.
    obtain ⟨v, hv⟩ := (hy t).2
    exact mem_integerVectors_iff.mpr ⟨v, hv.symm⟩
  by_cases hk_one : k = 1
  · -- When the cleared denominator is `1`, the unique IDP summand is exactly `x`.
    refine ⟨y 0, ?_, hyInt 0⟩
    have hzR_eq_y0 : zR = y 0 := by
      -- Evaluate the decomposition identity coordinatewise; on `Fin 1` the sum has one term.
      have hsub : Subsingleton (Fin kp) := by
        apply Fintype.card_le_one_iff_subsingleton.mp
        simpa [kp, hk_one]
      have huniv : (Finset.univ : Finset (Fin kp)) = {0} := by
        ext t
        simp [hsub.elim t 0]
      ext j
      have hcoord := congrArg (fun f : Fin n → ℝ ↦ f j) hsum
      have hsum_single : (∑ t : Fin kp, y t j) = y 0 j := by
        rw [show (Finset.univ : Finset (Fin kp)) = {0} from huniv]
        simp
      exact hcoord.trans hsum_single
    have hzR_eq_x : zR = x := by
      simpa [hk_one] using hz_smul
    have hy0_eq_x : y 0 = x := hzR_eq_y0.symm.trans hzR_eq_x
    simpa [hy0_eq_x] using hxF
  · have hk_gt_one : 1 < k := by
      exact lt_of_le_of_ne (Nat.succ_le_of_lt hk_pos) (by
        intro hk_eq
        exact hk_one hk_eq.symm)
    let tailAvg : Fin n → ℝ :=
      fun j ↦
        (Finset.sum (Finset.univ.erase (0 : Fin kp)) fun t ↦ y t j) / (((k - 1 : ℕ) : ℝ))
    have htailP : tailAvg ∈ nonnegativeRationalPolyhedron A b := by
      -- Average the tail summands inside the ambient convex polyhedron.
      simpa [kp, tailAvg] using
        tailAverage_mem_nonnegativeRationalPolyhedron
          (A := A) (b := b) (k := kp) hk_gt_one hyP
    have hcomb : x = (1 / (k : ℝ)) • y 0 + ((((k - 1 : ℕ) : ℝ) / (k : ℝ))) • tailAvg := by
      -- Rewrite the cleared-denominator identity as a strict convex combination of one summand
      -- and the average of the remaining summands.
      simpa [kp, tailAvg] using
        eq_head_add_tailAverage_of_smul_eq_sum
          (k := kp)
          hk_gt_one
          (x := x)
          (y := y)
          (hz_smul.symm.trans hsum)
    by_cases hy0_tail : y 0 = tailAvg
    · refine ⟨y 0, ?_, hyInt 0⟩
      have hx_eq_y0 : x = y 0 := by
        ext j
        have hcoord :
            x j =
              (1 / (k : ℝ)) * y 0 j +
                ((((k - 1 : ℕ) : ℝ) / (k : ℝ))) * y 0 j := by
          simpa [Pi.smul_apply, hy0_tail, mul_comm, mul_left_comm, mul_assoc] using
            congrArg (fun f : Fin n → ℝ ↦ f j) hcomb
        have hcoeff :
            (1 / (k : ℝ)) + ((((k - 1 : ℕ) : ℝ) / (k : ℝ))) = 1 := by
          have hk_one_add : (1 : ℝ) + (((k - 1 : ℕ) : ℝ)) = (k : ℝ) := by
            have hk_one_add_nat : 1 + (k - 1) = k := by
              omega
            exact_mod_cast hk_one_add_nat
          field_simp [hkR_ne]
          exact hk_one_add
        calc
          x j = ((1 / (k : ℝ)) + ((((k - 1 : ℕ) : ℝ) / (k : ℝ)))) * y 0 j := by
            nlinarith [hcoord]
          _ = y 0 j := by rw [hcoeff, one_mul]
      simpa [hx_eq_y0] using hxF
    · have hseg : x ∈ openSegment ℝ (y 0) tailAvg := by
        -- The coefficients are strictly between the endpoints because `k > 1`.
        have hk_sub_pos : 0 < k - 1 := Nat.sub_pos_of_lt hk_gt_one
        have hk_one_add_nat : 1 + (k - 1) = k := by
          omega
        have hk_one_add : (1 : ℝ) + (((k - 1 : ℕ) : ℝ)) = (k : ℝ) := by
          exact_mod_cast hk_one_add_nat
        refine (mem_openSegment_iff_div).2 ?_
        refine ⟨(1 : ℝ), (((k - 1 : ℕ) : ℝ)), zero_lt_one, by exact_mod_cast hk_sub_pos, ?_⟩
        simpa [hk_one_add] using hcomb.symm
      refine ⟨y 0, ?_, hyInt 0⟩
      exact hF.left_mem_of_mem_openSegment (hyP 0) htailP hxF hseg

/-- Every nonempty exposed face of `primal_feasible_region M d` has the same
lineality space as the ambient polyhedron. -/
private lemma linealitySpace_eq_of_exposedFace_feasibleRegion
    {p q : ℕ}
    {M : Matrix (Fin p) (Fin q) ℝ}
    {d : Fin p → ℝ}
    {F : Set (Fin q → ℝ)}
    (hF : IsExposed ℝ (primal_feasible_region M d) F)
    (hF_nonempty : F.Nonempty) :
    linealitySpace ℝ F = linealitySpace ℝ (primal_feasible_region M d) := by
  exact linealitySpace_eq_of_nonempty_face (is_polyhedron_iff.mpr ⟨p, M, d, rfl⟩)
    hF hF_nonempty

/-- Every nonempty exposed face of the nonnegative rational polyhedron
contains an integral point when the ambient polyhedron has the integer decomposition property. -/
theorem exists_integer_point_of_exposedFace_of_idp
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Set (Fin n → ℝ)}
    (hF : IsExposed ℝ (nonnegativeRationalPolyhedron A b) F)
    (hF_nonempty : F.Nonempty)
    (hIDP : HasIntegerDecompositionProperty (nonnegativeRationalPolyhedron A b)) :
    ∃ x ∈ F, x ∈ integerVectors n := by
  obtain ⟨p, Aaug, baug, hP⟩ :=
    is_rational_polyhedron_iff.mp (nonnegativeRationalPolyhedron_isRational A b)
  let M : Matrix (Fin p) (Fin n) ℝ := Aaug.map (Rat.castHom ℝ)
  let rhs : Fin p → ℝ := fun i ↦ (baug i : ℝ)
  have hP_real : nonnegativeRationalPolyhedron A b = primal_feasible_region M rhs := hP
  have hF_exposed' : IsExposed ℝ (primal_feasible_region M rhs) F := by
    rw [← hP_real]
    exact hF
  obtain ⟨c, δ, -, hF_eqface⟩ := hF_exposed'.exists_eq_face_set_of_nonempty hF_nonempty
  have hF_polyhedron : is_polyhedron F := by
    rw [hF_eqface]
    exact MatrixPolyhedron.isPolyhedron_faceSet M rhs c δ
  have hF_lineality : linealitySpace ℝ F = ({0} : Set (Fin n → ℝ)) := by
    have hlineality :
        linealitySpace ℝ F = linealitySpace ℝ (primal_feasible_region M rhs) :=
      linealitySpace_eq_of_exposedFace_feasibleRegion hF_exposed' hF_nonempty
    have hambient_zero : linealitySpace ℝ (primal_feasible_region M rhs) = ({0} : Set (Fin n → ℝ)) := by
      ext r
      constructor
      · intro hr
        obtain ⟨x0, hx0F⟩ := hF_nonempty
        have hx0P : x0 ∈ nonnegativeRationalPolyhedron A b := hF.subset hx0F
        have hrP : r ∈ linealitySpace ℝ (nonnegativeRationalPolyhedron A b) := by
          rwa [hP_real]
        simp [lineality_eq_zero_of_nonnegativeRational
          (A := A) (b := b) hrP hx0P]
      · intro hr
        rcases Set.mem_singleton_iff.mp hr with rfl
        exact zero_mem_linealitySpace
    exact hlineality.trans hambient_zero
  have hF_extreme_nonempty : (F.extremePoints ℝ).Nonempty := by
    exact
      (polyhedron_extremePoints_nonempty_iff_linealitySpace_eq_zero
        hF_polyhedron hF_nonempty).2 hF_lineality
  rcases hF_extreme_nonempty with ⟨x, hx_extreme_F⟩
  have hx_extreme_P :
      x ∈ (nonnegativeRationalPolyhedron A b).extremePoints ℝ := by
    exact hF.isExtreme.extremePoints_subset_extremePoints hx_extreme_F
  obtain ⟨π, hπ⟩ := rational_vertices_have_polynomially_bounded_encoding_size
  let L : ℕ :=
    (∑ i : Fin p, ∑ j : Fin n, EncodingSize.rational (Aaug i j)) +
      ∑ i : Fin p, EncodingSize.rational (baug i)
  have hAenc : ∀ i j, EncodingSize.rational (Aaug i j) ≤ L := by
    intro i j
    have hij :
        EncodingSize.rational (Aaug i j) ≤
          ∑ j' : Fin n, EncodingSize.rational (Aaug i j') := by
      simpa using
        (Finset.single_le_sum
          (fun j' _ ↦ Nat.zero_le (EncodingSize.rational (Aaug i j')))
          (by simp : j ∈ (Finset.univ : Finset (Fin n))))
    have hii :
        (∑ j' : Fin n, EncodingSize.rational (Aaug i j')) ≤
          ∑ i' : Fin p, ∑ j' : Fin n, EncodingSize.rational (Aaug i' j') := by
      simpa using
        (Finset.single_le_sum
          (fun i' _ ↦ Nat.zero_le (∑ j' : Fin n, EncodingSize.rational (Aaug i' j')))
          (by simp : i ∈ (Finset.univ : Finset (Fin p))))
    calc
      EncodingSize.rational (Aaug i j) ≤
          ∑ j' : Fin n, EncodingSize.rational (Aaug i j') := hij
      _ ≤ ∑ i' : Fin p, ∑ j' : Fin n, EncodingSize.rational (Aaug i' j') := hii
      _ ≤ L := by
          exact Nat.le_add_right _ _
  have hbenc : ∀ i, EncodingSize.rational (baug i) ≤ L := by
    intro i
    have hi :
        EncodingSize.rational (baug i) ≤
          ∑ i' : Fin p, EncodingSize.rational (baug i') := by
      simpa using
        (Finset.single_le_sum
          (fun i' _ ↦ Nat.zero_le (EncodingSize.rational (baug i')))
          (by simp : i ∈ (Finset.univ : Finset (Fin p))))
    calc
      EncodingSize.rational (baug i) ≤
          ∑ i' : Fin p, EncodingSize.rational (baug i') := hi
      _ ≤ L := by
          simpa [L, add_comm, add_left_comm, add_assoc] using
            (Nat.le_add_left
              (∑ i' : Fin p, ∑ j : Fin n, EncodingSize.rational (Aaug i' j))
              (∑ i' : Fin p, EncodingSize.rational (baug i')))
  rcases
      hπ Aaug baug L hAenc hbenc x
        (by
          rwa [← hP]) with
    ⟨v, hv, _⟩
  have hxF : x ∈ F := extremePoints_subset hx_extreme_F
  exact
    exists_integer_point_of_ratPoint_in_extremeFace
      hF.isExtreme hxF (by simpa using hv) hIDP

/-- If `P = {x ∈ ℝ^n_+ | A x ≤ b}` has the integer decomposition property,
then `P` is an integral polyhedron. -/
theorem nonnegativeRationalPolyhedron_isIntegral_of_idp
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hIDP : HasIntegerDecompositionProperty (nonnegativeRationalPolyhedron A b)) :
    is_integral (nonnegativeRationalPolyhedron A b) := by
  refine
    (rational_polyhedron_is_integral_iff_maxima_attained_by_integral_points
      (P := nonnegativeRationalPolyhedron A b)
      (hP := nonnegativeRationalPolyhedron_isRational A b)).2 ?_
  intro c z hGreatest
  rcases hGreatest.1 with ⟨x0, hx0P, hx0Obj⟩
  let F : Set (Fin n → ℝ) := face_set (nonnegativeRationalPolyhedron A b) c z
  have hvalid : is_valid_inequality (nonnegativeRationalPolyhedron A b) c z := by
    apply is_valid_inequality_iff.mpr
    intro y hyP
    exact hGreatest.2 ⟨y, hyP, rfl⟩
  have hF_exposed : IsExposed ℝ (nonnegativeRationalPolyhedron A b) F := by
    simpa [F] using isExposed_face_set_of_valid_inequality hvalid
  have hF_nonempty : F.Nonempty := by
    refine ⟨x0, ?_⟩
    simpa [F] using (mem_face_set_iff).2 ⟨hx0P, hx0Obj⟩
  rcases
      exists_integer_point_of_exposedFace_of_idp
        (A := A) (b := b) hF_exposed hF_nonempty hIDP with
    ⟨x, hxF, hxInt⟩
  have hxF' := mem_face_set_iff.mp hxF
  exact ⟨x, ⟨hxF'.1, hxInt⟩, hxF'.2⟩

/-- For totally unimodular `A` and integral `b`, every integral point in the `k`-fold
dilate of the nonnegative feasible region is the sum of `k` integral feasible points.
The induction extracts one summand from a nonempty integral interval polyhedron. -/
private lemma exists_idp_summands_of_totallyUnimodular
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    {k : ℕ+}
    {x : Fin n → ℝ}
    (hx : x ∈ (((k : ℕ) : ℝ) • nonnegative_matrix_polyhedron A b) ∩ integerVectors n)
    (hA : A.IsTotallyUnimodular) :
    ∃ y : Fin k → Fin n → ℝ,
      (∀ t : Fin k, y t ∈ nonnegative_matrix_polyhedron A b ∩ integerVectors n) ∧
      x = fun j ↦ ∑ t : Fin k, y t j := by
  classical
  cases' k with k hk
  have exists_integer_point_of_nonempty_integral_set :
      ∀ {Q : Set (Fin n → ℝ)},
        is_integral Q → Q.Nonempty → ∃ y ∈ Q, y ∈ integerVectors n := by
    intro Q hQ hQ_nonempty
    rw [is_integral_iff] at hQ
    have hHull_nonempty :
        (convexHull ℝ (Q ∩ Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z))).Nonempty := by
      rw [← hQ]
      exact hQ_nonempty
    rcases convexHull_nonempty_iff.mp hHull_nonempty with ⟨y, hyQ, hyInt⟩
    obtain ⟨v, hv⟩ := hyInt
    exact ⟨y, hyQ, mem_integerVectors_iff.mpr ⟨v, hv.symm⟩⟩
  have hdecomp :
      ∀ t : ℕ, ∀ x ∈ ((((t + 1 : ℕ) : ℝ)) • nonnegative_matrix_polyhedron A b ∩ integerVectors n),
        ∃ y : Fin (t + 1) → Fin n → ℝ,
          (∀ s : Fin (t + 1), y s ∈ nonnegative_matrix_polyhedron A b ∩ integerVectors n) ∧
          x = fun j ↦ ∑ s : Fin (t + 1), y s j := by
    intro t
    induction t with
    | zero =>
        intro x hx
        have hxP : x ∈ nonnegative_matrix_polyhedron A b := by
          simpa [one_smul] using hx.1
        refine ⟨fun _ ↦ x, ?_, ?_⟩
        · intro s
          simpa using ⟨hxP, hx.2⟩
        · ext j
          simp
    | succ t ih =>
        intro x hx
        let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
        rcases hx with ⟨⟨xP, hxP, hxEq⟩, hxInt⟩
        rcases mem_integerVectors_iff.mp hxInt with ⟨xz, hxz⟩
        let c : Fin m → ℤ := fun i ↦ (A *ᵥ xz) i - (((t + 1 : ℕ) : ℤ) * b i)
        let Q : Set (Fin n → ℝ) := integer_interval_matrix_polyhedron A c b (fun _ ↦ 0) xz
        have hAxz :
            AReal *ᵥ x = fun i ↦ ((A *ᵥ xz) i : ℝ) := by
          ext i
          rw [hxz]
          simpa [AReal] using (RingHom.map_mulVec (Int.castRingHom ℝ) A xz i).symm
        have hxP_memQ : xP ∈ Q := by
          change xP ∈ integer_interval_matrix_polyhedron A c b (fun _ ↦ 0) xz
          rw [mem_integer_interval_matrix_polyhedron_iff]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i
            have hxPi : (AReal *ᵥ xP) i ≤ (b i : ℝ) :=
              (mem_nonnegative_matrix_polyhedron_iff.mp hxP).1 i
            have hxAx_i : (AReal *ᵥ x) i = ((t + 1 + 1 : ℝ) * (AReal *ᵥ xP) i) := by
              rw [← hxEq]
              simpa [AReal, Matrix.mulVec_smul, Pi.smul_apply]
            have hAxz_i : (AReal *ᵥ x) i = ((A *ᵥ xz) i : ℝ) := by
              simpa using congrArg (fun f : Fin m → ℝ ↦ f i) hAxz
            have hc_i :
                (c i : ℝ) = ((A *ᵥ xz) i : ℝ) - ((t + 1 : ℝ) * (b i : ℝ)) := by
              simp [c, Int.cast_sub, Int.cast_mul, mul_comm, mul_left_comm, mul_assoc]
            change (c i : ℝ) ≤ (AReal *ᵥ xP) i
            rw [hc_i]
            nlinarith
          · intro i
            exact (mem_nonnegative_matrix_polyhedron_iff.mp hxP).1 i
          · intro j
            simpa using (mem_nonnegative_matrix_polyhedron_iff.mp hxP).2 j
          · intro j
            have hxP_nonneg : 0 ≤ xP j := (mem_nonnegative_matrix_polyhedron_iff.mp hxP).2 j
            have hxEqj : x j = ((t + 1 + 1 : ℝ) * xP j) := by
              simpa [Pi.smul_apply, mul_comm] using congrArg (fun f : Fin n → ℝ ↦ f j) hxEq.symm
            have hxzj : x j = (xz j : ℝ) := by
              simpa using congrArg (fun f : Fin n → ℝ ↦ f j) hxz
            nlinarith
        have hQ_integral : is_integral Q := by
          exact
            ((integer_interval_matrix_polyhedron_integral_iff_totally_unimodular A).2 hA)
              c b (fun _ ↦ 0) xz
        rcases
            exists_integer_point_of_nonempty_integral_set
              hQ_integral ⟨xP, hxP_memQ⟩ with
          ⟨y, hyQ, hyInt⟩
        rcases
            (mem_integer_interval_matrix_polyhedron_iff A c b (fun _ ↦ 0) xz y).mp hyQ with
          ⟨hyLower, hyUpper, hyBoxLower, hyBoxUpper⟩
        have hyP : y ∈ nonnegative_matrix_polyhedron A b := by
          rw [mem_nonnegative_matrix_polyhedron_iff]
          refine ⟨?_, ?_⟩
          · intro i
            simpa [Matrix.mulVec, dotProduct] using hyUpper i
          · intro j
            simpa using hyBoxLower j
        rcases mem_integerVectors_iff.mp hyInt with ⟨yz, hyz⟩
        let zTail : Fin n → ℝ := (1 / ((t + 1 : ℕ) : ℝ)) • (x - y)
        have hzTail_mem : zTail ∈ nonnegative_matrix_polyhedron A b := by
          change AReal *ᵥ zTail ≤ (fun i ↦ (b i : ℝ)) ∧ 0 ≤ zTail
          refine ⟨?_, ?_⟩
          · intro i
            have hyLower_i :
                (((A *ᵥ xz) i : ℝ) - ((t + 1 : ℝ) * (b i : ℝ))) ≤ (AReal *ᵥ y) i := by
              simpa [c, AReal, Int.cast_sub, Int.cast_mul, mul_comm, mul_left_comm, mul_assoc]
                using hyLower i
            have hAx_i : (AReal *ᵥ x) i = ((A *ᵥ xz) i : ℝ) := by
              simpa using congrArg (fun f : Fin m → ℝ ↦ f i) hAxz
            have hsub_i : (AReal *ᵥ (x - y)) i = (AReal *ᵥ x) i - (AReal *ᵥ y) i := by
              simpa using congrArg (fun f : Fin m → ℝ ↦ f i) (Matrix.mulVec_sub AReal x y)
            have hdiff_i : (AReal *ᵥ (x - y)) i ≤ ((t + 1 : ℝ) * (b i : ℝ)) := by
              nlinarith
            have hden_pos : 0 < ((t + 1 : ℕ) : ℝ) := by
              positivity
            have hdiv_i : ((AReal *ᵥ (x - y)) i) / ((t + 1 : ℝ)) ≤ (b i : ℝ) := by
              have hdiv :
                  ((AReal *ᵥ (x - y)) i) / ((t + 1 : ℝ)) ≤
                    (((t + 1 : ℕ) : ℝ) * (b i : ℝ)) / (((t + 1 : ℕ) : ℝ)) := by
                simpa using div_le_div_of_nonneg_right hdiff_i hden_pos.le
              calc
                ((AReal *ᵥ (x - y)) i) / ((t + 1 : ℝ)) ≤
                    (((t + 1 : ℝ) * (b i : ℝ)) / ((t + 1 : ℝ))) := by
                      simpa [Nat.cast_add] using hdiv
                _ = (b i : ℝ) := by
                    field_simp [hden_pos.ne']
            have hzTail_i :
                (AReal *ᵥ zTail) i = ((AReal *ᵥ (x - y)) i) / ((t + 1 : ℝ)) := by
              simpa [zTail, AReal, Matrix.mulVec_smul, Pi.smul_apply, div_eq_mul_inv,
                mul_comm, mul_left_comm, mul_assoc]
                using congrArg (fun f : Fin m → ℝ ↦ f i) (Matrix.mulVec_smul AReal (1 / ((t + 1 : ℕ) : ℝ)) (x - y))
            rw [hzTail_i]
            exact hdiv_i
          · intro j
            have hxzj : x j = (xz j : ℝ) := by
              simpa using congrArg (fun f : Fin n → ℝ ↦ f j) hxz
            have hdiff_nonneg : 0 ≤ (x - y) j := by
              have hyj : y j ≤ (xz j : ℝ) := by
                simpa using hyBoxUpper j
              rw [Pi.sub_apply, hxzj]
              exact sub_nonneg.mpr hyj
            simp [zTail, Pi.smul_apply]
            exact mul_nonneg (by positivity) hdiff_nonneg
        have htail_scaled : x - y ∈ ((((t + 1 : ℕ) : ℝ)) • nonnegative_matrix_polyhedron A b) := by
          refine Set.mem_smul_set.2 ?_
          refine ⟨zTail, hzTail_mem, ?_⟩
          ext j
          have hden_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          simp [zTail, Pi.smul_apply, Pi.sub_apply]
          field_simp [hden_ne]
        have htail_int : x - y ∈ integerVectors n := by
          refine (mem_integerVectors_iff).2 ?_
          refine ⟨fun j ↦ xz j - yz j, ?_⟩
          ext j
          have hxj : x j = (xz j : ℝ) := by
            simpa using congrArg (fun f : Fin n → ℝ ↦ f j) hxz
          have hyj : y j = (yz j : ℝ) := by
            simpa using congrArg (fun f : Fin n → ℝ ↦ f j) hyz
          simp [hxj, hyj, sub_eq_add_neg]
        rcases ih (x - y) ⟨htail_scaled, htail_int⟩ with ⟨z, hz, hsum⟩
        refine ⟨Fin.cases y z, ?_, ?_⟩
        · intro s
          cases s using Fin.cases with
          | zero =>
              simpa using ⟨hyP, hyInt⟩
          | succ s =>
              simpa using hz s
        · ext j
          calc
            x j = y j + (x - y) j := by
              rw [Pi.sub_apply]
              ring
            _ = y j + ∑ s : Fin (t + 1), z s j := by rw [hsum]
            _ = ∑ s : Fin (t + 2), Fin.cases y z s j := by
                simpa [Fin.sum_univ_succ]
  let t : ℕ := k - 1
  have hk_eq : t + 1 = (k : ℕ) := by
    dsimp [t]
    exact Nat.succ_pred_eq_of_pos hk
  have hx' : x ∈ ((((t + 1 : ℕ) : ℝ)) • nonnegative_matrix_polyhedron A b ∩ integerVectors n) := by
    simpa [hk_eq] using hx
  exact
    Eq.ndrec
      (motive := fun k' ↦
        ∃ y : Fin k' → Fin n → ℝ,
          (∀ s : Fin k', y s ∈ nonnegative_matrix_polyhedron A b ∩ integerVectors n) ∧
          x = fun j ↦ ∑ s : Fin k', y s j)
      (hdecomp t x hx')
      hk_eq

/-- If `A` is totally unimodular and `b` is integral, then
`P = {x ∈ ℝ^n_+ | A x ≤ b}` has the integer decomposition property. -/
theorem nonnegativePolyhedron_idp_of_totallyUnimodular
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (hA : A.IsTotallyUnimodular) :
    HasIntegerDecompositionProperty (nonnegative_matrix_polyhedron A b) := by
  intro k x hx
  have hxInt : x ∈ integerVectors n := (mem_integerVectors_iff).2 <| by
    obtain ⟨z, hz⟩ := hx.2
    exact ⟨z, hz.symm⟩
  obtain ⟨y, hy, hsum⟩ := exists_idp_summands_of_totallyUnimodular A b ⟨hx.1, hxInt⟩ hA
  refine ⟨y, fun t ↦ ⟨(hy t).1, ?_⟩, hsum⟩
  obtain ⟨z, hz⟩ := mem_integerVectors_iff.mp (hy t).2
  exact ⟨z, hz.symm⟩

end ReasLib.Optimization.IntegerProgramming
