/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Optimization.IntegerProgramming.RectangleCover
import all ReasLib.Optimization.IntegerProgramming.RectangleCover

/-!
# Trace bounds for rectangles and outer products

For a real matrix `W`, the trace pairing with a binary rectangle indicator
sums the entries of `W` over that rectangle. The maximum is attained. An
outer product with both factors in the unit box can be rounded one factor at
a time to a rectangle indicator without decreasing the pairing. Scaling the
factors gives a trace bound for arbitrary nonnegative outer products in terms
of their sup norms.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.10.3.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-- A matrix is a unit-box outer product if it has the form `Matrix.vecMulVec x y` with
both factors taking values in `[0, 1]`. A zero factor is allowed. -/
@[expose] def IsUnitBoxRankOne
    {m n : ℕ}
    (R : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ x : Fin m → ℝ,
    ∃ y : Fin n → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      R = Matrix.vecMulVec x y

/-- The supremum of the trace pairings of `W` with all `0/1` rectangle indicators
`rectangle_indicator I J`. An empty row or column set gives the zero rectangle. -/
@[expose] noncomputable def rectangleTraceMax
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup
    {x |
      ∃ I : Set (Fin m),
        ∃ J : Set (Fin n),
          Matrix.trace (W * (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ)ᵀ) = x}

/-- The supremum of the trace pairings of `W` with outer products of factors in the
unit box. The admissible outer products include the zero matrix. -/
@[expose] noncomputable def rectangleTraceRelaxedMax
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup
    {x |
      ∃ R : Matrix (Fin m) (Fin n) ℝ,
        IsUnitBoxRankOne R ∧
          Matrix.trace (W * Rᵀ) = x}

/-- The rectangle trace maximum is attained and bounds the trace pairing of `W` with
every rectangle indicator, including the zero rectangle. -/
theorem isGreatest_rectangleTraceMax
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) :
    IsGreatest
      {x |
        ∃ I : Set (Fin m),
          ∃ J : Set (Fin n),
            Matrix.trace (W * (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ)ᵀ) = x}
      (rectangleTraceMax W) := by
  classical
  let rectangleValue : Set (Fin m) × Set (Fin n) → ℝ :=
    fun IJ ↦ Matrix.trace (W * (rectangle_indicator IJ.1 IJ.2 : Matrix (Fin m) (Fin n) ℝ)ᵀ)
  have hset :
      {x |
        ∃ I : Set (Fin m),
          ∃ J : Set (Fin n),
            Matrix.trace (W * (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ)ᵀ) = x} =
        Set.range rectangleValue := by
    ext x
    constructor
    · rintro ⟨I, J, hIJ⟩
      exact ⟨⟨I, J⟩, by simpa [rectangleValue] using hIJ⟩
    · rintro ⟨⟨I, J⟩, hIJ⟩
      exact ⟨I, J, by simpa [rectangleValue] using hIJ⟩
  obtain ⟨IJmax, hmax⟩ := Finite.exists_max rectangleValue
  have hgreatestRange : IsGreatest (Set.range rectangleValue) (rectangleValue IJmax) := by
    refine ⟨⟨IJmax, rfl⟩, ?_⟩
    rintro _ ⟨IJ, rfl⟩
    exact hmax IJ
  have hvalue :
      rectangleValue IJmax = rectangleTraceMax W := by
    simpa [rectangleTraceMax, hset] using hgreatestRange.csSup_eq.symm
  rcases IJmax with ⟨Imax, Jmax⟩
  refine ⟨?_, ?_⟩
  · exact ⟨Imax, Jmax, by simpa [rectangleValue] using hvalue⟩
  · rintro x ⟨I, J, rfl⟩
    calc
      Matrix.trace (W * (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ)ᵀ)
          ≤ rectangleValue (Imax, Jmax) := hmax (I, J)
      _ = rectangleTraceMax W := by simpa [rectangleValue] using hvalue

/-- Any greatest trace pairing of `W` with a rectangle indicator equals
`rectangleTraceMax W`. -/
theorem rectangleTraceMax_eq_of_isGreatest
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    {alpha : ℝ}
    (halpha :
      IsGreatest
        {x |
          ∃ I : Set (Fin m),
            ∃ J : Set (Fin n),
              Matrix.trace (W * (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ)ᵀ) = x}
        alpha) :
    rectangleTraceMax W = alpha := by
  -- Both sides are the supremum of the same finite set of rectangle trace values.
  simpa [rectangleTraceMax] using halpha.csSup_eq

/-- The trace pairing of `W` with the outer product of `x` and `y` is the dot product
of `W *ᵥ y` with `x`. -/
lemma trace_mul_vecMulVec_transpose_eq_dotProduct_mulVec
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ)
    (y : Fin n → ℝ) :
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) = (W *ᵥ y) ⬝ᵥ x := by
  -- Move the transpose inside the outer product and collapse the trace of the resulting
  -- rank-one matrix.
  rw [Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]

/-- The trace pairing of `W` with the outer product of `x` and `y` is the dot product
of `y` with `x ᵥ* W`. -/
lemma trace_mul_vecMulVec_transpose_eq_dotProduct_vecMul
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ)
    (y : Fin n → ℝ) :
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) = y ⬝ᵥ (x ᵥ* W) := by
  -- Cyclically permute the trace to make the expression linear in `y`.
  rw [Matrix.trace_mul_comm, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec]

end Matrix

/-- A linear form with coefficients `c` on the unit box is bounded above by its value
at the vector whose coordinates are `1` for nonnegative coefficients and `0` otherwise. -/
lemma dotProduct_le_dotProduct_signRound
    {k : ℕ}
    (c x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    c ⬝ᵥ x ≤ c ⬝ᵥ (fun i ↦ @ite ℝ (0 ≤ c i) (Classical.propDecidable _) 1 0) := by
  -- Compare the two dot products entrywise and sum the coordinatewise inequalities.
  unfold dotProduct
  refine Finset.sum_le_sum ?_
  intro i hi
  by_cases hci : 0 ≤ c i
  · have hxi : x i ≤ 1 := (hx i).2
    simp [hci]
    nlinarith
  · have hci' : c i < 0 := lt_of_not_ge hci
    have hx0 : 0 ≤ x i := (hx i).1
    simp [hci]
    nlinarith

namespace Matrix

/-- The outer product of the binary indicators of `I` and `J` is the rectangle
indicator of `I × J`. -/
lemma vecMulVec_indicator_eq_rectangle_indicator
    {m n : ℕ}
    (I : Set (Fin m))
    (J : Set (Fin n)) :
    Matrix.vecMulVec
        (fun i ↦ @ite ℝ (i ∈ I) (Classical.propDecidable _) 1 0)
        (fun j ↦ @ite ℝ (j ∈ J) (Classical.propDecidable _) 1 0) =
      (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ) := by
  -- Both matrices are the same `0/1` indicator of `I × J`.
  ext i j
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;>
    simp [Matrix.vecMulVec, rectangle_indicator, hi, hj]

/-- The trace pairings of `W` with unit-box outer products are bounded above by
the sum of the absolute values of the entries of `W`. -/
lemma bddAbove_rectangleTraceRelaxedValues
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    :
    BddAbove
      {z |
        ∃ R : Matrix (Fin m) (Fin n) ℝ,
          IsUnitBoxRankOne R ∧ Matrix.trace (W * Rᵀ) = z} := by
  refine ⟨∑ i, ∑ j, |W i j|, ?_⟩
  rintro z ⟨R, ⟨xR, yR, hxR, hyR, rfl⟩, rfl⟩
  calc
    Matrix.trace (W * (Matrix.vecMulVec xR yR)ᵀ)
        = (W *ᵥ yR) ⬝ᵥ xR := trace_mul_vecMulVec_transpose_eq_dotProduct_mulVec W xR yR
    _ = ∑ i, (∑ j, W i j * yR j) * xR i := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i, |∑ j, W i j * yR j| := by
      refine Finset.sum_le_sum ?_
      intro i hi
      by_cases hrow : 0 ≤ ∑ j, W i j * yR j
      · have hxi : xR i ≤ 1 := (hxR i).2
        rw [abs_of_nonneg hrow]
        nlinarith
      · have hxi0 : 0 ≤ xR i := (hxR i).1
        have hnonpos : (∑ j, W i j * yR j) * xR i ≤ 0 := by
          nlinarith [lt_of_not_ge hrow]
        exact hnonpos.trans (abs_nonneg _)
    _ ≤ ∑ i, ∑ j, |W i j| := by
      refine Finset.sum_le_sum ?_
      intro i hi
      refine le_trans (Finset.abs_sum_le_sum_abs (fun j ↦ W i j * yR j) Finset.univ) ?_
      refine Finset.sum_le_sum ?_
      intro j hj
      have hyj0 : 0 ≤ yR j := (hyR j).1
      have hyj1 : yR j ≤ 1 := (hyR j).2
      rw [abs_mul, abs_of_nonneg hyj0]
      nlinarith [abs_nonneg (W i j)]

/-- For fixed `x`, rounding the unit-box factor `y` to the binary sign pattern of
`x ᵥ* W` weakly increases the trace pairing. -/
lemma trace_vecMulVec_le_roundRight
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ}
    {y : Fin n → ℝ}
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1) :
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) ≤
      Matrix.trace
        (W *
          (Matrix.vecMulVec x (fun j ↦ @ite ℝ (0 ≤ (x ᵥ* W) j) (Classical.propDecidable _) 1 0))ᵀ) := by
  -- Rewrite the objective so the right factor appears linearly, then apply coordinate rounding.
  calc
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ)
        = (x ᵥ* W) ⬝ᵥ y := by
          rw [trace_mul_vecMulVec_transpose_eq_dotProduct_vecMul, dotProduct_comm]
    _ ≤
        (x ᵥ* W) ⬝ᵥ (fun j ↦ @ite ℝ (0 ≤ (x ᵥ* W) j) (Classical.propDecidable _) 1 0) :=
          dotProduct_le_dotProduct_signRound (x ᵥ* W) y hy
    _ =
        Matrix.trace
          (W * (Matrix.vecMulVec x
          (fun j ↦ @ite ℝ (0 ≤ (x ᵥ* W) j) (Classical.propDecidable _) 1 0))ᵀ) := by
          rw [trace_mul_vecMulVec_transpose_eq_dotProduct_vecMul, dotProduct_comm]

/-- For fixed `y`, rounding the unit-box factor `x` to the binary sign pattern of
`W *ᵥ y` weakly increases the trace pairing. -/
lemma trace_vecMulVec_le_roundLeft
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ}
    {y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) ≤
      Matrix.trace
        (W *
          (Matrix.vecMulVec
            (fun i ↦ @ite ℝ (0 ≤ (W *ᵥ y) i) (Classical.propDecidable _) 1 0) y)ᵀ) := by
  -- Rewrite the objective so the left factor appears linearly, then apply the same rounding step.
  calc
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ)
        = (W *ᵥ y) ⬝ᵥ x := trace_mul_vecMulVec_transpose_eq_dotProduct_mulVec W x y
    _ ≤
        (W *ᵥ y) ⬝ᵥ (fun i ↦ @ite ℝ (0 ≤ (W *ᵥ y) i) (Classical.propDecidable _) 1 0) :=
          dotProduct_le_dotProduct_signRound (W *ᵥ y) x hx
    _ =
        Matrix.trace
          (W * (Matrix.vecMulVec (fun i ↦ @ite ℝ (0 ≤ (W *ᵥ y) i) (Classical.propDecidable _) 1 0) y)ᵀ) := by
          rw [trace_mul_vecMulVec_transpose_eq_dotProduct_mulVec]

/-- The trace pairing of `W` with an outer product of two unit-box factors is at most
`rectangleTraceMax W`, by successive rounding of the two factors. -/
lemma trace_vecMulVec_le_rectangleTraceMax_of_unitBox
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ}
    {y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1) :
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) ≤ rectangleTraceMax W := by
  let J : Set (Fin n) := {j | 0 ≤ (x ᵥ* W) j}
  let y' : Fin n → ℝ := fun j ↦ @ite ℝ (j ∈ J) (Classical.propDecidable _) 1 0
  let I : Set (Fin m) := {i | 0 ≤ (W *ᵥ y') i}
  let x' : Fin m → ℝ := fun i ↦ @ite ℝ (i ∈ I) (Classical.propDecidable _) 1 0
  have hroundRight :
      Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) ≤
        Matrix.trace (W * (Matrix.vecMulVec x y')ᵀ) := by
    -- First round the right factor using the coefficients coming from `x ᵥ* W`.
    exact trace_vecMulVec_le_roundRight W (x := x) (y := y) hy
  have hroundLeft :
      Matrix.trace (W * (Matrix.vecMulVec x y')ᵀ) ≤
        Matrix.trace (W * (Matrix.vecMulVec x' y')ᵀ) := by
    -- Then round the left factor using the coefficients coming from `W *ᵥ y'`.
    exact trace_vecMulVec_le_roundLeft W (x := x) (y := y') hx
  have hindicator :
      Matrix.vecMulVec x' y' = (rectangle_indicator I J : Matrix (Fin m) (Fin n) ℝ) := by
    -- The two rounded `0/1` vectors define exactly the corresponding rectangle indicator.
    exact vecMulVec_indicator_eq_rectangle_indicator I J
  have hrectangle :
      Matrix.trace (W * (Matrix.vecMulVec x' y')ᵀ) ≤ rectangleTraceMax W := by
    -- The fully rounded witness is an actual rectangle, hence bounded by the rectangle maximum.
    rw [hindicator]
    exact (isGreatest_rectangleTraceMax W).2 ⟨I, J, rfl⟩
  calc
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ)
        ≤ Matrix.trace (W * (Matrix.vecMulVec x y')ᵀ) := hroundRight
    _ ≤ Matrix.trace (W * (Matrix.vecMulVec x' y')ᵀ) := hroundLeft
    _ ≤ rectangleTraceMax W := hrectangle

/-- The relaxed rectangle trace maximum is at most the discrete rectangle trace maximum,
since each unit-box outer product rounds to a rectangle without decreasing the pairing. -/
lemma rectangleTraceRelaxedMax_le_rectangleTraceMax
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) :
    rectangleTraceRelaxedMax W ≤ rectangleTraceMax W := by
  have hne :
      {z |
        ∃ R : Matrix (Fin m) (Fin n) ℝ,
          IsUnitBoxRankOne R ∧ Matrix.trace (W * Rᵀ) = z}.Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, ?_, by simp⟩
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · intro i
      simp
    · intro j
      simp
    · ext i j
      simp [Matrix.vecMulVec]
  -- Every relaxed witness rounds to a genuine rectangle without decreasing its value.
  refine csSup_le hne ?_
  intro z hz
  rcases hz with ⟨R, ⟨x, y, hx, hy, rfl⟩, rfl⟩
  exact trace_vecMulVec_le_rectangleTraceMax_of_unitBox W hx hy

/-- The relaxed rectangle trace maximum is nonnegative because the zero outer product
is admissible. -/
lemma rectangleTraceRelaxedMax_nonneg
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ rectangleTraceRelaxedMax W := by
  have hzero :
      (0 : ℝ) ∈
        {z |
          ∃ R : Matrix (Fin m) (Fin n) ℝ,
            IsUnitBoxRankOne R ∧ Matrix.trace (W * Rᵀ) = z} := by
    refine ⟨0, ?_, by simp⟩
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · intro i
      simp
    · intro j
      simp
    · ext i j
      simp [Matrix.vecMulVec]
  -- The relaxation contains the zero witness, so its supremum is at least zero.
  exact le_csSup (bddAbove_rectangleTraceRelaxedValues W) hzero

/-- The trace pairing of `W` with two unit-box factors is bounded above by the relaxed
rectangle trace maximum. -/
lemma trace_vecMulVec_le_rectangleTraceRelaxedMax_of_unitBox
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ}
    {y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1) :
    Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) ≤ rectangleTraceRelaxedMax W := by
  -- The current rank-one witness lies in the relaxation, so its value is below the supremum.
  exact le_csSup
    (bddAbove_rectangleTraceRelaxedValues W)
    ⟨Matrix.vecMulVec x y, ⟨x, y, hx, hy, rfl⟩, rfl⟩

/-- The trace pairing of `W` with an outer product of nonnegative factors is at most
the relaxed rectangle trace maximum times the product of their sup norms. -/
lemma trace_vecMulVec_le_rectangleTraceRelaxedMax_mul_norm_mul_norm
    {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin m → ℝ}
    {v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ j, 0 ≤ v j) :
    Matrix.trace (W * (Matrix.vecMulVec u v)ᵀ) ≤
      rectangleTraceRelaxedMax W * (‖u‖ * ‖v‖) := by
  by_cases hu0 : ‖u‖ = 0
  · have hu_eq_zero : u = 0 := norm_eq_zero.mp hu0
    subst u
    simp
  · by_cases hv0 : ‖v‖ = 0
    · have hv_eq_zero : v = 0 := norm_eq_zero.mp hv0
      subst v
      simp
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let x : Fin m → ℝ := fun i ↦ u i / ‖u‖
      let y : Fin n → ℝ := fun j ↦ v j / ‖v‖
      have hxbox : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
        intro i
        refine ⟨div_nonneg (hu i) hu_pos.le, ?_⟩
        have hui_norm : ‖u i‖ ≤ ‖u‖ := by
          exact norm_le_pi_norm u i
        have hui_le : u i ≤ ‖u‖ := by
          simpa [abs_of_nonneg (hu i)] using hui_norm
        change u i / ‖u‖ ≤ 1
        rw [div_eq_mul_inv]
        have h_inv_nonneg : 0 ≤ ‖u‖⁻¹ := inv_nonneg.mpr hu_pos.le
        have hmul : u i * ‖u‖⁻¹ ≤ ‖u‖ * ‖u‖⁻¹ :=
          mul_le_mul_of_nonneg_right hui_le h_inv_nonneg
        simpa [hu0, mul_assoc] using hmul
      have hybox : ∀ j, 0 ≤ y j ∧ y j ≤ 1 := by
        intro j
        refine ⟨div_nonneg (hv j) hv_pos.le, ?_⟩
        have hvj_norm : ‖v j‖ ≤ ‖v‖ := by
          exact norm_le_pi_norm v j
        have hvj_le : v j ≤ ‖v‖ := by
          simpa [abs_of_nonneg (hv j)] using hvj_norm
        change v j / ‖v‖ ≤ 1
        rw [div_eq_mul_inv]
        have h_inv_nonneg : 0 ≤ ‖v‖⁻¹ := inv_nonneg.mpr hv_pos.le
        have hmul : v j * ‖v‖⁻¹ ≤ ‖v‖ * ‖v‖⁻¹ :=
          mul_le_mul_of_nonneg_right hvj_le h_inv_nonneg
        simpa [hv0, mul_assoc] using hmul
      have hu_scale : u = ‖u‖ • x := by
        funext i
        dsimp [x]
        field_simp [hu0]
      have hv_scale : v = ‖v‖ • y := by
        funext j
        dsimp [y]
        field_simp [hv0]
      have hvec :
          Matrix.vecMulVec u v = (‖u‖ * ‖v‖) • Matrix.vecMulVec x y := by
        calc
          Matrix.vecMulVec u v = Matrix.vecMulVec (‖u‖ • x) v := by
            conv_lhs => rw [hu_scale]
          _ = ‖u‖ • Matrix.vecMulVec x v := by rw [Matrix.smul_vecMulVec]
          _ = ‖u‖ • Matrix.vecMulVec x (‖v‖ • y) := by
            conv_lhs =>
              arg 2
              rw [hv_scale]
          _ = ‖u‖ • (‖v‖ • Matrix.vecMulVec x y) := by rw [Matrix.vecMulVec_smul]
          _ = (‖u‖ * ‖v‖) • Matrix.vecMulVec x y := by rw [smul_smul]
      have hunit :
          Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) ≤ rectangleTraceRelaxedMax W :=
        trace_vecMulVec_le_rectangleTraceRelaxedMax_of_unitBox W hxbox hybox
      have hscale_nonneg : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      have hscaled :
          Matrix.trace (W * (Matrix.vecMulVec u v)ᵀ) =
            (‖u‖ * ‖v‖) * Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) := by
        rw [hvec, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      calc
        Matrix.trace (W * (Matrix.vecMulVec u v)ᵀ)
            = (‖u‖ * ‖v‖) * Matrix.trace (W * (Matrix.vecMulVec x y)ᵀ) := hscaled
        _ ≤ (‖u‖ * ‖v‖) * rectangleTraceRelaxedMax W :=
          mul_le_mul_of_nonneg_left hunit hscale_nonneg
        _ = rectangleTraceRelaxedMax W * (‖u‖ * ‖v‖) := by ring

end Matrix
