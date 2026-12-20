/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.StdSimplex
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Tactic
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Support functions of the simplex and the ℓ¹ unit ball

The support function of the standard simplex is the maximum coordinate.
The module gives this identity for the coordinate pairing and for the
Euclidean inner product, including a pointwise scalar multiple of the
Euclidean identity.

The support of the closed ℓ¹ unit ball is the maximum absolute
coordinate, in both real and extended-real form. The formulas use
single-coordinate vectors to attain the bounds.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 4 and 6.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 5.
-/

@[expose] public section
open Matrix
open scoped BigOperators
noncomputable section

/-- The canonical dot-product pairing with a constant vector equals the constant times the coordinate sum. -/
lemma dotProductEquiv_apply_const {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    ((dotProductEquiv ℝ (Fin n) y) (fun _ ↦ c) : ℝ) = c * ∑ i, y i := by
  -- Expand the dot product and factor the constant out of the finite sum.
  calc
    ((dotProductEquiv ℝ (Fin n) y) (fun _ ↦ c) : ℝ)
        = dotProduct y (fun _ ↦ c) := by
            simp [dotProductEquiv]
    _ = ∑ i, y i * c := by
          simp [dotProduct]
    _ = (∑ i, y i) * c := by
          rw [Finset.sum_mul]
    _ = c * ∑ i, y i := by
          ring

/-- The coordinatewise maximum is the support function of the standard simplex. -/
theorem coordinatewiseMax_eq_support_function_stdSimplex {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) :
    (coordinatewiseMax x : EReal) =
      SupportFunction.support_function (standardSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) x) := by
  obtain ⟨i0, hi0⟩ := Finite.exists_max x
  rw [SupportFunction.support_function_apply]
  apply le_antisymm
  · have hmax_le : (coordinatewiseMax x : EReal) ≤ x i0 := by
      -- The maximizing coordinate `i0` bounds the coordinatewise supremum from above.
      exact_mod_cast
        (show coordinatewiseMax x ≤ x i0 from by
          rw [coordinatewiseMax_eq_sup']
          exact Finset.sup'_le Finset.univ_nonempty x (fun i _ ↦ hi0 i))
    refine hmax_le.trans ?_
    -- Evaluate the support function at the simplex vertex selecting the maximizing coordinate.
    refine le_sSup ?_
    refine ⟨Pi.single i0 1, single_mem_standardSimplex ℝ i0, ?_⟩
    simp [dotProductEquiv]
  · apply sSup_le
    rintro _ ⟨z, hz, rfl⟩
    have hdot : dotProduct x z ≤ coordinatewiseMax x := by
      -- Every simplex point is a convex combination of the coordinates of `x`.
      calc
        dotProduct x z = ∑ i, x i * z i := by
          simp [dotProduct]
        _ ≤ ∑ i, coordinatewiseMax x * z i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (le_coordinatewiseMax x i) (hz.1 i)
        _ = coordinatewiseMax x * ∑ i, z i := by
          rw [Finset.mul_sum]
        _ = coordinatewiseMax x := by
          rw [hz.2, mul_one]
    have hdotE : ((dotProduct x z : ℝ) : EReal) ≤ (coordinatewiseMax x : EReal) := by
      exact_mod_cast hdot
    simpa [dotProductEquiv] using hdotE

namespace EuclideanSpace

open scoped Pointwise

variable {n : ℕ} [Nonempty (Fin n)]

/-- The coordinatewise maximum on a nonempty Euclidean coordinate space is the primal support
function of the standard simplex transported through `WithLp.toLp 2`. -/
theorem coordinatewiseMax_eq_support (y : EuclideanSpace ℝ (Fin n)) :
    (coordinatewiseMax y.ofLp : EReal) =
      SupportFunction.support_function_primal (WithLp.toLp 2 '' standardSimplex ℝ (Fin n)) y := by
  calc
    (coordinatewiseMax y.ofLp : EReal) =
        SupportFunction.support_function (standardSimplex ℝ (Fin n))
          (dotProductEquiv ℝ (Fin n) y.ofLp) :=
      coordinatewiseMax_eq_support_function_stdSimplex y.ofLp
    _ = SupportFunction.support_function_primal (WithLp.toLp 2 '' standardSimplex ℝ (Fin n)) y := by
      -- Rewrite both support functions as suprema over their defining pairing images.
      rw [SupportFunction.support_function_eq_sSup, SupportFunction.support_function_apply]
      -- The coordinate pairing agrees with the Euclidean inner product after transport.
      congr 1
      ext a
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨WithLp.toLp 2 z, ⟨z, hz, rfl⟩, ?_⟩
        change ((inner ℝ y (WithLp.toLp 2 z) : ℝ) : EReal) =
          (((dotProductEquiv ℝ (Fin n) y.ofLp) z : ℝ) : EReal)
        rw [show inner ℝ y (WithLp.toLp 2 z) = dotProduct y.ofLp z by
          simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp y.ofLp z)]
        simp [dotProductEquiv]
      · rintro ⟨u, hu, rfl⟩
        rcases hu with ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        change (((dotProductEquiv ℝ (Fin n) y.ofLp) z : ℝ) : EReal) =
          ((inner ℝ y (WithLp.toLp 2 z) : ℝ) : EReal)
        rw [show inner ℝ y (WithLp.toLp 2 z) = dotProduct y.ofLp z by
          simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp y.ofLp z)]
        simp [dotProductEquiv]

/-- Multiplying the coordinatewise maximum by any real scalar in `EReal` gives the
same function as pointwise scaling of the primal support function of the transported standard
simplex. -/
theorem smul_max_eq_support (lam : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (lam : EReal) * (coordinatewiseMax y.ofLp : EReal)) =
      (lam : EReal) •
        SupportFunction.support_function_primal (WithLp.toLp 2 '' standardSimplex ℝ (Fin n)) := by
  funext y
  -- Evaluate the pointwise scalar action and substitute the support-function identity.
  rw [Pi.smul_apply, coordinatewiseMax_eq_support]
  simp [smul_eq_mul]

end EuclideanSpace

/-- A convex combination of components is bounded by their supremum. -/
private lemma dotProduct_le_sSup_components_of_simplex {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (hy : y ∈ standardSimplex ℝ ι) :
    dotProduct x y ≤ sSup (Set.range x) := by
  let Sx : Set ℝ := Set.range x
  have hbd : BddAbove Sx := (Set.finite_range x).bddAbove
  calc
    dotProduct x y = ∑ j, x j * y j := rfl
    _ ≤ ∑ j, sSup Sx * y j := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (le_csSup hbd ⟨j, rfl⟩) (hy.1 j)
    _ = sSup Sx := by rw [← Finset.mul_sum, hy.2, mul_one]

/-- Each coordinate is bounded above by the real support function of the standard simplex. -/
private lemma component_le_supportFunction_simplex {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (j : ι) : x j ≤ supportFunction (standardSimplex ℝ ι) x := by
  classical
  rw [supportFunction_apply]
  refine le_csSup ⟨sSup (Set.range x), ?_⟩ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact dotProduct_le_sSup_components_of_simplex x y hy
  · exact ⟨Pi.single j 1, single_mem_standardSimplex ℝ j, by simp [dotProduct_single]⟩

/-- The real support function of the standard simplex is the supremum of the coordinates.
Both sides are zero when the finite index type is empty. -/
theorem supportFunction_stdSimplex {ι : Type*} [Fintype ι] :
    supportFunction (standardSimplex ℝ ι) = fun x => sSup (Set.range x) := by
  classical
  funext x
  cases isEmpty_or_nonempty ι with
  | inl h =>
      have hempty : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr h
      have hsimplex : standardSimplex ℝ ι = ∅ := by
        ext y
        simp [standardSimplex, hempty]
      have hrange : Set.range x = ∅ := Set.range_eq_empty_iff.mpr h
      simp [hsimplex, hrange, supportFunction_apply]
  | inr h =>
      obtain ⟨j⟩ := h
      apply le_antisymm
      · rw [supportFunction_apply]
        refine csSup_le ⟨x j, Pi.single j 1, single_mem_standardSimplex ℝ j, by
          simp [dotProduct_single]⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        exact dotProduct_le_sSup_components_of_simplex x y hy
      · refine csSup_le ⟨x j, j, rfl⟩ ?_
        rintro _ ⟨i, rfl⟩
        exact component_le_supportFunction_simplex x i

/-- Dot product bound for vectors in the ℓ¹ unit ball. -/
private lemma dotProduct_le_sSup_abs_components_of_l1Ball {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hy : Finset.univ.sum (fun j => |y j|) ≤ 1) :
    dotProduct x y ≤ sSup (Set.range fun j => |x j|) := by
  classical
  let Sx : Set ℝ := Set.range (fun j => |x j|)
  have hbd : BddAbove Sx := (Set.finite_range _).bddAbove
  have hsum_le_abs :
      Finset.univ.sum (fun j => x j * y j) ≤
        Finset.univ.sum (fun j => |x j| * |y j|) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have : x j * y j ≤ |x j * y j| := le_abs_self (x j * y j)
    calc
      x j * y j ≤ |x j * y j| := this
      _ = |x j| * |y j| := by simp [abs_mul]
  have hxle : ∀ j, |x j| ≤ sSup Sx := by
    intro j
    exact le_csSup hbd ⟨j, rfl⟩
  have hsum_le :
      Finset.univ.sum (fun j => |x j| * |y j|) ≤
        Finset.univ.sum (fun j => sSup Sx * |y j|) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact mul_le_mul_of_nonneg_right (hxle j) (abs_nonneg (y j))
  have hsum_eq :
      Finset.univ.sum (fun j => sSup Sx * |y j|) =
        sSup Sx * Finset.univ.sum (fun j => |y j|) := by
    simpa using
      (Finset.mul_sum (s := Finset.univ) (f := fun j => |y j|) (a := sSup Sx)).symm
  have hnonneg : 0 ≤ sSup Sx := by
    by_cases hne : Sx.Nonempty
    · rcases hne with ⟨r, ⟨j, rfl⟩⟩
      have : 0 ≤ |x j| := abs_nonneg (x j)
      exact le_trans this (le_csSup hbd ⟨j, rfl⟩)
    · have hSx : Sx = ∅ := (Set.not_nonempty_iff_eq_empty).1 hne
      simp [hSx]
  calc
    dotProduct x y = Finset.univ.sum (fun j => x j * y j) := by
      simp [dotProduct]
    _ ≤ Finset.univ.sum (fun j => |x j| * |y j|) := hsum_le_abs
    _ ≤ Finset.univ.sum (fun j => sSup Sx * |y j|) := hsum_le
    _ = sSup Sx * Finset.univ.sum (fun j => |y j|) := hsum_eq
    _ ≤ sSup Sx * 1 := by
      exact mul_le_mul_of_nonneg_left hy hnonneg
    _ = sSup Sx := by simp

/-- A single-coordinate vector with bounded absolute value lies in the ℓ¹ unit ball. -/
private lemma l1Ball_single_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (s : ℝ) (hs : |s| ≤ 1) :
    (Pi.single j s : ι → ℝ) ∈
      { y : ι → ℝ | Finset.univ.sum (fun i => |y i|) ≤ 1 } := by
  have hsum :
      Finset.univ.sum (fun i : ι => |((Pi.single j s) : ι → ℝ) i|) =
        |((Pi.single j s) : ι → ℝ) j| := by
    refine
      Finset.sum_eq_single (s := Finset.univ) (a := j)
        (f := fun i : ι => |((Pi.single j s) : ι → ℝ) i|) ?_ ?_
    · intro b hb hbj
      simp [Pi.single_eq_of_ne hbj]
    · intro h
      exact (False.elim (h (Finset.mem_univ j)))
  change (∑ i, |(Pi.single j s : ι → ℝ) i|) ≤ 1
  simpa only [hsum, Pi.single_eq_same] using hs

/-- Each absolute component is bounded by the support function of the ℓ¹ unit ball. -/
private lemma abs_component_le_supportFunction_l1Ball {ι : Type*} [Fintype ι] (x : ι → ℝ) (j : ι) :
    |x j| ≤
      supportFunction
        { y : ι → Real | Finset.univ.sum (fun j => |y j|) ≤ 1 } x := by
  classical
  let D : Set (ι → ℝ) :=
    { y : ι → ℝ | Finset.univ.sum (fun j => |y j|) ≤ 1 }
  let Sx : Set ℝ := Set.range (fun j => |x j|)
  have hbd :
      BddAbove { r : ℝ | ∃ y ∈ D, r = dotProduct x y } := by
    refine ⟨sSup Sx, ?_⟩
    intro r hr
    rcases hr with ⟨y, hyD, rfl⟩
    have hyD' : Finset.univ.sum (fun j => |y j|) ≤ 1 := by
      simpa [D] using hyD
    simpa [Sx] using
      (dotProduct_le_sSup_abs_components_of_l1Ball (x := x) (y := y) (hy := hyD'))
  let s : ℝ := if 0 ≤ x j then 1 else -1
  let y : ι → ℝ := Pi.single j s
  have hyD : y ∈ D := by
    have hs : |s| ≤ 1 := by
      by_cases h : 0 ≤ x j
      · simp [s, h]
      · simp [s, h]
    simpa [D, y] using (l1Ball_single_mem (j := j) (s := s) hs)
  have hmem : |x j| ∈ { r : ℝ | ∃ y ∈ D, r = dotProduct x y } := by
    refine ⟨y, hyD, ?_⟩
    by_cases h : 0 ≤ x j
    · simp [y, s, h, abs_of_nonneg h, dotProduct_single]
    · have hneg : x j < 0 := lt_of_not_ge h
      simp [y, s, h, abs_of_neg hneg, dotProduct_single]
  exact le_csSup hbd hmem

/-- The real support function of the closed finite-coordinate ℓ¹ unit ball is the
supremum of the absolute coordinate values, including in the empty product. -/
theorem supportFunction_l1Ball {ι : Type*} [Fintype ι] :
    supportFunction {y : ι → ℝ | ∑ j, |y j| ≤ 1} =
      fun x => sSup (Set.range fun j => |x j|) := by
  classical
  funext x
  cases isEmpty_or_nonempty ι with
  | inl h =>
      have hempty : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr h
      have hrange : Set.range (fun j => |x j|) = ∅ := Set.range_eq_empty_iff.mpr h
      rw [supportFunction_apply, hrange, Real.sSup_empty]
      have hvalues : {r : ℝ | ∃ y : ι → ℝ, (∑ j, |y j|) ≤ 1 ∧ r = dotProduct x y} = {0} := by
        ext r
        simp [dotProduct, hempty]
      change sSup {r : ℝ | ∃ y : ι → ℝ, (∑ j, |y j|) ≤ 1 ∧ r = dotProduct x y} = 0
      rw [hvalues, csSup_singleton]
  | inr h =>
      obtain ⟨j⟩ := h
      apply le_antisymm
      · rw [supportFunction_apply]
        refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        exact dotProduct_le_sSup_abs_components_of_l1Ball x y hy
      · refine csSup_le ⟨|x j|, j, rfl⟩ ?_
        rintro _ ⟨i, rfl⟩
        exact abs_component_le_supportFunction_l1Ball x i

/-- The extended-real support of the closed ℓ¹ unit ball in a finite real coordinate
space is the supremum of the absolute coordinates of the direction. -/
theorem SupportFunction.coordinate_l1Ball {n : ℕ} (y : Fin n → ℝ) :
    SupportFunction.coordinate {x : Fin n → ℝ | ∑ j, |x j| ≤ 1} y =
      (sSup (Set.range fun j => |y j|) : ℝ) := by
  rw [SupportFunction.coordinate_eq_coe_supportFunction]
  · rw [supportFunction_l1Ball]
  · exact ⟨0, by simp⟩
  · refine ⟨sSup (Set.range fun j => |y j|), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa only [dotProduct_comm y x] using
      (dotProduct_le_sSup_abs_components_of_l1Ball y x hx)
