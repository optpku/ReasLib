import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_14
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ReasLib.Algebra.Ring.Identities
import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy
import ReasLib.Analysis.Convex.MulLog
import ReasLib.Analysis.Convex.StdSimplexL1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_68cbfb303f6c576b271de5b1

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







                                                                               

open scoped BigOperators
open WithLp (ofLp)

noncomputable section

section

variable {n : ℕ}

local notation "Δ" => stdSimplex ℝ (Fin n)
local notation "E₁" => WithLp 1 (Fin n → ℝ)
local notation "E₂" => EuclideanSpace ℝ (Fin n)
local notation "Δ₁" => Set.preimage (ofLp : E₁ → Fin n → ℝ) Δ
local notation "Δ₂" => Set.preimage (ofLp : E₂ → Fin n → ℝ) Δ

                                                                                          
                                                                     
                                                                                     
                                                                                              
                                                                                                 
                                                                                          

                                                                                              
                                       

@[simp] theorem recovered_0
    {x : Fin n → ℝ} (hx : x ∈ Δ) :
    (negative_entropy_on_stdSimplex n x).toReal = ∑ i, x i * Real.log (x i) := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_toReal_of_mem
  | exact _root_.negative_entropy_on_stdSimplex_toReal_of_mem (x := x) (hx := hx)
  | solve | apply _root_.negative_entropy_on_stdSimplex_toReal_of_mem <;> assumption
  | solve | symm; apply _root_.negative_entropy_on_stdSimplex_toReal_of_mem <;> assumption

#print axioms recovered_0

lemma recovered_1 :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ x * Real.log x - x ^ (2 : ℕ) / 2) := by
  first
  | exact _root_.convexOn_mul_log_sub_half_sq
  | solve | apply _root_.convexOn_mul_log_sub_half_sq <;> assumption
  | solve | symm; apply _root_.convexOn_mul_log_sub_half_sq <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ (2 : ℕ) + b * v ^ (2 : ℕ) - (a * u + b * v) ^ (2 : ℕ) =
      a * b * (u - v) ^ (2 : ℕ) := by
  first
  | exact _root_.weighted_square_defect_eq
  | exact _root_.weighted_square_defect_eq (a := a) (b := b) (u := u) (v := v) (hab := hab)
  | solve | apply _root_.weighted_square_defect_eq <;> assumption
  | solve | symm; apply _root_.weighted_square_defect_eq <;> assumption

#print axioms recovered_2

lemma recovered_3
    {u v a b : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a * u + b * v) * Real.log (a * u + b * v)) + (a * b / 2) * (u - v) ^ (2 : ℕ) ≤
      a * (u * Real.log u) + b * (v * Real.log v) := by
  first
  | exact _root_.coordEntropyGap_ge_weightedSquareDefect
  | exact _root_.coordEntropyGap_ge_weightedSquareDefect (u := u) (v := v) (a := a) (b := b) (hu := hu) (hv := hv) (ha := ha) (hb := hb) (hab := hab)
  | solve | apply _root_.coordEntropyGap_ge_weightedSquareDefect <;> assumption
  | solve | symm; apply _root_.coordEntropyGap_ge_weightedSquareDefect <;> assumption

#print axioms recovered_3

lemma recovered_4
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal +
        (a * b / 2) * ∑ i, (x i - y i) ^ (2 : ℕ) ≤
      a * (negative_entropy_on_stdSimplex n x).toReal +
        b * (negative_entropy_on_stdSimplex n y).toReal := by
  first
  | exact _root_.entropyJensenGap_ge_l2Square
  | exact _root_.entropyJensenGap_ge_l2Square (x := x) (y := y) (hx := hx) (hy := hy) (a := a) (b := b) (ha := ha) (hb := hb) (hab := hab)
  | solve | apply _root_.entropyJensenGap_ge_l2Square <;> assumption
  | solve | symm; apply _root_.entropyJensenGap_ge_l2Square <;> assumption

#print axioms recovered_4

lemma recovered_5
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) {i : Fin n}
    (hxy : x i + y i = 0) : x i = 0 ∧ y i = 0 := by
  first
  | exact _root_.simplexCoords_eq_zero_of_add_eq_zero
  | exact _root_.simplexCoords_eq_zero_of_add_eq_zero (x := x) (y := y) (hx := hx) (hy := hy) (i := i) (hxy := hxy)
  | solve | apply _root_.simplexCoords_eq_zero_of_add_eq_zero <;> assumption
  | solve | symm; apply _root_.simplexCoords_eq_zero_of_add_eq_zero <;> assumption

#print axioms recovered_5

lemma recovered_6
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) (t : ℝ) :
    Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
      (fun i ↦ (1 - t) * x i + t * y i) = 1 := by
  first
  | exact _root_.segmentSupportSum_eq_one
  | exact _root_.segmentSupportSum_eq_one (x := x) (y := y) (hx := hx) (hy := hy) (t := t)
  | solve | apply _root_.segmentSupportSum_eq_one <;> assumption
  | solve | symm; apply _root_.segmentSupportSum_eq_one <;> assumption

#print axioms recovered_6

lemma recovered_7
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {i : Fin n}
    (hi : i ∈ Finset.univ.filter (fun j ↦ x j + y j ≠ 0)) :
    0 < (1 - t) * x i + t * y i := by
  first
  | exact _root_.segmentCoordinate_pos_of_mem_support
  | exact _root_.segmentCoordinate_pos_of_mem_support (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht) (i := i) (hi := hi)
  | solve | apply _root_.segmentCoordinate_pos_of_mem_support <;> assumption
  | solve | symm; apply _root_.segmentCoordinate_pos_of_mem_support <;> assumption

#print axioms recovered_7

lemma recovered_8
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ i : Fin n, |y i - x i|) ^ (2 : ℕ) ≤
      Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
        (fun i ↦ |y i - x i| ^ (2 : ℕ) / ((1 - t) * x i + t * y i)) := by
  first
  | exact _root_.weightedL1Square_le_segmentReciprocalForm
  | exact _root_.weightedL1Square_le_segmentReciprocalForm (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply _root_.weightedL1Square_le_segmentReciprocalForm <;> assumption
  | solve | symm; apply _root_.weightedL1Square_le_segmentReciprocalForm <;> assumption

#print axioms recovered_8

lemma recovered_9
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) (t : ℝ) :
    Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
      (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) =
      ∑ i : Fin n, (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentEntropySum_eq_fullEntropySum")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentEntropySum_eq_fullEntropySum") (x := x) (y := y) (hx := hx) (hy := hy) (t := t)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentEntropySum_eq_fullEntropySum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentEntropySum_eq_fullEntropySum") <;> assumption

#print axioms recovered_9

lemma recovered_10
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) {i : Fin n}
    (hi : i ∈ Finset.univ.filter (fun j ↦ x j + y j ≠ 0))
    {t : ℝ} (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
    HasDerivWithinAt
        (fun u : ℝ ↦
          (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i)))
        ((Real.log ((1 - t) * x i + t * y i) + 1) * (y i - x i))
        (interior (Set.Icc (0 : ℝ) 1)) t
      ∧
      HasDerivWithinAt
        (fun u : ℝ ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i))
        ((y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i))
        (interior (Set.Icc (0 : ℝ) 1)) t := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentCoordMulLog_hasDerivWithinAt2")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentCoordMulLog_hasDerivWithinAt2") (x := x) (y := y) (hx := hx) (hy := hy) (i := i) (hi := hi) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentCoordMulLog_hasDerivWithinAt2") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.segmentCoordMulLog_hasDerivWithinAt2") <;> assumption

#print axioms recovered_10

lemma recovered_11
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t : ℝ ↦
        Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
          (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) +
          (t * (1 - t) / 2) * (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.entropySliceConvexOn_activeSupport")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.entropySliceConvexOn_activeSupport") (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.entropySliceConvexOn_activeSupport") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.NegativeEntropy.0.entropySliceConvexOn_activeSupport") <;> assumption

#print axioms recovered_11

lemma recovered_12
    {x y : Fin n → ℝ} (hx : x ∈ Δ) (hy : y ∈ Δ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal +
        (a * b / 2) * (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ) ≤
      a * (negative_entropy_on_stdSimplex n x).toReal +
        b * (negative_entropy_on_stdSimplex n y).toReal := by
  first
  | exact _root_.entropyJensenGap_ge_l1Square
  | exact _root_.entropyJensenGap_ge_l1Square (x := x) (y := y) (hx := hx) (hy := hy) (a := a) (b := b) (ha := ha) (hb := hb) (hab := hab)
  | solve | apply _root_.entropyJensenGap_ge_l1Square <;> assumption
  | solve | symm; apply _root_.entropyJensenGap_ge_l1Square <;> assumption

#print axioms recovered_12

theorem recovered_13 :
    StrongConvexOn
      Δ₁
      1
      (fun x : E₁ ↦
        (negative_entropy_on_stdSimplex n ((ofLp : E₁ → Fin n → ℝ) x)).toReal) := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_is_one_strongly_convex_l1
  | solve | apply _root_.negative_entropy_on_stdSimplex_is_one_strongly_convex_l1 <;> assumption
  | solve | symm; apply _root_.negative_entropy_on_stdSimplex_is_one_strongly_convex_l1 <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    StrongConvexOn
      Δ₂
      1
      (fun x : E₂ ↦
        (negative_entropy_on_stdSimplex n ((ofLp : E₂ → Fin n → ℝ) x)).toReal) := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_is_one_strongly_convex_l2
  | solve | apply _root_.negative_entropy_on_stdSimplex_is_one_strongly_convex_l2 <;> assumption
  | solve | symm; apply _root_.negative_entropy_on_stdSimplex_is_one_strongly_convex_l2 <;> assumption

#print axioms recovered_14
end


end


end Recovery_F_68cbfb303f6c576b271de5b1
