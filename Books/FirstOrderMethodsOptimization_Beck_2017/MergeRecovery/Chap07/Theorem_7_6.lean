import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_5
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap04.Theorem_4_2
import Mathlib.Data.List.OfFn
import ReasLib.MergeRecovery.PrivateAccess

open Function Matrix
open InnerProductSpace
open scoped Function

noncomputable section

section

variable {m n : ℕ}

local notation "𝕄" => Matrix (Fin m) (Fin n) ℝ

/- The ambient real matrix space is equipped with its Frobenius norm. -/
local instance source0_theorem76FrobeniusNormedAddCommGroup : NormedAddCommGroup 𝕄 :=
  Matrix.frobeniusNormedAddCommGroup

/- The ambient real matrix space is a normed real vector space. -/
local instance source0_theorem76FrobeniusNormedSpace : NormedSpace ℝ 𝕄 :=
  Matrix.frobeniusNormedSpace

/- The ambient real matrix space is equipped with its Frobenius inner product. -/
local instance source0_theorem76FrobeniusInnerProductSpace : InnerProductSpace ℝ 𝕄 :=
  Matrix.frobeniusInnerProductSpace

/- Helper for Theorem 7.6: the rectangular diagonal embedding is continuous. -/
private noncomputable def source0_signDiagonalOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin (min m n)) ℝ := by
  let s : Fin (min m n) → ℝ := sign_pattern x
  have hsq : ∀ i : Fin (min m n), s i * s i = 1 := by
    intro i
    by_cases hxi : x i < 0
    · simp [s, sign_pattern, hxi]
    · simp [s, sign_pattern, hxi]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsq]
      · simp [hij]

/- Helper for Theorem 7.6: the sign orthogonal acts by coordinatewise multiplication. -/
private def source0_rectangularSignPattern
    (x : Fin (min m n) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if h : i.1 < min m n then
      sign_pattern x ⟨i.1, h⟩
    else 1

/- Helper for Theorem 7.6: the rectangularly extended sign pattern defines an orthogonal row
matrix. -/
private noncomputable def source0_rectangularSignOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := source0_rectangularSignPattern (m := m) (n := n) x
  have hsq : ∀ i : Fin m, s i * s i = 1 := by
    intro i
    by_cases hi : i.1 < min m n
    · have hcoord : sign_pattern x ⟨i.1, hi⟩ * sign_pattern x ⟨i.1, hi⟩ = 1 := by
        -- Coordinates inside the common block still have sign `±1`.
        by_cases hneg : x ⟨i.1, hi⟩ < 0
        · simp [sign_pattern, hneg]
        · simp [sign_pattern, hneg]
      simpa [s, source0_rectangularSignPattern, hi] using hcoord
    · -- Outside the common block, the extension is the identity sign.
      simp [s, source0_rectangularSignPattern, hi]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsq]
      · simp [hij]

/- Helper for Theorem 7.6: extending the same permutation to the row and column index sets
acts on the rectangular diagonal profile entrywise by the original permutation on the common
diagonal block. -/
end
