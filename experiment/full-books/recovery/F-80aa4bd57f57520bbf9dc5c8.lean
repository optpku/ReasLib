import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_80aa4bd57f57520bbf9dc5c8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

noncomputable section

section

variable {m n : ℕ}

local notation "PixelIndex" => Fin m × Fin n
local notation "Mmn" => Matrix (Fin m) (Fin n) ℝ

namespace IsotropicTwoDimensionalTotalVariation

/-
Definition 12.22 is `source-facing`: it repartitions the isotropic two-dimensional total
variation into three sums indexed by residue classes of matrix diagonals.

Domain sampling against the nearby Chapter 12 owners gives:
- `source-facing`: the diagonal index sets `D_k`, the residue classes `K_i`, and the
  corresponding component family `ψ_i`;
- `core/canonical`: the existing regularizer `TV_I` from Definition 12.13 on
  `Matrix (Fin m) (Fin n) ℝ`;
- `bridge/view`: a decomposition of `TV_I` into three diagonal-indexed components.

The source does not define a new optimization problem or wrapper structure. The right public API
therefore keeps `TV_I` as the owner and adds the diagonal partition together with the component
functional that realizes the textbook `ψ_i`. -/

/-  The diagonal offset `k = j - i` of a matrix index `(i, j)`, using zero-based indices on
`Fin m × Fin n`. -/

private def recovered_0 (ij : PixelIndex) : ℤ :=
  (ij.2 : ℤ) - ij.1

/-  The set `D_k` of matrix indices lying on the diagonal with offset `k = j - i`. -/

example : @IsotropicTwoDimensionalTotalVariation.recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.IsotropicTwoDimensionalTotalVariation.diagonalOffset") := rfl
#print axioms IsotropicTwoDimensionalTotalVariation.recovered_0
abbrev diagonalOffset := @IsotropicTwoDimensionalTotalVariation.recovered_0

def recovered_1 (m n : ℕ) (k : ℤ) : Finset (Fin m × Fin n) :=
  (Finset.univ : Finset (Fin m × Fin n)).filter fun ij ↦ diagonalOffset ij = k

/-  The residue-class block `K_(i+1)` in the partition of diagonal offsets
`{1 - m, ..., n - 1}` consisting of the offsets congruent to `i [ZMOD 3]`, with
`i : Fin 3` representing the textbook labels `1`, `2`, and `3` shifted to `0`, `1`, and `2`. -/

example : @IsotropicTwoDimensionalTotalVariation.recovered_1 = @_root_.IsotropicTwoDimensionalTotalVariation.D := rfl
#print axioms IsotropicTwoDimensionalTotalVariation.recovered_1
abbrev D := @IsotropicTwoDimensionalTotalVariation.recovered_1

def recovered_2 (m n : ℕ) (i : Fin 3) : Finset ℤ :=
  (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).filter fun k ↦
    k ≡ (i : ℤ) [ZMOD 3]

/-  Definition 12.22: the diagonal component `ψ_(i+1)` of `TV_I` is the sum of the isotropic cell
terms over all diagonals `D_k` whose offsets belong to the residue class `K_(i+1)`. -/

example : @IsotropicTwoDimensionalTotalVariation.recovered_2 = @_root_.IsotropicTwoDimensionalTotalVariation.K := rfl
#print axioms IsotropicTwoDimensionalTotalVariation.recovered_2
abbrev K := @IsotropicTwoDimensionalTotalVariation.recovered_2

def recovered_3 (m n : ℕ) (i : Fin 3)
    (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (K m n i).sum fun k ↦
    (D m n k).sum fun ij ↦
      isotropic_two_dimensional_total_variation_site_term x ij

/-  Expanding the diagonal component `ψ_(i+1)` gives the double sum over the diagonal blocks
`D_k` with `k ∈ K_(i+1)`. -/

example : @IsotropicTwoDimensionalTotalVariation.recovered_3 = @_root_.IsotropicTwoDimensionalTotalVariation.isotropic_diagonal_component := rfl
#print axioms IsotropicTwoDimensionalTotalVariation.recovered_3
abbrev isotropic_diagonal_component := @IsotropicTwoDimensionalTotalVariation.recovered_3

@[simp] theorem recovered_4
    (i : Fin 3) (x : Mmn) :
    isotropic_diagonal_component m n i x =
      (K m n i).sum fun k ↦
        (D m n k).sum fun ij ↦
          isotropic_two_dimensional_total_variation_site_term x ij := by
  first
  | exact _root_.IsotropicTwoDimensionalTotalVariation.isotropic_diagonal_component_def
  | exact _root_.IsotropicTwoDimensionalTotalVariation.isotropic_diagonal_component_def (i := i) (x := x)
  | solve | apply _root_.IsotropicTwoDimensionalTotalVariation.isotropic_diagonal_component_def <;> assumption

#print axioms IsotropicTwoDimensionalTotalVariation.recovered_4
end IsotropicTwoDimensionalTotalVariation

open IsotropicTwoDimensionalTotalVariation

local notation "D[" k "]" => D m n k
local notation "K[" i "]" => K m n i
local notation "ψ[" i "]" => isotropic_diagonal_component m n i

/- Semantic search note: `lean_leansearch` was unavailable in this runner, so the repair followed
the local Chapter 12 precedent for the ASCII owner plus source-facing `ψ[i]` notation surface. -/

/-  Helper for Definition 12.22: evaluating the diagonal component `ψ_(i+1)` in the current
context expands it into the defining double sum over the residue-class block `K_(i+1)` and its
diagonals `D_k`. -/

theorem recovered_5
    (i : Fin 3) (x : Mmn) :
    isotropic_diagonal_component m n i x =
      (K[i]).sum fun k ↦
        (D[k]).sum fun ij ↦
          isotropic_two_dimensional_total_variation_site_term x ij := by
  first
  | exact _root_.isotropic_diagonal_component_apply
  | exact _root_.isotropic_diagonal_component_apply (i := i) (x := x)
  | solve | apply _root_.isotropic_diagonal_component_apply <;> assumption

#print axioms recovered_5

private lemma recovered_6 (i : Fin 3) : ((i : ℤ) % 3) = i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.fin_cast_emod_three")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.fin_cast_emod_three") (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.fin_cast_emod_three") <;> assumption

#print axioms recovered_6

private lemma recovered_7 (ij : PixelIndex) :
    diagonalOffset ij ∈ Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.diagonalOffset_mem_Icc")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.diagonalOffset_mem_Icc") (ij := ij)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.diagonalOffset_mem_Icc") <;> assumption

#print axioms recovered_7

private lemma recovered_8 (F : PixelIndex → ℝ) :
    (Finset.univ : Finset PixelIndex).sum F =
      (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
        (D[k]).sum F := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.sum_pixels_by_diagonal_offset")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.sum_pixels_by_diagonal_offset") (F := F)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.sum_pixels_by_diagonal_offset") <;> assumption

#print axioms recovered_8

private lemma recovered_9 (i : Fin 3) :
    K[i] = (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).filter fun k ↦ k % 3 = (i : ℤ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.K_eq_filter_emod")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.K_eq_filter_emod") (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.K_eq_filter_emod") <;> assumption

#print axioms recovered_9

private lemma recovered_10 (k : ℤ) : k % 3 ∈ Finset.Icc (0 : ℤ) 2 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.emod_three_mem_Icc")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.emod_three_mem_Icc") (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.emod_three_mem_Icc") <;> assumption

#print axioms recovered_10

private lemma recovered_11 (F : ℤ → ℝ) :
    (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum F =
      (Finset.univ : Finset (Fin 3)).sum fun i ↦
        (K[i]).sum F := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.sum_diagonal_offsets_by_residue_class")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.sum_diagonal_offsets_by_residue_class") (F := F)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_22.0.sum_diagonal_offsets_by_residue_class") <;> assumption

#print axioms recovered_11

theorem recovered_12
    (x : Mmn) :
    TV_I x = ∑ i : Fin 3, ψ[i] x := by
  first
  | exact _root_.isotropic_two_dimensional_total_variation_eq_sum_diagonal_components
  | exact _root_.isotropic_two_dimensional_total_variation_eq_sum_diagonal_components (x := x)
  | solve | apply _root_.isotropic_two_dimensional_total_variation_eq_sum_diagonal_components <;> assumption

#print axioms recovered_12

theorem recovered_13
    (x : Mmn) :
    TV_I x = ψ[0] x + ψ[1] x + ψ[2] x := by
  first
  | exact _root_.tv_eq_sum_three_diagonal_components
  | exact _root_.tv_eq_sum_three_diagonal_components (x := x)
  | solve | apply _root_.tv_eq_sum_three_diagonal_components <;> assumption

#print axioms recovered_13
end


end


end Recovery_F_80aa4bd57f57520bbf9dc5c8
