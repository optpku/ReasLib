/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecomposition
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.Schema
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Permutation
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular

/-!
# PLU factorization of square matrices

The PLU schema factors a finite square matrix after multiplying it on the left by
a permutation matrix. The base cases cover subsingleton index types and bundled
square matrices of dimension zero.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Framework
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Properties

section Presentation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]

/-- The PLU schema for finite square matrices uses a permutation matrix `P`,
a unit lower triangular matrix `L`, and an upper triangular matrix `U` satisfying
`P * A = L * U`. -/
def PLU_Schema : DecompositionSchema ι ι R where
  Factors := Matrix ι ι R × Matrix ι ι R × Matrix ι ι R
  property := fun (P, L, U) =>
    IsPermutation P ∧ IsUnitLowerTriangular L ∧ IsUpperTriangular U
  equation := fun A (P, L, U) => P * A = L * U

/-- A finite square matrix `A` has a PLU factorization if there are a permutation
matrix `P`, a unit lower triangular matrix `L`, and an upper triangular matrix `U`
such that `P * A = L * U`. -/
def HasPLU (A : Matrix ι ι R) : Prop :=
  HasDecomposition PLU_Schema A

/-- If `Q` is a permutation matrix and `Q * A` has PLU factors `(P, L, U)`,
then `A` has PLU factors `(P * Q, L, U)`. -/
theorem hasPLU_of_left_permutation {Q A : Matrix ι ι R} (hQ : IsPermutation Q) :
    HasPLU (Q * A) → HasPLU A := by
  intro hB
  rcases hB with ⟨⟨P, L, U⟩, h_prop, h_eq⟩
  refine ⟨(P * Q, L, U), ?_, ?_⟩
  · rcases h_prop with ⟨hP, hL, hU⟩
    exact ⟨isPermutation_mul hP hQ, hL, hU⟩
  · calc
      (P * Q) * A = P * (Q * A) := Matrix.mul_assoc P Q A
      _ = L * U := h_eq

end Presentation

/-- Any square matrix `A` on a subsingleton index type has PLU factors `(1, 1, A)`. -/
lemma base_plu_subsingleton {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Semiring R]
    [Subsingleton ι] (A : Matrix ι ι R) :
    HasPLU A := by
  refine ⟨(1, 1, A), ?_, ?_⟩
  · constructor
    · refine ⟨Equiv.refl ι, ?_⟩
      ext i j
      simp [Matrix.one_apply]
    · constructor
      · exact isUnitLowerTriangular_one
      · exact isUpperTriangular_of_subsingleton A
  · rfl

/-- A bundled square matrix with an index type of cardinality zero admits a PLU
factorization with both the permutation and lower triangular factors equal to the identity. -/
lemma base_plu_zero_dim_sq {R : Type*} [Semiring R]
    {x : SquareUniverse R} (h_zero : Fintype.card x.ι = 0) :
    HasPLU x.A := by
  have hEmpty : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp h_zero
  have hSub : Subsingleton x.ι := ⟨fun i _ => (hEmpty.false i).elim⟩
  exact @base_plu_subsingleton x.ι R _ _ _ _ hSub x.A

end MatDecompFormal.Instances
