/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Analysis.InnerProductSpace.SingularSystem

/-!
# Truncated singular value reconstruction families

At cutoff `m`, the reconstruction sums the first `m` singular modes of the
forward operator. Each term divides the left singular coefficient of the datum
by the singular value and scales the corresponding right singular vector.
-/

public section

noncomputable section

open scoped BigOperators

namespace TsvdEstimation

universe u v

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A reconstruction family `R` is a truncated singular value decomposition (TSVD)
family when `R n m` agrees pointwise with the partial sum over the first `m`
modes of the infinite singular system `S n`. -/
@[expose] def IsTsvdReconstructionFamily
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (R : ℕ → ℕ → F →L[ℝ] H) : Prop :=
  ∀ n m g,
    R n m g =
      Finset.sum (Finset.range m) fun i ↦
        (((1 / (S n).singularValue ((S n).natIndex (h_length n) i)) *
            inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) g) •
          ((S n).rightBasis ((S n).natIndex (h_length n) i) : H))

/-- The TSVD reconstruction condition is equivalent to pointwise equality
with the finite sum over the first `m` singular modes for every `n` and `m`. -/
@[simp] theorem isTsvdReconstructionFamily_iff
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (R : ℕ → ℕ → F →L[ℝ] H) :
    IsTsvdReconstructionFamily K S h_length R ↔
      ∀ n m g,
        R n m g =
          Finset.sum (Finset.range m) fun i ↦
            (((1 / (S n).singularValue ((S n).natIndex (h_length n) i)) *
                inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) g) •
              ((S n).rightBasis ((S n).natIndex (h_length n) i) : H)) := by
  rfl

end

end TsvdEstimation
