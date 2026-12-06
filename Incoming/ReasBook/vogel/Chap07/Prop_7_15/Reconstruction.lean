/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.FilterSeries.Basic
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import ReasLib.Analysis.InverseProblems.TSVD.ReconstructionFamily

/-!
# Truncated singular value reconstruction families

At cutoff `m`, the reconstruction sums the first `m` singular modes of the
forward operator. Each term divides the left singular coefficient of the datum
by the singular value and scales the corresponding right singular vector.
-/

open scoped BigOperators

namespace TsvdEstimation

universe u v

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

#check (_root_.TsvdEstimation.IsTsvdReconstructionFamily :
  ∀ (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (R : ℕ → ℕ → F →L[ℝ] H), Prop)

/- vogel | Chap07.Prop_7_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_15.Reconstruction
The reconstruction at cutoff `m` is the partial sum over the first `m` modes
of the infinite singular system `S n`. -/
#check (_root_.TsvdEstimation.isTsvdReconstructionFamily_iff :
  ∀ (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (R : ℕ → ℕ → F →L[ℝ] H),
    _root_.TsvdEstimation.IsTsvdReconstructionFamily K S h_length R ↔
      ∀ n m g,
        R n m g =
          Finset.sum (Finset.range m) fun i ↦
            (((1 / (S n).singularValue ((S n).natIndex (h_length n) i)) *
                inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) g) •
              ((S n).rightBasis ((S n).natIndex (h_length n) i) : H)))

end

end TsvdEstimation
