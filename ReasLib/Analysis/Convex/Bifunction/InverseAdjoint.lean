/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
import ReasLib.Data.EReal.Supremum

/-!
# Inversion and adjoints of bifunctions

Inverting a bifunction swaps its two arguments and negates its value.
Inversion commutes with taking the adjoint when the original and inverse
have opposite convexity orientations. The change of variables swaps the
two dual arguments, and negation exchanges the infimum and supremum in
the two adjoint formulas.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 36.
-/

@[expose] public section

open scoped Matrix

/-- Proposition 36.4.3: for a convex (respectively concave) bifunction, inversion commutes with
the branch-appropriate Chapter 6 adjoint. The canonical proof that the inverse has the opposite
orientation is supplied explicitly in each branch, so the convex branch uses the concave adjoint
of `F_*`, while the concave branch uses the convex adjoint of `F_*`. -/
theorem bifunctionInverse_adjoint_commutes
    {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (∀ (hFconv : ConvexBifunction F)
        (hInvConc : ConcaveBifunction (bifunctionInverse F)),
        adjointOfConcaveBifunction ⟨bifunctionInverse F, hInvConc⟩ =
          bifunctionInverse (adjointOfConvexBifunction ⟨F, hFconv⟩)) ∧
      (∀ (hFconc : ConcaveBifunction F)
        (hInvConv : ConvexBifunction (bifunctionInverse F)),
        adjointOfConvexBifunction ⟨bifunctionInverse F, hInvConv⟩ =
          bifunctionInverse (adjointOfConcaveBifunction ⟨F, hFconc⟩)) := by
  have hConcaveBranch :
      ∀ {a b : ℕ} (K : (Fin a → ℝ) → (Fin b → ℝ) → EReal)
        (hK : ConcaveBifunction K) (hInv : ConvexBifunction (bifunctionInverse K)),
          adjointOfConvexBifunction ⟨bifunctionInverse K, hInv⟩ =
            bifunctionInverse (adjointOfConcaveBifunction ⟨K, hK⟩) := by
    intro a b K hK hInv
    funext xStar uStar
    let φ : (Fin b → ℝ) × (Fin a → ℝ) → EReal := fun p =>
      K p.2 p.1 - (((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal))
    have hRange :
        Set.range φ =
          Set.range (fun q : (Fin a → ℝ) × (Fin b → ℝ) =>
            K q.1 q.2 - (((q.2 ⬝ᵥ uStar : ℝ) : EReal)) +
              (((q.1 ⬝ᵥ xStar : ℝ) : EReal))) := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.2, p.1), rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨(q.2, q.1), rfl⟩
    calc
      adjointOfConvexBifunction ⟨bifunctionInverse K, hInv⟩ xStar uStar =
          iInf (fun p : (Fin b → ℝ) × (Fin a → ℝ) => -φ p) := by
        rw [adjointOfConvexBifunction, sInf_range]
        refine iInf_congr ?_
        intro p
        have hAffineTop :
            (-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal))) ≠
              (⊤ : EReal) := by
          simpa using (EReal.coe_ne_top (-(p.1 ⬝ᵥ uStar) + (p.2 ⬝ᵥ xStar)))
        have hAffineCoe :
            (-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) : EReal) =
              (((-(p.1 ⬝ᵥ uStar) + (p.2 ⬝ᵥ xStar) : ℝ) : EReal)) := by
          simp
        have hAffineBot :
            (-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal))) ≠
              (⊥ : EReal) := by
          rw [hAffineCoe]
          exact EReal.coe_ne_bot (-(p.1 ⬝ᵥ uStar) + (p.2 ⬝ᵥ xStar))
        have hLeftNeBot : -(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) ≠ (⊥ : EReal) := by
          simp
        have hRightNeBot : (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) ≠ (⊥ : EReal) := by
          simp
        have hAffineNeg :
            -(-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal))) =
              (((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (-(((p.2 ⬝ᵥ xStar : ℝ) : EReal))) := by
          simpa only [sub_eq_add_neg, neg_neg] using
            (EReal.neg_add (x := -(((p.1 ⬝ᵥ uStar : ℝ) : EReal)))
              (y := (((p.2 ⬝ᵥ xStar : ℝ) : EReal)))
              (h1 := Or.inl hLeftNeBot) (h2 := Or.inr hRightNeBot))
        have hNegAdd :
            -(K p.2 p.1 +
                (-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal)))) =
              (-(-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal)))) +
                (-K p.2 p.1) := by
          simpa only [sub_eq_add_neg, add_comm] using
            (EReal.neg_add (x := K p.2 p.1)
              (y := -(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal)))
              (h1 := Or.inr hAffineTop) (h2 := Or.inr hAffineBot))
        calc
          bifunctionInverse K p.1 p.2 - (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) +
                (((p.1 ⬝ᵥ uStar : ℝ) : EReal)) =
              (-K p.2 p.1) +
                (-(((p.2 ⬝ᵥ xStar : ℝ) : EReal)) + (((p.1 ⬝ᵥ uStar : ℝ) : EReal))) := by
            simp [bifunctionInverse, sub_eq_add_neg, add_assoc]
          _ = (-(-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) + (((p.2 ⬝ᵥ xStar : ℝ) : EReal)))) +
                (-K p.2 p.1) := by
            simpa [add_assoc, add_left_comm, add_comm] using
              (congrArg (fun t : EReal => t + (-K p.2 p.1)) hAffineNeg).symm
          _ = -(K p.2 p.1 + (-(((p.1 ⬝ᵥ uStar : ℝ) : EReal)) +
                (((p.2 ⬝ᵥ xStar : ℝ) : EReal)))) := by
            simpa [add_comm] using hNegAdd.symm
          _ = -φ p := by
            simp [φ, sub_eq_add_neg, add_assoc]
      _ = -(iSup φ) := by
        simpa using
          congrArg Neg.neg
            (ereal_iSup_neg_eq_neg_iInf (fun p => -φ p)).symm
      _ = -(sSup (Set.range φ)) := by
        rw [sSup_range]
      _ = -(sSup
          (Set.range (fun q : (Fin a → ℝ) × (Fin b → ℝ) =>
            K q.1 q.2 - (((q.2 ⬝ᵥ uStar : ℝ) : EReal)) +
              (((q.1 ⬝ᵥ xStar : ℝ) : EReal))))) := by
        rw [hRange]
      _ = bifunctionInverse (adjointOfConcaveBifunction ⟨K, hK⟩) xStar uStar := by
        simp [bifunctionInverse, adjointOfConcaveBifunction]
  constructor
  · intro hFconv hInvConc
    have hDoubleInverse : bifunctionInverse (bifunctionInverse F) = F := by
      funext u x
      simp [bifunctionInverse]
    have hDoubleInverseConvex :
        ConvexBifunction (bifunctionInverse (bifunctionInverse F)) := by
      simpa [hDoubleInverse] using hFconv
    have hApplied := hConcaveBranch (bifunctionInverse F) hInvConc hDoubleInverseConvex
    have hAppliedClean :
        adjointOfConvexBifunction ⟨F, hFconv⟩ =
          bifunctionInverse
            (adjointOfConcaveBifunction ⟨bifunctionInverse F, hInvConc⟩) := by
      simpa [hDoubleInverse] using hApplied
    have hInverted := congrArg bifunctionInverse hAppliedClean
    have hDoubleAdjointInverse :
        bifunctionInverse
            (bifunctionInverse
              (adjointOfConcaveBifunction ⟨bifunctionInverse F, hInvConc⟩)) =
          adjointOfConcaveBifunction ⟨bifunctionInverse F, hInvConc⟩ := by
      funext x u
      simp [bifunctionInverse]
    rw [hDoubleAdjointInverse] at hInverted
    exact hInverted.symm
  · intro hFconc hInvConv
    exact hConcaveBranch F hFconc hInvConv
