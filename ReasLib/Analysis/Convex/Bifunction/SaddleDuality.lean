/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.Analysis.Convex.Bifunction.ImageClosed
public import ReasLib.Analysis.Convex.Bifunction.SaddleConjugate
public import Mathlib.Analysis.Convex.Intrinsic
import ReasLib.Data.EReal.Infimum
import ReasLib.Data.EReal.Supremum

/-!
# Saddle conjugates and bifunction duality

When the sectionwise conjugates of a kernel recover a bifunction and its
coordinate adjoint, the upper and lower saddle conjugates give pairings of
the inverse bifunction and the inverse adjoint, respectively. For an
image-closed convex bifunction satisfying the inner-product equation,
applying the inverse-adjoint operation twice recovers the original Fenchel
pairing through sectionwise biconjugation. With the section recovery
identities for the dual kernel, both of its saddle conjugates equal this
pairing.

Agreement of the upper and lower saddle conjugates at zero yields equality
of the minimax and maximin values. The common value is finite when zero
lies in the relative interior of both coordinate domains of the lower
conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 37.
-/

public section

open scoped Matrix

namespace Bifunction

variable {m n : ℕ}

open ERealConvex in
/-- If the Fenchel conjugates of the decision sections of `K` recover `F`, the upper
saddle conjugate is the concave conjugate of the inverse section at `x`. -/
theorem upperSaddleConjugate_eq_of_section_recovery
    (F K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hDecision : ∀ u x, fenchelConjugate (K u) x = F u x)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    upperSaddleConjugate K uStar x = concaveConjugate (bifunctionInverse F x) uStar := by
  change (⨅ u : Fin m → ℝ, ⨆ y : Fin n → ℝ, ((u ⬝ᵥ uStar + x ⬝ᵥ y : ℝ) : EReal) - K u y) =
    sInf (Set.range fun u : Fin m → ℝ => ((u ⬝ᵥ uStar : ℝ) : EReal) + -bifunctionInverse F x u)
  rw [sInf_range]
  refine iInf_congr fun u => ?_
  change _ = ((u ⬝ᵥ uStar : ℝ) : EReal) + - -F u x
  rw [← hDecision u x, fenchelConjugate_eq_iSup]
  simpa only [bifunctionInverse, neg_neg, EReal.coe_add, dotProduct_comm x,
    sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (iSup_addRightEReal (u ⬝ᵥ uStar) (fun y : Fin n → ℝ => ((y ⬝ᵥ x : ℝ) : EReal) - K u y))

open ERealConvex in
/-- If the concave conjugates of the parameter sections of `K` recover the adjoint of
`F`, the lower saddle conjugate is the sectionwise Fenchel pairing of the inverse adjoint. -/
theorem lowerSaddleConjugate_eq_of_section_recovery
    (F K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hParameter : ∀ y uStar, concaveConjugate (fun u => K u y) uStar = adjointCoord F y uStar)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    lowerSaddleConjugate K uStar x =
      convexBifunctionClosedKernel (bifunctionInverse (adjointCoord F)) uStar x := by
  change (⨆ y : Fin n → ℝ, ⨅ u : Fin m → ℝ, ((u ⬝ᵥ uStar + x ⬝ᵥ y : ℝ) : EReal) - K u y) =
    fenchelConjugate (bifunctionInverse (adjointCoord F) uStar) x
  rw [fenchelConjugate_eq_iSup]
  refine iSup_congr fun y => ?_
  change _ = ((y ⬝ᵥ x : ℝ) : EReal) - -adjointCoord F y uStar
  rw [← hParameter y uStar]
  change _ = ((y ⬝ᵥ x : ℝ) : EReal) - -sInf (Set.range fun u : Fin m → ℝ => ((u ⬝ᵥ uStar : ℝ) : EReal) + -K u y)
  rw [sInf_range]
  simpa only [neg_neg, EReal.coe_add, dotProduct_comm x, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm] using
    (iInf_add_real_eq (fun u : Fin m → ℝ => ((u ⬝ᵥ uStar : ℝ) : EReal) + -K u y) (y ⬝ᵥ x)).symm

/-- Each Fenchel pairing section of `F` is fixed by the lower ball envelope,
even for an improper decision section. -/
theorem ballInfEnvelope_closedKernel_slice
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    ERealFunction.ballInfEnvelope (convexBifunctionClosedKernel F u) xStar =
      convexBifunctionClosedKernel F u xStar :=
  congrFun (ERealFunction.ballInfEnvelope_eq_self_of_lowerSemicontinuous
    (fenchelConjugate_closedConvex n (F u)).1) xStar

open ERealConvex in
/-- Under the inner-product equation for `F`, the adjoint of its inverse adjoint
is the negative Fenchel conjugate of the pairing section at `u`. -/
theorem adjointCoord_inverseAdjoint_eq_neg_sliceConjugate
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hPair : HasInnerProductEquation F)
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    adjointCoord (bifunctionInverse (adjointCoord F)) x u =
      -fenchelConjugate (convexBifunctionClosedKernel F u) x := by
  rw [adjointCoord_eq_concaveConjugate_pairing, fenchelConjugate_eq_neg_iInf, neg_neg]
  change (sInf (Set.range fun v : Fin m → ℝ => ((v ⬝ᵥ u : ℝ) : EReal) +
    -fenchelConjugate (bifunctionInverse (adjointCoord F) v) x)) =
    ⨅ y : Fin n → ℝ, convexBifunctionClosedKernel F u y - ((y ⬝ᵥ x : ℝ) : EReal)
  rw [sInf_range]
  have hExpand (v : Fin m → ℝ) :
      -fenchelConjugate (bifunctionInverse (adjointCoord F) v) x =
        ⨅ y : Fin n → ℝ, -adjointCoord F y v - ((y ⬝ᵥ x : ℝ) : EReal) := by
    rw [fenchelConjugate_eq_neg_iInf, neg_neg]
    rfl
  calc
    (⨅ v : Fin m → ℝ, ((v ⬝ᵥ u : ℝ) : EReal) + -fenchelConjugate (bifunctionInverse (adjointCoord F) v) x) =
        ⨅ v : Fin m → ℝ, ⨅ y : Fin n → ℝ,
          (((v ⬝ᵥ u : ℝ) : EReal) + -adjointCoord F y v) - ((y ⬝ᵥ x : ℝ) : EReal) := by
      refine iInf_congr fun v => ?_
      rw [hExpand v, add_comm, iInf_add_real_eq]
      simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = ⨅ y : Fin n → ℝ, ⨅ v : Fin m → ℝ,
          (((v ⬝ᵥ u : ℝ) : EReal) + -adjointCoord F y v) - ((y ⬝ᵥ x : ℝ) : EReal) := by rw [iInf_comm]
    _ = ⨅ y : Fin n → ℝ, convexBifunctionClosedKernel F u y - ((y ⬝ᵥ x : ℝ) : EReal) := by
      refine iInf_congr fun y => ?_
      change _ = fenchelConjugate (F u) y - ((y ⬝ᵥ x : ℝ) : EReal)
      rw [hPair u y, adjointPairingCoord_eq_concaveConjugate]
      change _ = sInf (Set.range fun v : Fin m → ℝ => ((v ⬝ᵥ u : ℝ) : EReal) + -adjointCoord F y v) -
        ((y ⬝ᵥ x : ℝ) : EReal)
      rw [sInf_range, sub_eq_add_neg, ← EReal.coe_neg, iInf_add_real_eq]
      simp only [sub_eq_add_neg, EReal.coe_neg]

/-- Under the inner-product equation, the pairing section of the double inverse adjoint
is the Fenchel biconjugate of the original pairing section. -/
theorem doubleInverseAdjoint_closedKernel_eq_biconjugate
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hPair : HasInnerProductEquation F)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    convexBifunctionClosedKernel
        (bifunctionInverse (adjointCoord (bifunctionInverse (adjointCoord F)))) u xStar =
      ERealConvex.fenchelConjugate
        (ERealConvex.fenchelConjugate (convexBifunctionClosedKernel F u)) xStar := by
  apply congrArg (fun f => ERealConvex.fenchelConjugate f xStar)
  funext x
  change -adjointCoord (bifunctionInverse (adjointCoord F)) x u = _
  rw [adjointCoord_inverseAdjoint_eq_neg_sliceConjugate F hPair, neg_neg]

/-- For an image-closed convex bifunction, the Fenchel biconjugate of each pairing
section equals its lower ball envelope. -/
theorem closedKernel_slice_biconjugate_eq_ballInfEnvelope
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hF : IsClosedConvexBifunction F)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    ERealConvex.fenchelConjugate
        (ERealConvex.fenchelConjugate (convexBifunctionClosedKernel F u)) xStar =
      ERealFunction.ballInfEnvelope (convexBifunctionClosedKernel F u) xStar := by
  rw [fenchelConjugate_pairing_eq_of_imageClosed hF u, ballInfEnvelope_closedKernel_slice]

/-- For an image-closed convex bifunction satisfying the inner-product equation,
the pairing section of the double inverse adjoint is the lower ball envelope of
the original pairing section. -/
theorem doubleInverseAdjoint_closedKernel_eq_ballInfEnvelope
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : IsClosedConvexBifunction F) (hPair : HasInnerProductEquation F)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    convexBifunctionClosedKernel
        (bifunctionInverse (adjointCoord (bifunctionInverse (adjointCoord F)))) u xStar =
      ERealFunction.ballInfEnvelope (convexBifunctionClosedKernel F u) xStar :=
  (doubleInverseAdjoint_closedKernel_eq_biconjugate F hPair u xStar).trans
    (closedKernel_slice_biconjugate_eq_ballInfEnvelope F hF u xStar)

open ERealConvex in
/-- Let `G` be the inverse adjoint of the image-closed convex bifunction `F`.
If the decision and parameter conjugates of `K` and `KStar` recover the sections
and adjoint sections of `F` and `G` respectively, and `F` satisfies the inner-product
equation, the conjugates of `K` recover the inverse and inverse-adjoint pairings of
`F`, and both conjugates of `KStar` recover the original Fenchel pairing of `F`. -/
theorem saddleConjugates_recover_pairings
    (F K KStar : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : IsClosedConvexBifunction F) (hPair : HasInnerProductEquation F)
    (hDecision : ∀ u x, fenchelConjugate (K u) x = F u x)
    (hParameter : ∀ y v, concaveConjugate (fun u => K u y) v = adjointCoord F y v)
    (hDecisionStar : ∀ u x, fenchelConjugate (KStar u) x = bifunctionInverse (adjointCoord F) u x)
    (hParameterStar : ∀ y v, concaveConjugate (fun u => KStar u y) v =
      adjointCoord (bifunctionInverse (adjointCoord F)) y v) :
    (∀ v x, upperSaddleConjugate K v x = concaveConjugate (bifunctionInverse F x) v) ∧
    (∀ v x, lowerSaddleConjugate K v x =
      convexBifunctionClosedKernel (bifunctionInverse (adjointCoord F)) v x) ∧
    (∀ u y, upperSaddleConjugate KStar u y = convexBifunctionClosedKernel F u y) ∧
    ∀ u y, lowerSaddleConjugate KStar u y = convexBifunctionClosedKernel F u y := by
  refine ⟨upperSaddleConjugate_eq_of_section_recovery F K hDecision,
    lowerSaddleConjugate_eq_of_section_recovery F K hParameter, ?_, ?_⟩
  · intro u y
    rw [upperSaddleConjugate_eq_of_section_recovery _ _ hDecisionStar]
    have hInverse : bifunctionInverse (bifunctionInverse (adjointCoord F)) y = adjointCoord F y := by
      funext v
      simp [bifunctionInverse]
    rw [hInverse, ← adjointPairingCoord_eq_concaveConjugate]
    exact (hPair u y).symm
  · intro u y
    rw [lowerSaddleConjugate_eq_of_section_recovery _ _ hParameterStar,
      doubleInverseAdjoint_closedKernel_eq_ballInfEnvelope F hF hPair,
      ballInfEnvelope_closedKernel_slice]

/-- The lower saddle conjugate is finite at the origin when the origin belongs to the relative
interior of each coordinate domain. -/
theorem lowerSaddleConjugate_zero_finite_of_mem_ri
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hu : 0 ∈ intrinsicInterior ℝ (saddleFirstDomain (lowerSaddleConjugate K)))
    (hx : 0 ∈ intrinsicInterior ℝ (saddleSecondDomain (lowerSaddleConjugate K))) :
    lowerSaddleConjugate K 0 0 ≠ ⊤ ∧ lowerSaddleConjugate K 0 0 ≠ ⊥ :=
  ne_top_and_ne_bot_of_mem_saddleDomains
    (intrinsicInterior_subset (𝕜 := ℝ) hu) (intrinsicInterior_subset (𝕜 := ℝ) hx)

/-- At a common origin value of the saddle conjugates the primal minimax and maximin agree.
If the origin lies in both relative interiors, the minimax is finite. -/
theorem minimax_eq_maximin_of_zero_mem_ri
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hAgree :
      (0 ∈ intrinsicInterior ℝ (saddleFirstDomain (lowerSaddleConjugate K)) ∨
        0 ∈ intrinsicInterior ℝ (saddleSecondDomain (lowerSaddleConjugate K))) →
      lowerSaddleConjugate K 0 0 = upperSaddleConjugate K 0 0)
    (hOrigin : 0 ∈ intrinsicInterior ℝ (saddleFirstDomain (lowerSaddleConjugate K)) ∨
      0 ∈ intrinsicInterior ℝ (saddleSecondDomain (lowerSaddleConjugate K))) :
    minimaxValue K = maximinValue K ∧
      ((0 ∈ intrinsicInterior ℝ (saddleFirstDomain (lowerSaddleConjugate K)) ∧
          0 ∈ intrinsicInterior ℝ (saddleSecondDomain (lowerSaddleConjugate K))) →
        minimaxValue K ≠ ⊤ ∧ minimaxValue K ≠ ⊥) :=
  ⟨minimax_eq_maximin_of_zero_conjugates_eq K (hAgree hOrigin), fun hBoth ↦
    minimax_finite_of_lowerSaddleConjugate_zero_finite K
      (lowerSaddleConjugate_zero_finite_of_mem_ri K hBoth.1 hBoth.2)⟩

end Bifunction
