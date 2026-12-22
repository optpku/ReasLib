/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
import ReasLib.Data.EReal.FiniteSum

/-!
# Fenchel–Young equality for finite sums

Suppose a finite sum of proper convex functions satisfies Fenchel–Young equality
at a primal point and a dual vector, and the dual vector splits into parts that
attain the conjugate of the sum as the sum of the individual conjugates.
Then each summand satisfies Fenchel–Young equality at the same primal point and
its corresponding dual part. The individual Fenchel–Young gaps are nonnegative
and sum to zero.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

public section

namespace ERealConvex

/-- An attained conjugate split at a full Fenchel-Young equality forces
Fenchel-Young equality for each summand. -/
theorem fenchelYoungEqualityAt_summands_of_attained_split
    {m n : ℕ}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn Set.univ (f i))
    (hsumProper : ProperConvexFunctionOn Set.univ (fun y ↦ ∑ i, f i y))
    (x xStarE : Fin n → ℝ) (parts : Fin m → Fin n → ℝ)
    (hfullFY : FenchelYoungEqualityAt (fun y ↦ ∑ i, f i y) x xStarE)
    (hsum : ∑ i, parts i = xStarE)
    (hatt : fenchelConjugate (fun y ↦ ∑ i, f i y) xStarE =
      ∑ i, fenchelConjugate (f i) (parts i)) :
    ∀ i : Fin m, FenchelYoungEqualityAt (f i) x (parts i) := by
  -- Compare the full Fenchel-Young equality with the summed Fenchel inequalities and show that
  -- every nonnegative real gap must vanish.
  have hsumFinite :=
    helperForTheorem_23_5_finiteAt_of_fenchelYoungInequality
      (f := fun y ↦ ∑ i, f i y) hsumProper x xStarE (le_of_eq hfullFY)
  have hconjSum_ne_top :
      fenchelConjugate (fun y ↦ ∑ i, f i y) xStarE ≠ (⊤ : EReal) := by
    intro htop
    unfold FenchelYoungEqualityAt at hfullFY
    rw [htop, EReal.add_top_of_ne_bot hsumFinite.2] at hfullFY
    exact EReal.coe_ne_top _ hfullFY.symm
  have hsumConj_ne_top :
      (∑ i, fenchelConjugate (f i) (parts i)) ≠ (⊤ : EReal) := by
    simpa [hatt] using hconjSum_ne_top
  have hfi_ne_bot : ∀ i : Fin m, f i x ≠ (⊥ : EReal) := by
    intro i
    exact (hproper i).2.2 x (by simp)
  have hconj_ne_bot :
      ∀ i : Fin m, fenchelConjugate (f i) (parts i) ≠ (⊥ : EReal) := by
    intro i
    obtain ⟨z0, r0, hz0⟩ :=
      properConvexFunctionOn_exists_finite_point (n := n) (f := f i) (hproper i)
    have hExists : ∃ z : Fin n → ℝ, f i z ≠ (⊤ : EReal) := by
      refine ⟨z0, ?_⟩
      rw [hz0]
      simp
    exact fenchelConjugate_ne_bot_of_exists_ne_top (n := n) (f := f i) hExists (parts i)
  have hconj_ne_top :
      ∀ i : Fin m, fenchelConjugate (f i) (parts i) ≠ (⊤ : EReal) := by
    intro i htop
    exact hsumConj_ne_top
      (sum_eq_top_of_term_top
        (s := (Finset.univ : Finset (Fin m)))
        (f := fun j : Fin m ↦ fenchelConjugate (f j) (parts j))
        (i := i) (by simp) htop
        (by
          intro j hj
          exact hconj_ne_bot j))
  have hfi_ne_top : ∀ i : Fin m, f i x ≠ (⊤ : EReal) := by
    have hsumx_ne_top : (∑ i, f i x) ≠ (⊤ : EReal) := hsumFinite.1
    intro i htop
    exact hsumx_ne_top
      (sum_eq_top_of_term_top
        (s := (Finset.univ : Finset (Fin m)))
        (f := fun j : Fin m ↦ f j x)
        (i := i) (by simp) htop
        (by
          intro j hj
          exact hfi_ne_bot j))
  have hgap_nonneg :
      ∀ i : Fin m,
        0 ≤
          (f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal -
            dotProduct x (parts i) := by
    intro i
    have hfenchel := (fenchelYoung_and_eq_iff_subgradient (f i) (hproper i) x (parts i)).1
    have hreal_le :
        dotProduct x (parts i) ≤
          (f i x + fenchelConjugate (f i) (parts i)).toReal := by
      simpa using
        EReal.toReal_le_toReal hfenchel (EReal.coe_ne_bot _)
          (EReal.add_ne_top (hfi_ne_top i) (hconj_ne_top i))
    have hadd_toReal :
        (f i x + fenchelConjugate (f i) (parts i)).toReal =
          (f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal :=
      EReal.toReal_add (hfi_ne_top i) (hfi_ne_bot i) (hconj_ne_top i) (hconj_ne_bot i)
    linarith [hreal_le]
  have hsum_fx_real :
      (∑ i, f i x) = ((((∑ i, (f i x).toReal) : ℝ)) : EReal) := by
    calc
      (∑ i, f i x) = ∑ i, (((f i x).toReal : ℝ) : EReal) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (EReal.coe_toReal (hfi_ne_top i) (hfi_ne_bot i)).symm
      _ = ((((∑ i, (f i x).toReal) : ℝ)) : EReal) := by
        symm
        exact EReal.coe_finsetSum (s := Finset.univ) (f := fun i : Fin m ↦ (f i x).toReal)
  have hsum_conj_real :
      (∑ i, fenchelConjugate (f i) (parts i)) =
        ((((∑ i, (fenchelConjugate (f i) (parts i)).toReal) : ℝ)) : EReal) := by
    calc
      (∑ i, fenchelConjugate (f i) (parts i)) =
          ∑ i, ((((fenchelConjugate (f i) (parts i)).toReal : ℝ)) : EReal) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (EReal.coe_toReal (hconj_ne_top i) (hconj_ne_bot i)).symm
      _ = ((((∑ i, (fenchelConjugate (f i) (parts i)).toReal) : ℝ)) : EReal) := by
        symm
        exact EReal.coe_finsetSum (s := Finset.univ)
          (f := fun i : Fin m ↦ (fenchelConjugate (f i) (parts i)).toReal)
  have hsum_eq_dot :
      (∑ i, (f i x).toReal) + (∑ i, (fenchelConjugate (f i) (parts i)).toReal) =
        ∑ i, dotProduct x (parts i) := by
    have hsumEqEReal :
        ((((∑ i, (f i x).toReal) + ∑ i, (fenchelConjugate (f i) (parts i)).toReal : ℝ))
            : EReal) =
          ((((∑ i, dotProduct x (parts i) : ℝ)) : ℝ) : EReal) := by
      calc
        ((((∑ i, (f i x).toReal) + ∑ i, (fenchelConjugate (f i) (parts i)).toReal : ℝ))
            : EReal) =
            (∑ i, f i x) + (∑ i, fenchelConjugate (f i) (parts i)) := by
              rw [hsum_fx_real, hsum_conj_real]
              simp [EReal.coe_add]
        _ = (fun y ↦ ∑ i, f i y) x + fenchelConjugate (fun y ↦ ∑ i, f i y) xStarE := by
              simp [hatt]
        _ = ((dotProduct x xStarE : ℝ) : EReal) := by
              simpa [FenchelYoungEqualityAt] using hfullFY
        _ = ((((∑ i, dotProduct x (parts i) : ℝ)) : ℝ) : EReal) := by
              have hdot :
                  dotProduct x xStarE = ∑ i, dotProduct x (parts i) := by
                calc
                  dotProduct x xStarE = dotProduct x (∑ i, parts i) := by
                    rw [hsum]
                  _ = ∑ i, dotProduct x (parts i) := by
                        simpa using
                          (dotProduct_sum (u := x) (s := (Finset.univ : Finset (Fin m)))
                            (v := fun i : Fin m ↦ parts i))
              simp [hdot]
    exact_mod_cast hsumEqEReal
  have hgap_sum_zero :
      ∑ i, ((f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal -
        dotProduct x (parts i)) = 0 := by
    calc
      ∑ i,
          ((f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal -
            dotProduct x (parts i)) =
          (∑ i, (f i x).toReal) + (∑ i, (fenchelConjugate (f i) (parts i)).toReal) -
            ∑ i, dotProduct x (parts i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 0 := by
            linarith [hsum_eq_dot]
  have hgap_zero :
      ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal -
          dotProduct x (parts i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun i : Fin m ↦
        (f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal -
          dotProduct x (parts i))
      (by intro i hi; exact hgap_nonneg i)).1 hgap_sum_zero
  intro i
  have hrealEq :
      (f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal =
        dotProduct x (parts i) := by
    linarith [hgap_zero i (by simp)]
  have hEqEReal :
      f i x + fenchelConjugate (f i) (parts i) =
        ((dotProduct x (parts i) : ℝ) : EReal) := by
    calc
      f i x + fenchelConjugate (f i) (parts i) =
          ((((f i x).toReal + (fenchelConjugate (f i) (parts i)).toReal : ℝ)) : EReal) := by
            rw [(EReal.coe_toReal (hfi_ne_top i) (hfi_ne_bot i)).symm]
            rw [(EReal.coe_toReal (hconj_ne_top i) (hconj_ne_bot i)).symm]
            simp [EReal.coe_add]
      _ = ((dotProduct x (parts i) : ℝ) : EReal) := by
            exact_mod_cast hrealEq
  simpa [FenchelYoungEqualityAt] using hEqEReal

end ERealConvex
