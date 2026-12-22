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
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Data.EReal.IndependentSum
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
import Mathlib.Tactic.Linarith

/-!
# Conjugates and subgradients of separable sums

For a finite family of proper convex extended-real functions of one real
variable, the Fenchel conjugate of their separable sum is the sum of their
individual conjugates evaluated at the corresponding dual coordinates.
The scalar functions are lifted to one-dimensional coordinate spaces to use
the coordinate Fenchel conjugate.

When the separable sum and its summands are proper convex functions, a vector
is a Euclidean subgradient of the sum exactly when each of its coordinates
belongs to the scalar subdifferential at the corresponding primal coordinate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970).
-/

@[expose] public section

open scoped Matrix

namespace ERealConvex

/-- The one-dimensional lift of a scalar `EReal`-valued function, viewed as a function on
`ℝ^1`. -/
noncomputable def scalarCoordinateLift (φ : ℝ → EReal) : (Fin 1 → ℝ) → EReal :=
  fun x ↦ φ (x 0)

/-- The sum of the one-dimensional Fenchel conjugates of the coordinate functions in a separable
family. -/
noncomputable def separableConjugateSum {n : ℕ} (fFamily : Fin n → ℝ → EReal) :
    (Fin n → ℝ) → EReal :=
  fun xStar ↦
    ∑ i, fenchelConjugate (scalarCoordinateLift (fFamily i)) (fun _ : Fin 1 ↦ xStar i)

/-- The graph of the subdifferential of a scalar convex function, encoded through its lift to
`ℝ^1`. -/
def scalarSubdifferentialGraph (φ : ℝ → EReal) : Set (ℝ × ℝ) :=
  {p |
    dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 ↦ p.2) ∈
      subgradientInequalitySet (scalarCoordinateLift φ) (fun _ : Fin 1 ↦ p.1)}

/-- The Fenchel conjugate of a finite separable sum is the sum of the one-dimensional
conjugates. Properness of the coordinate functions is used only to rule out `⊥` when
distributing negation across the finite sum. -/
lemma fenchelConjugate_separableSum {n : ℕ}
    (fFamily : Fin n → ℝ → EReal)
    (hfFamily_proper :
      ∀ j : Fin n,
        ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (scalarCoordinateLift (fFamily j)))
    (xStar : Fin n → ℝ) :
    fenchelConjugate (separableSum fFamily) xStar =
      separableConjugateSum fFamily xStar := by
  classical
  let e : (Fin n → ℝ) ≃ (∀ i : Fin n, Fin 1 → ℝ) :=
    { toFun := fun x i _ ↦ x i
      invFun := fun x i ↦ x i 0
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        funext i j
        fin_cases j
        rfl }
  have hpointwise (x : Fin n → ℝ) :
      (((dotProduct x xStar : ℝ) : EReal) - separableSum fFamily x) =
        ∑ i : Fin n,
          ((((e x i) ⬝ᵥ (fun _ : Fin 1 ↦ xStar i) : ℝ) : EReal) -
            scalarCoordinateLift (fFamily i) (e x i)) := by
    have hnotbot : ∀ i ∈ (Finset.univ : Finset (Fin n)), fFamily i (x i) ≠ (⊥ : EReal) := by
      intro i hi
      exact (hfFamily_proper i).2.2 (fun _ : Fin 1 ↦ x i) (by simp)
    have hcoe :
        (((∑ i : Fin n, x i * xStar i : ℝ)) : EReal) =
          ∑ i : Fin n, (((x i * xStar i : ℝ) : EReal)) := by
      exact
        EReal.coe_finsetSum
          (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ x i * xStar i)
    have hneg :
        -(∑ i : Fin n, fFamily i (x i)) = ∑ i : Fin n, -(fFamily i (x i)) :=
      EReal.neg_finset_sum (s := (Finset.univ : Finset (Fin n)))
        (b := fun i ↦ fFamily i (x i)) hnotbot
    rw [separableSum, dotProduct, hcoe]
    simp only [sub_eq_add_neg, hneg, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [e, scalarCoordinateLift, dotProduct]
  rw [fenchelConjugate_eq_iSup]
  change iSup (fun x : Fin n → ℝ ↦
      (((dotProduct x xStar : ℝ) : EReal) - separableSum fFamily x)) = _
  calc
    iSup (fun x : Fin n → ℝ ↦
        (((dotProduct x xStar : ℝ) : EReal) - separableSum fFamily x)) =
        iSup (fun x : ∀ i : Fin n, Fin 1 → ℝ ↦
          ∑ i : Fin n,
            ((((x i) ⬝ᵥ (fun _ : Fin 1 ↦ xStar i) : ℝ) : EReal) -
              scalarCoordinateLift (fFamily i) (x i))) := by
          refine Equiv.iSup_congr e ?_
          intro x
          exact (hpointwise x).symm
    _ = ∑ i : Fin n,
          iSup (fun xi : Fin 1 → ℝ ↦
            (((xi ⬝ᵥ (fun _ : Fin 1 ↦ xStar i) : ℝ) : EReal) -
              scalarCoordinateLift (fFamily i) xi)) := by
          exact EReal.iSup_fin_sum (fun i xi ↦
              (((xi ⬝ᵥ (fun _ : Fin 1 ↦ xStar i) : ℝ) : EReal) -
                scalarCoordinateLift (fFamily i) xi))
    _ = separableConjugateSum fFamily xStar := by
          simp only [separableConjugateSum, fenchelConjugate_eq_iSup]

/-- For a proper separable objective, the Euclidean subgradient condition is exactly the
coordinatewise scalar subgradient condition. -/
theorem euclideanSubgradient_separableSum_iff {n : ℕ}
    (fFamily : Fin n → ℝ → EReal)
    (hfProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (separableSum fFamily))
    (hfFamily_proper :
      ∀ j : Fin n,
        ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (scalarCoordinateLift (fFamily j)))
    (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt (separableSum fFamily) x xStar ↔
      ∀ j : Fin n, (x j, xStar j) ∈ scalarSubdifferentialGraph (fFamily j) := by
  classical
  let fStar : Fin n → EReal := fun i ↦
    fenchelConjugate (scalarCoordinateLift (fFamily i)) (fun _ : Fin 1 ↦ xStar i)
  have hconj :
      fenchelConjugate (separableSum fFamily) xStar = ∑ i, fStar i := by
    simpa [fStar, separableConjugateSum] using
      fenchelConjugate_separableSum fFamily hfFamily_proper xStar
  constructor
  · intro hsub
    have hfullFY :
        FenchelYoungEqualityAt (separableSum fFamily) x xStar :=
      ((euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
        (separableSum fFamily) hfProper x xStar).1.out 1 4).1 hsub
    have hsumFinite :=
      helperForTheorem_23_5_finiteAt_of_euclideanSubgradient
        (separableSum fFamily) hfProper x xStar hsub
    have hfi_ne_bot : ∀ i : Fin n, fFamily i (x i) ≠ (⊥ : EReal) := by
      intro i
      exact (hfFamily_proper i).2.2 (fun _ : Fin 1 ↦ x i) (by simp)
    have hfi_ne_top : ∀ i : Fin n, fFamily i (x i) ≠ (⊤ : EReal) := by
      intro i htop
      exact hsumFinite.1
        (sum_eq_top_of_term_top
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun j : Fin n ↦ fFamily j (x j))
          (i := i) (by simp) htop
          (by intro j hj; exact hfi_ne_bot j))
    have hfStar_ne_bot : ∀ i : Fin n, fStar i ≠ (⊥ : EReal) := by
      intro i
      obtain ⟨z0, r0, hz0⟩ :=
        properConvexFunctionOn_exists_finite_point
          (n := 1) (f := scalarCoordinateLift (fFamily i)) (hfFamily_proper i)
      exact fenchelConjugate_ne_bot_of_exists_ne_top 1 (scalarCoordinateLift (fFamily i))
        ⟨z0, by rw [hz0]; simp⟩ (fun _ : Fin 1 ↦ xStar i)
    have hfullStar_ne_top :
        fenchelConjugate (separableSum fFamily) xStar ≠ (⊤ : EReal) := by
      intro htop
      rw [FenchelYoungEqualityAt] at hfullFY
      have hleftTop :
          separableSum fFamily x +
              fenchelConjugate (separableSum fFamily) xStar = (⊤ : EReal) := by
        rw [htop]
        exact EReal.add_top_of_ne_bot hsumFinite.2
      exact EReal.coe_ne_top (dotProduct x xStar) (hfullFY.symm.trans hleftTop)
    have hsumStar_ne_top : (∑ i, fStar i) ≠ (⊤ : EReal) := by
      simpa [hconj] using hfullStar_ne_top
    have hfStar_ne_top : ∀ i : Fin n, fStar i ≠ (⊤ : EReal) := by
      intro i htop
      exact hsumStar_ne_top
        (sum_eq_top_of_term_top
          (s := (Finset.univ : Finset (Fin n))) (f := fStar)
          (i := i) (by simp) htop
          (by intro j hj; exact hfStar_ne_bot j))
    have hgap_nonneg : ∀ i : Fin n,
        0 ≤ (fFamily i (x i)).toReal + (fStar i).toReal - x i * xStar i := by
      intro i
      have hfenchel := (fenchelYoung_and_eq_iff_subgradient (scalarCoordinateLift (fFamily i))
        (hfFamily_proper i) (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i)).1
      have hreal_le :
          x i * xStar i ≤
            (fFamily i (x i) + fStar i).toReal := by
        simpa only [scalarCoordinateLift, fStar, dotProduct, Fin.sum_univ_one,
          EReal.toReal_coe] using
          EReal.toReal_le_toReal hfenchel (EReal.coe_ne_bot _)
            (EReal.add_ne_top (hfi_ne_top i) (hfStar_ne_top i))
      have hadd_toReal :
          (fFamily i (x i) + fStar i).toReal =
            (fFamily i (x i)).toReal + (fStar i).toReal :=
        EReal.toReal_add (hfi_ne_top i) (hfi_ne_bot i)
          (hfStar_ne_top i) (hfStar_ne_bot i)
      rw [hadd_toReal] at hreal_le
      linarith
    have hsum_fx_real :
        separableSum fFamily x =
          ((((∑ i, (fFamily i (x i)).toReal) : ℝ)) : EReal) := by
      rw [separableSum]
      calc
        (∑ i, fFamily i (x i)) =
            ∑ i, ((((fFamily i (x i)).toReal : ℝ)) : EReal) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (EReal.coe_toReal (hfi_ne_top i) (hfi_ne_bot i)).symm
        _ = ((((∑ i, (fFamily i (x i)).toReal) : ℝ)) : EReal) := by
              symm
              exact EReal.coe_finsetSum (s := Finset.univ)
                (f := fun i : Fin n ↦ (fFamily i (x i)).toReal)
    have hsum_star_real :
        (∑ i, fStar i) = ((((∑ i, (fStar i).toReal) : ℝ)) : EReal) := by
      calc
        (∑ i, fStar i) = ∑ i, ((((fStar i).toReal : ℝ)) : EReal) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (EReal.coe_toReal (hfStar_ne_top i) (hfStar_ne_bot i)).symm
        _ = ((((∑ i, (fStar i).toReal) : ℝ)) : EReal) := by
          symm
          exact EReal.coe_finsetSum (s := Finset.univ)
            (f := fun i : Fin n ↦ (fStar i).toReal)
    have hsum_eq_dot :
        (∑ i, (fFamily i (x i)).toReal) + (∑ i, (fStar i).toReal) =
          ∑ i, x i * xStar i := by
      have hEqEReal :
          (((∑ i, (fFamily i (x i)).toReal) + ∑ i, (fStar i).toReal : ℝ) : EReal) =
            (((∑ i, x i * xStar i : ℝ)) : EReal) := by
        calc
          (((∑ i, (fFamily i (x i)).toReal) + ∑ i, (fStar i).toReal : ℝ) : EReal) =
              separableSum fFamily x + ∑ i, fStar i := by
                rw [hsum_fx_real, hsum_star_real]
                simp [EReal.coe_add]
          _ = separableSum fFamily x +
                fenchelConjugate (separableSum fFamily) xStar := by
                rw [hconj]
          _ = ((dotProduct x xStar : ℝ) : EReal) := by
                simpa [FenchelYoungEqualityAt] using hfullFY
          _ = (((∑ i, x i * xStar i : ℝ)) : EReal) := by
                simp [dotProduct]
      exact_mod_cast hEqEReal
    have hgap_sum_zero :
        ∑ i, ((fFamily i (x i)).toReal + (fStar i).toReal - x i * xStar i) = 0 := by
      calc
        ∑ i, ((fFamily i (x i)).toReal + (fStar i).toReal - x i * xStar i) =
            (∑ i, (fFamily i (x i)).toReal) + (∑ i, (fStar i).toReal) -
              ∑ i, x i * xStar i := by
                simp [Finset.sum_add_distrib,
                  sub_eq_add_neg, add_left_comm, add_comm]
        _ = 0 := by linarith
    have hgap_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (fFamily i (x i)).toReal + (fStar i).toReal - x i * xStar i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ)
        (f := fun i : Fin n ↦
          (fFamily i (x i)).toReal + (fStar i).toReal - x i * xStar i)
        (by intro i hi; exact hgap_nonneg i)).1 hgap_sum_zero
    intro i
    have hrealEq :
        (fFamily i (x i)).toReal + (fStar i).toReal = x i * xStar i := by
      linarith [hgap_zero i (by simp)]
    have hscalarFY :
        FenchelYoungEqualityAt (scalarCoordinateLift (fFamily i))
          (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i) := by
      rw [FenchelYoungEqualityAt]
      change fFamily i (x i) + fStar i = _
      calc
        fFamily i (x i) + fStar i =
            ((((fFamily i (x i)).toReal + (fStar i).toReal : ℝ)) : EReal) := by
              rw [(EReal.coe_toReal (hfi_ne_top i) (hfi_ne_bot i)).symm]
              rw [(EReal.coe_toReal (hfStar_ne_top i) (hfStar_ne_bot i)).symm]
              simp [EReal.coe_add]
        _ = ((dotProduct (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i) : ℝ) : EReal) := by
              simp [dotProduct, hrealEq]
    have hscalarSub :
        IsEuclideanSubgradientAt (scalarCoordinateLift (fFamily i))
          (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i) :=
      ((euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
        (scalarCoordinateLift (fFamily i)) (hfFamily_proper i)
        (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i)).1.out 4 1).1 hscalarFY
    simpa [scalarSubdifferentialGraph, IsEuclideanSubgradientAt] using hscalarSub
  · intro hcoord
    have hscalarFY : ∀ i : Fin n,
        FenchelYoungEqualityAt (scalarCoordinateLift (fFamily i))
          (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i) := by
      intro i
      have hscalarSub :
          IsEuclideanSubgradientAt (scalarCoordinateLift (fFamily i))
            (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i) := by
        simpa [scalarSubdifferentialGraph, IsEuclideanSubgradientAt] using hcoord i
      exact ((euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
        (scalarCoordinateLift (fFamily i)) (hfFamily_proper i)
        (fun _ : Fin 1 ↦ x i) (fun _ : Fin 1 ↦ xStar i)).1.out 1 4).1 hscalarSub
    have hfullFY :
        FenchelYoungEqualityAt (separableSum fFamily) x xStar := by
      change _ + fenchelConjugate (separableSum fFamily) xStar = _
      rw [hconj]
      change (∑ i, fFamily i (x i)) + ∑ i, fStar i = _
      calc
        (∑ i, fFamily i (x i)) + ∑ i, fStar i =
            ∑ i, (fFamily i (x i) + fStar i) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ i, (((x i * xStar i : ℝ) : EReal)) := by
              apply Finset.sum_congr rfl
              intro i hi
              simpa [FenchelYoungEqualityAt, scalarCoordinateLift, fStar, dotProduct] using
                hscalarFY i
        _ = ((dotProduct x xStar : ℝ) : EReal) := by
              rw [dotProduct]
              symm
              exact EReal.coe_finsetSum
                (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ x i * xStar i)
    exact ((euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
      (separableSum fFamily) hfProper x xStar).1.out 4 1).1 hfullFY

end ERealConvex
