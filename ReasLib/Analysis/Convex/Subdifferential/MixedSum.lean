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

public import ReasLib.Analysis.Convex.Conjugate.MixedSum
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoungSum
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
import Mathlib.Data.Fintype.Sort
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import ReasLib.Analysis.Convex.Function.Pointwise

/-!
# Subdifferential sum rule with polyhedral summands

The subdifferential of a finite sum of proper convex functions on a real
coordinate space is the Minkowski sum of their subdifferentials at each point,
provided there is a common point in the effective domains of the designated
polyhedral summands and in the relative interiors of the other effective domains.

To split a subgradient of the sum, the proof uses an attained infimal convolution
formula for the conjugate of the sum. Fenchel–Young equality then gives a
subgradient of each summand. For the reverse inclusion, the individual
supporting inequalities add to a supporting inequality for the sum.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

public section

open scoped Pointwise

namespace ERealConvex

/-- The subdifferential of a finite sum is the Minkowski sum of the subdifferentials
when a common point belongs to the domains of the designated polyhedral functions
and to the relative interiors of all remaining domains. -/
theorem subgradientInequalitySet_sum_of_mixed_domains {m n : ℕ}
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (I : Set (Fin m)) (hpoly : ∀ i ∈ I, IsPolyhedralConvexFunction n (f i))
    (hqual : ∃ z, (∀ i ∈ I, z ∈ effectiveDomain Set.univ (f i)) ∧
      ∀ i ∉ I, z ∈ intrinsicInterior ℝ (effectiveDomain Set.univ (f i)))
    (x : Fin n → ℝ) :
    subgradientInequalitySet (fun y ↦ ∑ i, f i y) x = ∑ i, subgradientInequalitySet (f i) x := by
  classical
  obtain ⟨z, hz, hri⟩ := hqual
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hm : m = 0
    · subst m
      have hzero : p = 0 := by
        ext i
        let e : Fin n → ℝ := Pi.single i 1
        have hle : ((p e : ℝ) : EReal) ≤ 0 := by simpa [e] using hp (x + e)
        have hneg : ((-p e : ℝ) : EReal) ≤ 0 := by
          simpa [e, sub_eq_add_neg, add_assoc] using hp (x - e)
        have h₁ : p e ≤ 0 := by exact_mod_cast hle
        have h₂ : -p e ≤ 0 := by exact_mod_cast hneg
        simpa [e] using le_antisymm h₁ (neg_nonpos.mp h₂)
      simp [hzero]
    let s := I.toFinset
    let e : Fin (s.card + sᶜ.card) ≃ Fin m :=
      finSumFinEquiv.symm.trans (finSumEquivOfFinset (s := s) rfl rfl)
    have hprefix (i : Fin (s.card + sᶜ.card)) : e i ∈ I ↔ i.val < s.card := by
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · have h : s.orderEmbOfFin rfl j ∈ I := I.mem_toFinset.mp (s.orderEmbOfFin_mem rfl j)
        simpa [e] using (iff_of_true h j.isLt)
      · have h : sᶜ.orderEmbOfFin rfl j ∉ I := by
          exact fun hj ↦ (Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl j)) (I.mem_toFinset.mpr hj)
        simp [e, h]
    let g := fun i ↦ f (e i)
    have hsum (y) : ∑ i, g i y = ∑ i, f i y := e.sum_comp (fun i ↦ f i y)
    have hpos : 0 < s.card + sᶜ.card := by
      have h := Fintype.card_congr e
      simp only [Fintype.card_fin] at h
      omega
    obtain ⟨hconv, attain⟩ := conjugate_sum_eq_infConv_attained_of_polyhedral_prefix
      g (Nat.le_add_right ..) hpos (fun i hi ↦ hpoly (e i) ((hprefix i).2 hi))
      (fun i ↦ hproper (e i)) (by
        refine ⟨WithLp.toLp 2 z, Set.mem_iInter.mpr ?_, Set.mem_iInter.mpr ?_⟩
        · intro i
          exact hz _ ((hprefix i).2 i.property)
        · intro i
          let φ := EuclideanSpace.equiv (Fin n) ℝ
          have hi := hri (e i) (fun h ↦ (Nat.not_lt_of_ge i.property) ((hprefix i).1 h))
          rw [← euclideanRelativeInterior_fin_eq_intrinsicInterior] at hi
          have hpre := φ.toEquiv.image_symm_eq_preimage (effectiveDomain Set.univ (g i))
          change φ.symm z ∈ euclideanRelativeInterior n (φ.toEquiv ⁻¹' effectiveDomain Set.univ (g i))
          rw [← hpre]
          exact mem_euclideanRelativeInterior_fin_iff.mp hi)
    let q := (dotProductEquiv ℝ (Fin n)).symm p
    obtain ⟨u, hu, hv⟩ := attain q
    let parts := fun i ↦ u (e.symm i)
    have hparts : ∑ i, parts i = q := (e.symm.sum_comp u).trans hu
    have hAtt : fenchelConjugate (fun y ↦ ∑ i, f i y) q =
        ∑ i, fenchelConjugate (f i) (parts i) := by
      rw [← funext hsum]
      apply ((congrFun hconv q).trans hv).trans
      simpa [parts, g] using e.sum_comp (fun i ↦ fenchelConjugate (f i) (parts i))
    have hsumProper := properConvexFunctionOn_sum_of_exists_ne_top hproper
      ⟨z, EReal.finset_sum_ne_top _ _ (by
        intro i _
        apply mem_effectiveDomain_imp_ne_top
        by_cases hi : i ∈ I
        · exact hz i hi
        · exact intrinsicInterior_subset (hri i hi))⟩
    have hfull : FenchelYoungEqualityAt (fun y ↦ ∑ i, f i y) x q :=
      (fenchelYoung_and_eq_iff_subgradient _ hsumProper x q).2.mpr (by simpa [q] using hp)
    have hfy := fenchelYoungEqualityAt_summands_of_attained_split f hproper hsumProper
      x q parts hfull hparts hAtt
    apply (Set.mem_fintype_sum _ _).mpr
    refine ⟨fun i ↦ dotProductEquiv ℝ (Fin n) (parts i),
      fun i ↦ (fenchelYoung_and_eq_iff_subgradient _ (hproper i) x _).2.mp (hfy i), ?_⟩
    simp [← map_sum, hparts, q]
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (Set.mem_fintype_sum _ _).mp hp
    intro y
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hu i y)
    simpa only [Finset.sum_add_distrib, ← EReal.coe_finsetSum, LinearMap.sum_apply] using h

end ERealConvex
