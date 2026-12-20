/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure.Operations
import ReasLib.Analysis.Convex.EffectiveDomain
import Mathlib.Data.Fintype.EquivFin

/-!
# Mixed domain qualifications for finite sums

Split a finite family of proper convex functions at an index `k`. Suppose a
point belongs to every effective domain before `k` and to the relative
interior of every effective domain from `k` onward. Then both partial
sums are proper convex functions, and a point lies in the effective domain
of the first sum and in the relative interior of the effective domain of
the second.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 20.
-/

public section

open scoped BigOperators

namespace ERealConvex

/-- A common point of the head domains and tail relative interiors yields a point
in the domain of the filtered head sum and the relative interior of the
domain of the filtered tail sum. -/
lemma exists_dom_ri_of_qualified_filtered_sums
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // k ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    ∃ x0 : Fin n → ℝ,
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ))
          (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) ∧
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm x0 ∈
        euclideanRelativeInterior n
          ((fun a : Fin n → ℝ => WithLp.toLp 2 a) ''
            (effectiveDomain (Set.univ : Set (Fin n → ℝ))
              (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x))) := by
  classical
  obtain ⟨x, hxHead, hxTail⟩ := hdom_ri
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  let J := {i : Fin m // i.val < k}
  let K := {i : Fin m // k ≤ i.val}
  let j := Fintype.equivFin J
  let l := Fintype.equivFin K
  let head : Fin (Fintype.card J) → (Fin n → ℝ) → EReal := fun i => f (j.symm i).val
  let tail : Fin (Fintype.card K) → (Fin n → ℝ) → EReal := fun i => f (l.symm i).val
  have reindex (P : Fin m → Prop) [DecidablePred P]
      (a : {i // P i} ≃ Fin (Fintype.card {i // P i})) :
      (fun y => ∑ i, f (a.symm i).val y) =
        (fun y => ∑ i ∈ Finset.univ.filter P, f i y) := by
    funext y
    rw [← Finset.sum_subtype_eq_sum_filter]
    simpa using (Fintype.sum_equiv a (fun i => f i.val y)
      (fun i => f (a.symm i).val y) (by intro i; simp)).symm
  have hhead := reindex (fun i => i.val < k) j
  have htail := reindex (fun i => k ≤ i.val) l
  have himage (g : (Fin n → ℝ) → EReal) :
      e.symm '' effectiveDomain Set.univ g =
        WithLp.ofLp ⁻¹' effectiveDomain Set.univ g :=
    e.symm.image_eq_preimage_symm _
  refine ⟨e x, ?_, ?_⟩
  · rw [← hhead, effectiveDomain_univ_eq_effective_domain,
      effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot head
        (fun i y => (hproper (j.symm i).val).2.2 y (Set.mem_univ y))]
    exact Set.mem_iInter.mpr fun i =>
      (effectiveDomain_univ_eq_effective_domain (head i)) ▸
        Set.mem_iInter.mp hxHead (j.symm i)
  · change e.symm (e x) ∈ euclideanRelativeInterior n (e.symm '' _)
    rw [e.symm_apply_apply, ← htail]
    have hxri : x ∈ ⋂ i, euclideanRelativeInterior n
        (e.symm '' effectiveDomain Set.univ (tail i)) :=
      Set.mem_iInter.mpr fun i => by
        rw [himage]
        exact Set.mem_iInter.mp hxTail (l.symm i)
    rw [ri_effectiveDomain_sum_eq_iInter (f := tail)
      (fun i => hproper (l.symm i).val) ⟨x, hxri⟩]
    exact hxri

/-- Under the common head-domain and tail-relative-interior qualification, both
filtered sums of proper convex functions are proper and share a point in the
head domain and the relative interior of the tail domain. -/
lemma proper_filtered_sums_and_dom_ri
    {n m k : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i.1 < k},
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // k ≤ i.1},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x) ∧
      (∃ x0 : Fin n → ℝ,
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ))
            (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i x) ∧
          (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm x0 ∈
            euclideanRelativeInterior n
              ((fun a : Fin n → ℝ => WithLp.toLp 2 a) ''
                (effectiveDomain (Set.univ : Set (Fin n → ℝ))
                  (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), f i x)))) := by
  classical
  obtain ⟨x, hxHead, hxTail⟩ := exists_dom_ri_of_qualified_filtered_sums f hproper hdom_ri
  have properOfFilter (P : Fin m → Prop) [DecidablePred P]
      (hx : x ∈ effectiveDomain Set.univ (fun y => ∑ i ∈ Finset.univ.filter P, f i y)) :
      ProperConvexFunctionOn Set.univ (fun y => ∑ i ∈ Finset.univ.filter P, f i y) := by
    let a := Fintype.equivFin {i // P i}
    have hsum : (fun y => ∑ j, f (a.symm j).val y) =
        (fun y => ∑ i ∈ Finset.univ.filter P, f i y) := by
      funext y
      rw [← Finset.sum_subtype_eq_sum_filter]
      simpa using (Fintype.sum_equiv a (fun i => f i.val y)
        (fun j => f (a.symm j).val y) (by intro i; simp)).symm
    rw [← hsum] at hx ⊢
    exact properConvexFunctionOn_sum_of_exists_ne_top
      (fun i => hproper (a.symm i).val) ⟨x, mem_effectiveDomain_imp_ne_top hx⟩
  have hxTailDom := (euclideanRelativeInterior_subset_closure n _).1 hxTail
  obtain ⟨y, hy, heq⟩ := hxTailDom
  have hyx : y = x := WithLp.toLp_injective 2 heq
  exact ⟨properOfFilter _ hxHead, properOfFilter _ (hyx ▸ hy), x, hxHead, hxTail⟩

end ERealConvex
