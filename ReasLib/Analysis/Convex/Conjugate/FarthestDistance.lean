/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Norm
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.Conjugate.FamilySupremum
import ReasLib.Analysis.Convex.Distance
import ReasLib.Data.EReal.FiniteSum

/-!
# Fenchel conjugate of the farthest-distance function

For finitely many centers in a real coordinate space, the farthest-distance
function takes the maximum of the sup-norm distances to the centers. Its
Fenchel conjugate at a given dual vector minimizes a weighted sum of pairings
with the centers. The dual vectors lie in the closed ℓ¹ unit ball, and their
barycenter under the same weights must equal the given vector. The infimum
is attained whenever the constraints are feasible.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped BigOperators

namespace ERealConvex

/-- For a nonempty finite family of centers `a`, the Fenchel conjugate of the pointwise
maximum of the coordinate sup-norm distances to the centers is the infimum of the
weighted pairings with the centers. The dual components lie in the closed ℓ¹ unit ball
and have barycenter `xStar` under nonnegative weights summing to one. The infimum is
attained whenever the set of feasible objective values is nonempty. -/
theorem fenchelConjugate_sSup_norm_sub_points_eq_sInf {n m : ℕ} (a : Fin m → Fin n → ℝ)
    (hm : 0 < m) :
    let f : (Fin n → ℝ) → EReal :=
      fun x => sSup (Set.range fun i : Fin m => ((‖x - a i‖ : ℝ) : EReal))
    ∀ xStar : Fin n → ℝ,
      let S : Set EReal :=
        {r |
          ∃ (lam : Fin m → ℝ) (xStar_i : Fin m → Fin n → ℝ),
            (∀ i, 0 ≤ lam i) ∧
              (∑ i, lam i) = 1 ∧
                (∑ i, (lam i) • (xStar_i i)) = xStar ∧
                  (∀ i, l1Norm (xStar_i i) ≤ (1 : ℝ)) ∧
                    r = ((∑ i, lam i * (dotProduct (a i) (xStar_i i) : ℝ) : ℝ) : EReal)}
      fenchelConjugate f xStar = sInf S ∧ (S.Nonempty → ∃ r, r ∈ S ∧ sInf S = r) := by
  classical
  intro f xStar S
  let f_i : Fin m → (Fin n → ℝ) → EReal := fun i x => ((‖x - a i‖ : ℝ) : EReal)
  let S0 : Set EReal :=
    {r |
      ∃ (lam : Fin m → ℝ) (xStar_i : Fin m → Fin n → ℝ),
        (∀ i, 0 ≤ lam i) ∧
          (∑ i, lam i) = 1 ∧
            (∑ i, (lam i) • (xStar_i i)) = xStar ∧
              r = ∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i)}
  have hconj (i : Fin m) (p : Fin n → ℝ) :
      fenchelConjugate (f_i i) p =
        (if l1Norm p ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
          ((dotProduct (a i) p : ℝ) : EReal) :=
    congrFun (fenchelConjugate_norm_sub_eq_indicator_add_dot (a i)) p
  have hf :
      ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f_i i) := by
    intro i
    simpa [f_i] using (properConvexFunctionOn_norm_sub (a := a i))
  have hC :
      ∀ i, closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f_i i)) =
        (Set.univ : Set (Fin n → ℝ)) := by
    intro i
    simpa [f_i] using (closure_effectiveDomain_norm_sub_eq_univ (a := a i))
  have hthm :=
    @conjugate_sSup_eq_hull_attained_of_common_domain_closure n (Fin m) inferInstance
      ⟨⟨0, hm⟩⟩ f_i hf Set.univ hC
  have hxS0 :
      fenchelConjugate (fun x => sSup (Set.range fun i => f_i i x)) xStar = sInf S0 := by
    simpa [S0] using (hthm.2 xStar).1
  have hatt0 : ∃ r, r ∈ S0 ∧ sInf S0 = r := by
    simpa [S0] using (hthm.2 xStar).2
  have hsubset1 : S ⊆ S0 := by
    intro r hr
    rcases hr with ⟨lam, xStar_i, hlam, hsum, hsumx, hball, rfl⟩
    refine ⟨lam, xStar_i, hlam, hsum, hsumx, ?_⟩
    have hsum_coe :
        ((∑ i, lam i * (dotProduct (a i) (xStar_i i) : ℝ) : ℝ) : EReal) =
          ∑ i, ((lam i : ℝ) : EReal) * ((dotProduct (a i) (xStar_i i) : ℝ) : EReal) := by
      exact
        (EReal.coe_finsetSum (s := (Finset.univ : Finset (Fin m)))
          (f := fun i : Fin m => lam i * (dotProduct (a i) (xStar_i i) : ℝ)))
    calc
      ((∑ i, lam i * (dotProduct (a i) (xStar_i i) : ℝ) : ℝ) : EReal)
          = ∑ i, ((lam i : ℝ) : EReal) * ((dotProduct (a i) (xStar_i i) : ℝ) : EReal) := hsum_coe
      _ = ∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hballi : l1Norm (xStar_i i) ≤ (1 : ℝ) := hball i
          rw [hconj, ite_eq_left hballi, zero_add]
  have hsubset2 : S0 ⊆ insert ⊤ S := by
    intro r hr
    rcases hr with ⟨lam, xStar_i, hlam, hsum, hsumx, rfl⟩
    let term : Fin m → EReal := fun i =>
      ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i)
    have hterm :
        ∀ i,
          term i =
            ((lam i : ℝ) : EReal) *
              ((if l1Norm (xStar_i i) ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
                ((dotProduct (a i) (xStar_i i) : ℝ) : EReal)) := by
      intro i
      exact congrArg (((lam i : ℝ) : EReal) * ·) (hconj i (xStar_i i))
    by_cases hbad : ∃ i, lam i ≠ 0 ∧ ¬ l1Norm (xStar_i i) ≤ (1 : ℝ)
    · rcases hbad with ⟨i0, hlam0, hball0⟩
      have hpos : 0 < lam i0 := lt_of_le_of_ne (hlam i0) (Ne.symm hlam0)
      have hposE : (0 : EReal) < ((lam i0 : ℝ) : EReal) := (EReal.coe_pos).2 hpos
      have htop :
          ((if l1Norm (xStar_i i0) ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
            ((dotProduct (a i0) (xStar_i i0) : ℝ) : EReal)) = ⊤ := by
        rw [ite_eq_right hball0, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      have hterm_top : term i0 = ⊤ := by
        calc
          term i0 =
              ((lam i0 : ℝ) : EReal) *
                ((if l1Norm (xStar_i i0) ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
                  ((dotProduct (a i0) (xStar_i i0) : ℝ) : EReal)) := hterm i0
          _ = ⊤ := by rw [htop, EReal.mul_top_of_pos hposE]
      have hbot :
          ∀ j ∈ (Finset.univ : Finset (Fin m)), term j ≠ ⊥ := by
        intro j hj
        have hne_bot :
            (if l1Norm (xStar_i j) ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
              ((dotProduct (a j) (xStar_i j) : ℝ) : EReal) ≠ (⊥ : EReal) := by
          by_cases hball : l1Norm (xStar_i j) ≤ (1 : ℝ)
          · rw [ite_eq_left hball, zero_add]
            exact EReal.coe_ne_bot _
          · rw [ite_eq_right hball, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
            exact top_ne_bot
        have htermj_ne_bot :
            ((lam j : ℝ) : EReal) *
              ((if l1Norm (xStar_i j) ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
                ((dotProduct (a j) (xStar_i j) : ℝ) : EReal)) ≠ (⊥ : EReal) := by
          refine (EReal.mul_ne_bot ((lam j : ℝ) : EReal)
            ((if l1Norm (xStar_i j) ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
              ((dotProduct (a j) (xStar_i j) : ℝ) : EReal))).2 ?_
          refine ⟨?_, ?_, ?_, ?_⟩
          · left
            exact EReal.coe_ne_bot _
          · right
            exact hne_bot
          · left
            exact EReal.coe_ne_top _
          · left
            exact (EReal.coe_nonneg).2 (hlam j)
        rw [hterm j]
        exact htermj_ne_bot
      have hsum_top : (∑ i, term i) = (⊤ : EReal) := by
        have hi0' : i0 ∈ (Finset.univ : Finset (Fin m)) := by simp
        exact
          sum_eq_top_of_term_top (s := (Finset.univ : Finset (Fin m)))
            (f := term) (i := i0) hi0' hterm_top hbot
      have hr_top :
          (∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i)) = ⊤ := by
        simpa [term] using hsum_top
      exact (Set.mem_insert_iff).2 (Or.inl hr_top)
    · have hgood : ∀ i, lam i = 0 ∨ l1Norm (xStar_i i) ≤ (1 : ℝ) := by
        intro i
        by_cases hzero : lam i = 0
        · exact Or.inl hzero
        · have : l1Norm (xStar_i i) ≤ (1 : ℝ) := by
            by_contra hball
            exact hbad ⟨i, hzero, hball⟩
          exact Or.inr this
      let xStar_i' : Fin m → Fin n → ℝ := fun i =>
        if l1Norm (xStar_i i) ≤ (1 : ℝ) then xStar_i i else 0
      have hball' : ∀ i, l1Norm (xStar_i' i) ≤ (1 : ℝ) := by
        intro i
        by_cases hball : l1Norm (xStar_i i) ≤ (1 : ℝ)
        · simp [xStar_i', hball]
        · have hx : xStar_i' i = 0 := by
            simp [xStar_i', hball]
          simp [hx, l1Norm_eq_sum_abs]
      have hsumx' : (∑ i, lam i • xStar_i' i) = xStar := by
        have hsumx'' : (∑ i, lam i • xStar_i' i) = ∑ i, lam i • xStar_i i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hzero : lam i = 0
          · simp [xStar_i', hzero]
          · have hball : l1Norm (xStar_i i) ≤ (1 : ℝ) := by
              cases hgood i with
              | inl h => exact (hzero h).elim
              | inr h => exact h
            simp [xStar_i', hball]
        simpa [hsumx''] using hsumx
      have hsumr' :
          ∑ i, ((lam i : ℝ) : EReal) *
              ((dotProduct (a i) (xStar_i' i) : ℝ) : EReal) =
            ∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hzero : lam i = 0
        · simp [xStar_i', hzero]
        · have hball : l1Norm (xStar_i i) ≤ (1 : ℝ) := by
            cases hgood i with
            | inl h => exact (hzero h).elim
            | inr h => exact h
          rw [hconj, ite_eq_left hball, zero_add]
          simp [xStar_i', hball]
      have hsumr'' :
          ((∑ i, lam i * (dotProduct (a i) (xStar_i' i) : ℝ) : ℝ) : EReal) =
            ∑ i, ((lam i : ℝ) : EReal) *
              ((dotProduct (a i) (xStar_i' i) : ℝ) : EReal) := by
        exact
          (EReal.coe_finsetSum (s := (Finset.univ : Finset (Fin m)))
            (f := fun i : Fin m => lam i * (dotProduct (a i) (xStar_i' i) : ℝ)))
      have hrS :
          ∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i) =
            ((∑ i, lam i * (dotProduct (a i) (xStar_i' i) : ℝ) : ℝ) : EReal) := by
        calc
          ∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i) =
              ∑ i, ((lam i : ℝ) : EReal) *
                ((dotProduct (a i) (xStar_i' i) : ℝ) : EReal) := by
                  symm
                  exact hsumr'
          _ = ((∑ i, lam i * (dotProduct (a i) (xStar_i' i) : ℝ) : ℝ) : EReal) := by
                  symm
                  exact hsumr''
      have hrS_mem : (∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f_i i) (xStar_i i)) ∈ S := by
        refine ⟨lam, xStar_i', hlam, hsum, hsumx', hball', ?_⟩
        simp [hrS]
      exact (Set.mem_insert_iff).2 (Or.inr hrS_mem)
  have hsInf : sInf S0 = sInf S := by
    refine le_antisymm (sInf_le_sInf hsubset1) (le_sInf ?_)
    intro r hr
    rcases Set.mem_insert_iff.mp (hsubset2 hr) with rfl | hrS
    · exact le_top
    · exact sInf_le hrS
  have hxS :
      fenchelConjugate (fun x => sSup (Set.range fun i => f_i i x)) xStar = sInf S := by
    simpa [hsInf] using hxS0
  have hatt : S.Nonempty → ∃ r, r ∈ S ∧ sInf S = r := by
    intro hSne
    rcases hatt0 with ⟨r0, hr0, hsInf0⟩
    have hsInfS : sInf S = r0 := by
      simpa [hsInf] using hsInf0
    have hr0_mem : r0 ∈ insert ⊤ S := hsubset2 hr0
    have hsInf_ne_top : sInf S ≠ (⊤ : EReal) := by
      rcases hSne with ⟨rS, hrS⟩
      have hsInf_le : sInf S ≤ rS := sInf_le hrS
      rcases hrS with ⟨lam, xStar_i, _hlam, _hsum, _hsumx, _hball, rfl⟩
      intro htop
      exact EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ hsInf_le))
    have hr0_ne_top : r0 ≠ (⊤ : EReal) := by
      rwa [← hsInfS]
    have hr0S : r0 ∈ S := by
      rcases (Set.mem_insert_iff).1 hr0_mem with htop | hS
      · exact (hr0_ne_top htop).elim
      · exact hS
    exact ⟨r0, hr0S, hsInfS⟩
  exact ⟨hxS, hatt⟩

end ERealConvex
