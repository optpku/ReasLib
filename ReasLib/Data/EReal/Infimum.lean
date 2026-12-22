/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Monotone
public import ReasLib.Data.EReal.FiniteSum

/-!
# Infima of extended-real values

For a finite product of independent coordinates, the infimum of the sum is the
sum of the coordinate infima when each objective avoids negative infinity and
has a finite value. A two-factor version only requires the left objective to
avoid negative infinity and each objective to take a value below positive infinity.

Addition by a finite real commutes with indexed infima, and subtraction from a
finite real exchanges an indexed infimum with a supremum. The coercion from
`ℝ≥0∞` to `EReal` preserves set infima.

A set with a finite infimum is nonempty. For real thresholds above a finite
cutoff, a nonnegative linear weight attains its minimum at the cutoff.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 4–6.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

/-- The infimum of an independent two-block extended-real objective is the sum of its infima
if the left objective avoids bottom and each objective has a value strictly below top. -/
lemma iInf_prod_add_eq_add_iInf_of_ne_bot_of_lt_top_witness
    {α β : Type*} (g : α → EReal) (h : β → EReal)
    (hg_ne_bot : ∀ a, g a ≠ ⊥)
    (hg_dom : ∃ a, g a < ⊤) (hh_dom : ∃ b, h b < ⊤) :
    (⨅ p : α × β, g p.1 + h p.2) = (⨅ a, g a) + ⨅ b, h b := by
  classical
  rcases hg_dom with ⟨a0, ha0_top⟩
  rcases hh_dom with ⟨b0, hb0_top⟩
  have hi_g_ne_top : (⨅ a, g a) ≠ ⊤ := by
    exact lt_top_iff_ne_top.mp ((iInf_le g a0).trans_lt ha0_top)
  have hi_h_ne_top : (⨅ b, h b) ≠ ⊤ := by
    exact lt_top_iff_ne_top.mp ((iInf_le h b0).trans_lt hb0_top)
  by_cases hi_h_bot : (⨅ b, h b) = ⊥
  · have hstep : (⨅ b, g a0 + h b) = (⊥ : EReal) := by
      let F : EReal → EReal × EReal := fun z ↦ (g a0, z)
      have hF : ContinuousAt F (⨅ b, h b) := by
        exact continuousAt_const.prodMk continuousAt_id
      have hAdd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F (⨅ b, h b)) := by
        simpa [F] using
          EReal.continuousAt_add (p := (g a0, ⨅ b, h b))
            (Or.inl (lt_top_iff_ne_top.mp ha0_top))
            (Or.inl (hg_ne_bot a0))
      have hmono : Monotone (fun z : EReal ↦ g a0 + z) := by
        intro y z hyz
        exact add_le_add_right hyz _
      -- First pull the inner infimum through addition by the finite-left witness `g a0`.
      calc
        (⨅ b, g a0 + h b) = g a0 + (⨅ b, h b) := by
          symm
          simpa [F, Function.comp_def] using Monotone.map_iInf_of_continuousAt (ContinuousAt.comp hAdd hF) hmono
            (EReal.add_top_of_ne_bot (hg_ne_bot a0))
        _ = ⊥ := by simp [hi_h_bot]
    -- If the right infimum is already `⊥`, then the whole product infimum is also `⊥`.
    apply le_antisymm
    · calc
        (⨅ p : α × β, g p.1 + h p.2) = ⨅ a, ⨅ b, g a + h b := by rw [iInf_prod]
        _ ≤ ⨅ b, g a0 + h b := iInf_le _ a0
        _ = (⊥ : EReal) := hstep
        _ ≤ (⨅ a, g a) + ⨅ b, h b := by simp [hi_h_bot]
    · simp [hi_h_bot]
  · have hmap_h : ∀ a, (⨅ b, g a + h b) = g a + (⨅ b, h b) := by
      intro a
      let F : EReal → EReal × EReal := fun z ↦ (g a, z)
      have hF : ContinuousAt F (⨅ b, h b) := by
        exact continuousAt_const.prodMk continuousAt_id
      have hAdd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F (⨅ b, h b)) := by
        simpa [F] using
          EReal.continuousAt_add (p := (g a, ⨅ b, h b))
            (Or.inr hi_h_bot)
            (Or.inl (hg_ne_bot a))
      have hmono : Monotone (fun z : EReal ↦ g a + z) := by
        intro y z hyz
        exact add_le_add_right hyz _
      -- In the non-`⊥` branch, addition by `g a` commutes with the inner infimum.
      symm
      simpa [F, Function.comp_def] using Monotone.map_iInf_of_continuousAt (ContinuousAt.comp hAdd hF) hmono
        (EReal.add_top_of_ne_bot (hg_ne_bot a))
    have houter : (⨅ a, g a + (⨅ b, h b)) = (⨅ a, g a) + (⨅ b, h b) := by
      let F : EReal → EReal × EReal := fun z ↦ (z, ⨅ b, h b)
      have hF : ContinuousAt F (⨅ a, g a) := by
        exact continuousAt_id.prodMk continuousAt_const
      have hAdd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F (⨅ a, g a)) := by
        simpa [F] using
          EReal.continuousAt_add (p := ((⨅ a, g a), (⨅ b, h b)))
            (Or.inl hi_g_ne_top)
            (Or.inr hi_h_ne_top)
      have hmono : Monotone (fun z : EReal ↦ z + (⨅ b, h b)) := by
        intro y z hyz
        exact add_le_add_left hyz _
      -- Then commute the remaining outer infimum with addition by the fixed right infimum.
      symm
      simpa [F, Function.comp_def] using Monotone.map_iInf_of_continuousAt (ContinuousAt.comp hAdd hF) hmono
        (EReal.top_add_of_ne_bot hi_h_bot)
    calc
      (⨅ p : α × β, g p.1 + h p.2) = ⨅ a, ⨅ b, g a + h b := by rw [iInf_prod]
      _ = ⨅ a, (g a + (⨅ b, h b)) := by simp [hmap_h]
      _ = (⨅ a, g a) + (⨅ b, h b) := houter

/-- On a dependent product indexed by `Fin n`, the infimum of a sum of independent
extended-real objectives equals the sum of their infima when each objective avoids bottom
and has a value strictly below top. -/
lemma iInf_sum_fin_eq_sum_iInf_of_ne_bot_of_lt_top_witness :
    ∀ {n : ℕ} {A : Fin n → Type*} (G : ∀ i, A i → EReal),
      (∀ i a, G i a ≠ ⊥) →
      (∀ i, ∃ a, G i a < ⊤) →
      (⨅ u : (i : Fin n) → A i, ∑ i, G i (u i)) = ∑ i, ⨅ a, G i a
  | 0, A, G, hG_ne_bot, hG_dom => by
      -- The empty product has one point and both sides reduce to the empty sum.
      simp
  | n + 1, A, G, hG_ne_bot, hG_dom => by
      rw [show (⨅ u : (i : Fin (n + 1)) → A i, ∑ i, G i (u i)) =
          (⨅ p : A 0 × ((i : Fin n) → A i.succ), G 0 p.1 + ∑ i, G i.succ (p.2 i)) by
            refine Equiv.iInf_congr (Fin.consEquiv A).symm ?_
            intro u
            simp [Fin.sum_univ_succ, Fin.tail]]
      -- Split the head coordinate from the tail coordinates, then apply the two-block lemma.
      rw [iInf_prod_add_eq_add_iInf_of_ne_bot_of_lt_top_witness
        (g := fun a : A 0 ↦ G 0 a)
        (h := fun v : (i : Fin n) → A i.succ ↦ ∑ i, G i.succ (v i))]
      · have htail :=
          iInf_sum_fin_eq_sum_iInf_of_ne_bot_of_lt_top_witness
            (G := fun i : Fin n ↦ G i.succ)
            (fun i a ↦ hG_ne_bot i.succ a)
            (fun i ↦ hG_dom i.succ)
        simpa [Fin.sum_univ_succ] using
          congrArg (fun t : EReal ↦ (⨅ a, G 0 a) + t) htail
      · intro a
        exact hG_ne_bot 0 a
      · exact hG_dom 0
      · classical
        choose a ha using fun i : Fin n ↦ hG_dom i.succ
        refine ⟨a, ?_⟩
        exact ereal_sum_lt_top Finset.univ (fun i : Fin n ↦ G i.succ (a i))
          (fun i _ ↦ ha i)

/-- On a finite dependent product, the infimum of a sum of independent extended-real
objectives equals the sum of their infima when each objective avoids bottom and has a value
strictly below top. -/
lemma iInf_sum_pi_eq_sum_iInf_of_ne_bot_of_lt_top_witness
    {κ : Type*} [Fintype κ] {A : κ → Type*} (G : ∀ i, A i → EReal)
    (hG_ne_bot : ∀ i a, G i a ≠ ⊥) (hG_dom : ∀ i, ∃ a, G i a < ⊤) :
    (⨅ u : (i : κ) → A i, ∑ i, G i (u i)) = ∑ i, ⨅ a, G i a := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hleft :
      (⨅ u : ((i : κ) → A i), ∑ i, G i (u i)) =
        (⨅ u : ((j : Fin (Fintype.card κ)) → A (e j)), ∑ j, G (e j) (u j)) := by
    -- Reindex the function space from `κ` to `Fin (card κ)`.
    refine Equiv.iInf_congr (Equiv.piCongrLeft A e).symm ?_
    intro u
    simpa [e] using (Equiv.sum_comp e (fun i : κ ↦ G i (u i)))
  have hright :
      (∑ i, ⨅ a, G i a) = ∑ j, ⨅ a, G (e j) a := by
    -- Reindex the finite sum of coordinate infima by the same equivalence.
    symm
    simpa [e] using (Equiv.sum_comp e (fun i : κ ↦ ⨅ a, G i a))
  rw [hleft, iInf_sum_fin_eq_sum_iInf_of_ne_bot_of_lt_top_witness
    (G := fun j : Fin (Fintype.card κ) ↦ G (e j))]
  · exact hright.symm
  · intro j a
    exact hG_ne_bot (e j) a
  · intro j
    exact hG_dom (e j)

/-- Subtracting an indexed infimum from a finite real equals the indexed supremum of the
pointwise subtractions in the extended real line. -/
lemma erealReal_sub_iInf_eq_iSup_sub {ι : Sort*} (r : ℝ) (φ : ι → EReal) :
    ((r : EReal) - ⨅ i, φ i) = ⨆ i, ((r : EReal) - φ i) := by
  have hcont : ContinuousAt (fun t : EReal ↦ (r : EReal) - t) (⨅ i, φ i) := by
    let F : EReal → EReal × EReal := fun z ↦ ((r : EReal), -z)
    have hF : ContinuousAt F (⨅ i, φ i) := by
      simpa [F] using continuousAt_const.prodMk (continuous_neg.continuousAt)
    have hadd :
        ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F (⨅ i, φ i)) := by
      simpa [F] using
        EReal.continuousAt_add (p := ((r : EReal), -(⨅ i, φ i)))
          (.inl (EReal.coe_ne_top r)) (.inl (EReal.coe_ne_bot r))
    simpa [sub_eq_add_neg] using!
      hadd.comp hF
  have hantitone : Antitone fun t : EReal ↦ (r : EReal) - t := by
    intro a b hab
    simpa [sub_eq_add_neg] using add_le_add_right (show -b ≤ -a by simpa using hab) (r : EReal)
  simpa [Function.comp, sub_eq_add_neg] using!
    (Antitone.map_iInf_of_continuousAt (g := φ) hcont hantitone (by simp))

namespace EReal

/-- A set of extended real numbers whose infimum is a finite real number is nonempty. -/
theorem nonempty_of_sInf_eq_coe {S : Set EReal} {r : ℝ}
    (hr : sInf S = (r : EReal)) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty] at hr
  exact EReal.coe_ne_top r hr.symm

/-- Coercing an `sInf` of `ℝ≥0∞` values to `EReal` agrees with taking
the `sInf` after coercion. -/
theorem sInf_image_coe_ennreal (S : Set ENNReal) :
    sInf (((↑) : ENNReal → EReal) '' S) = ((sInf S : ENNReal) : EReal) := by
  have hImage :
      IsGLB (((↑) : ENNReal → EReal) '' S) ((sInf S : ENNReal) : EReal) := by
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact_mod_cast (isGLB_sInf S).1 hx
    · intro z hz
      have hzENNReal : z.toENNReal ≤ sInf S := by
        refine (isGLB_sInf S).2 ?_
        intro x hx
        simpa using EReal.toENNReal_le_toENNReal (hz ⟨x, hx, rfl⟩)
      -- every lower bound of the coerced image is below its nonnegative
      -- truncation, and that truncation is a lower bound of `S`.
      calc
        z ≤ (z.toENNReal : EReal) := by
          rw [EReal.coe_toENNReal_eq_max]
          exact le_max_right _ _
        _ ≤ ((sInf S : ENNReal) : EReal) := by
          exact_mod_cast hzENNReal
  exact hImage.sInf_eq

/-- For a finite extended-real cutoff and a nonnegative real multiplier, the
infimum of the weighted real thresholds satisfying the cutoff is attained at
the cutoff itself. Inadmissible thresholds contribute positive infinity. -/
theorem iInf_threshold_add_mul_of_finite
    (a : EReal) (ha_bot : a ≠ ⊥) (ha_top : a < ⊤)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    (⨅ u : ℝ, (if a ≤ (u : EReal) then 0 else ⊤) + ((u * lam : ℝ) : EReal)) =
      (lam : EReal) * a := by
  have hcoe : (a.toReal : EReal) = a := EReal.coe_toReal ha_top.ne ha_bot
  rw [← hcoe]
  refine le_antisymm ((iInf_le _ a.toReal).trans ?_) (le_iInf fun u => ?_)
  · simp [EReal.coe_mul, mul_comm]
  · by_cases hu : (a.toReal : EReal) ≤ (u : EReal)
    · rw [ite_eq_left hu, zero_add, ← EReal.coe_mul, mul_comm lam]
      exact EReal.coe_le_coe (mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mp hu) hlam)
    · rw [ite_eq_right hu, EReal.top_add_coe]
      exact le_top

end EReal

/-- Adding a finite real constant commutes with an indexed infimum in `EReal`,
including over an empty index. -/
lemma iInf_add_real_eq {E : Sort*} (g : E → EReal) (c : ℝ) :
    (⨅ y, g y) + (c : EReal) = ⨅ y, g y + c := by
  -- Pull the finite additive term through the infimum using continuity of `z ↦ z + c`.
  let F : EReal → EReal × EReal := fun z ↦ (z, c)
  have hF : ContinuousAt F (⨅ y, g y) := by
    exact continuousAt_id.prodMk continuousAt_const
  have hAdd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F (⨅ y, g y)) := by
    simpa [F] using
      EReal.continuousAt_add (p := (⨅ y, g y, (c : EReal)))
        (Or.inr (EReal.coe_ne_bot _))
        (Or.inr (EReal.coe_ne_top _))
  have hmono : Monotone (fun z : EReal ↦ z + c) := by
    intro a b hab
    simpa [add_comm] using add_le_add_left hab ((c : ℝ) : EReal)
  simpa only [Function.comp_def] using
    Monotone.map_iInf_of_continuousAt (g := g) (ContinuousAt.comp hAdd hF) hmono
      (EReal.top_add_of_ne_bot (EReal.coe_ne_bot c))
