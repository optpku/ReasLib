/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Zhiyan Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Set.NAry
public import ReasLib.Data.Real.Positive
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Monotone

/-!
# Suprema of extended-real values

The supremum of sums over independent indices is the sum of the separate suprema.
For two families with a common index, the supremum of a nonnegatively weighted
sum is bounded above by the weighted sum of their suprema.

Translation by a finite real commutes with indexed suprema. Positive real scaling
preserves suprema and infima in the stated forms, and negation interchanges
suprema and infima.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 4 and 6.
* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 1, 7, and 9.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

@[expose] public section

/-- The sum of two indexed suprema in `EReal` is the supremum of the sums over the
product of the two index types. -/
lemma EReal.iSup_add_eq_iSup_prod {α β : Type*} (u : α → EReal) (v : β → EReal) :
    (⨆ a, u a) + ⨆ b, v b = ⨆ p : α × β, u p.1 + v p.2 := by
  refine le_antisymm ?_ ?_
  · -- For the reverse inequality, approximate each `iSup` from below and choose matching
    -- witnesses in the product index.
    refine EReal.add_le_of_forall_lt ?_
    intro a ha b hb
    rcases lt_iSup_iff.mp ha with ⟨i, hi⟩
    rcases lt_iSup_iff.mp hb with ⟨j, hj⟩
    exact (add_le_add hi.le hj.le).trans (le_iSup_of_le (i, j) le_rfl)
  · -- The upper bound is the pointwise monotonicity of addition under `iSup`.
    refine iSup_le ?_
    intro p
    exact add_le_add (le_iSup u p.1) (le_iSup v p.2)

/-- For nonnegative real weights, the supremum of the pointwise weighted sums of two
extended-real families is at most the weighted sum of their separate suprema. -/
lemma EReal.iSup_weighted_add_le {J : Type*} {u v : J → EReal} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (⨆ j, (a : EReal) * u j + (b : EReal) * v j) ≤
      (a : EReal) * (⨆ j, u j) + (b : EReal) * (⨆ j, v j) := by
  have haE : (0 : EReal) ≤ (a : EReal) := by
    exact_mod_cast ha
  have hbE : (0 : EReal) ≤ (b : EReal) := by
    exact_mod_cast hb
  -- Bound each weighted supremum termwise by the corresponding weighted global supremum.
  have hu : (⨆ j, (a : EReal) * u j) ≤ (a : EReal) * (⨆ j, u j) := by
    refine iSup_le fun j ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_iSup u j) haE
  have hv : (⨆ j, (b : EReal) * v j) ≤ (b : EReal) * (⨆ j, v j) := by
    refine iSup_le fun j ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_iSup v j) hbE
  -- The supremum of sums is controlled by the sum of the separate suprema.
  calc
    (⨆ j, (a : EReal) * u j + (b : EReal) * v j)
        ≤ (⨆ j, (a : EReal) * u j) + ⨆ j, (b : EReal) * v j := EReal.iSup_add_le_add_iSup
    _ ≤ (a : EReal) * (⨆ j, u j) + (b : EReal) * (⨆ j, v j) := add_le_add hu hv

/-- The supremum of all pairwise sums from two sets of extended reals is the sum of their
individual suprema, including when either set is empty. -/
lemma EReal.sSup_image2_add (A B : Set EReal) :
    sSup (Set.image2 (· + ·) A B) = sSup A + sSup B := by
  have hRange :
      Set.range (fun p : A × B ↦ (p.1 : EReal) + (p.2 : EReal)) =
        Set.image2 (· + ·) A B := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact Set.mem_image2.mpr ⟨a, a.property, b, b.property, rfl⟩
    · intro hz
      rcases Set.mem_image2.mp hz with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [sSup_eq_iSup' A, sSup_eq_iSup' B, EReal.iSup_add_eq_iSup_prod, ← sSup_range, hRange]

/-- The sum of two indexed suprema in `EReal` is the supremum over the product
index of the pointwise sums. -/
lemma ereal_iSup_add_eq_iSup_prod {α β : Type*} (u : α → EReal) (v : β → EReal) :
    (⨆ a, u a) + ⨆ b, v b = ⨆ p : α × β, u p.1 + v p.2 :=
  EReal.iSup_add_eq_iSup_prod u v

/-- Adding a finite real constant commutes with taking an indexed supremum in `EReal`. -/
lemma iSup_addRightEReal {ι : Sort*} (K : ℝ) (h : ι → EReal) :
    (⨆ i, h i + (K : EReal)) = (⨆ i, h i) + K := by
  let e : EReal ≃o EReal :=
    { toEquiv :=
        { toFun := fun x ↦ x + (K : EReal)
          invFun := fun x ↦ x - K
          left_inv := fun x ↦ EReal.add_sub_cancel_right
          right_inv := fun x ↦ EReal.sub_add_cancel }
      map_rel_iff' := by
        intro x y
        simpa using (EReal.addLECancellable_coe K).add_le_add_iff_right }
  -- Transport the supremum through the additive order isomorphism once.
  calc
    (⨆ i, h i + (K : EReal)) = ⨆ i, e (h i) := by
      rfl
    _ = e (⨆ i, h i) := by
      rw [← e.map_iSup]
    _ = (⨆ i, h i) + K := by
      rfl

/-- Negating a set of extended-real values turns its infimum into the negated supremum. -/
lemma ereal_sInf_neg (s : Set EReal) :
    sInf (-s) = -sSup s := by
  -- Compare both sides by translating lower and upper bounds through negation.
  refine le_antisymm ?_ ?_
  · have hsSup : sSup s ≤ -sInf (-s) := by
      refine sSup_le fun x hx ↦ ?_
      have hsInf : sInf (-s) ≤ -x := by
        exact sInf_le (by simpa [Set.mem_neg] using hx : -x ∈ -s)
      exact EReal.le_neg.mp hsInf
    exact EReal.le_neg.mpr hsSup
  · refine le_sInf fun z hz ↦ ?_
    exact EReal.neg_le.mpr (le_sSup (by simpa [Set.mem_neg] using hz : -z ∈ s))

/-- Multiplication by a strictly positive real scalar preserves the supremum of an arbitrary
`EReal`-valued range, including an empty range. -/
lemma erealPosMul_sSup_range {ι : Sort*} (α : ℝ) (hα : 0 < α) (φ : ι → EReal) :
    sSup (Set.range fun i ↦ (α : EReal) * φ i) = (α : EReal) * sSup (Set.range φ) := by
  have hαE : (0 : EReal) < (α : EReal) := by
    exact_mod_cast hα
  have hRange :
      Set.range (fun i ↦ (α : EReal) * φ i) =
        (fun x : EReal ↦ (α : EReal) * x) '' Set.range φ := by
    -- Identify the scaled range with the image under multiplication by the positive scalar.
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨φ i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hMon : Monotone (fun x : EReal ↦ (α : EReal) * x) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left hab hαE.le
  have hBot : (fun x : EReal ↦ (α : EReal) * x) ⊥ = ⊥ := by
    simpa using EReal.coe_mul_bot_of_pos hα
  have hCont :
      ContinuousAt (fun x : EReal ↦ (α : EReal) * x) (sSup (Set.range φ)) := by
    simpa using!
      (EReal.Tendsto.const_mul (a := (α : EReal)) (b := sSup (Set.range φ))
        continuousAt_id.tendsto
        (Or.inl (EReal.coe_ne_bot α)) (Or.inl (EReal.coe_ne_top α)))
  -- Transport the supremum across the order isomorphism once and reuse the resulting formula.
  calc
    sSup (Set.range fun i ↦ (α : EReal) * φ i)
        = sSup ((fun x : EReal ↦ (α : EReal) * x) '' Set.range φ) := by
            rw [hRange]
    _ = (α : EReal) * sSup (Set.range φ) := by
          symm
          exact hMon.map_sSup_of_continuousAt (s := Set.range φ) hCont hBot

/-- Multiplication by a positive real scalar distributes over subtraction in `EReal`. -/
lemma erealPosMul_sub (α : ℝ) (hα : 0 < α) (a b : EReal) :
    (α : EReal) * (a - b) = (α : EReal) * a - (α : EReal) * b := by
  have hαE : (0 : EReal) ≤ (α : EReal) := by
    exact_mod_cast hα.le
  rw [sub_eq_add_neg, EReal.left_distrib_of_nonneg_of_ne_top hαE (EReal.coe_ne_top α), mul_neg,
    sub_eq_add_neg]


/-- Multiplication by a positive finite scalar commutes with the infimum of any indexed
family of extended-real values, including an empty family. -/
lemma smul_iInf_eq_iInf_smul_of_posreal {ι : Sort*} (g : ι → EReal) (lam : PosReal) :
    ((lam : EReal) * (⨅ i, g i)) = ⨅ i, (lam : EReal) * g i := by
  have hlam_pos : 0 < (lam : EReal) := by
    exact_mod_cast PosReal.coe_pos lam
  have hlam_nonneg : 0 ≤ (lam : EReal) := le_of_lt hlam_pos
  have hlam_ne_top : (lam : EReal) ≠ ⊤ := EReal.coe_ne_top (lam : ℝ)
  refine le_antisymm ?_ ?_
  · -- Every pointwise lower bound remains a lower bound after scaling by `λ`.
    refine le_iInf fun i ↦ ?_
    exact mul_le_mul_of_nonneg_left (iInf_le g i) hlam_nonneg
  · -- Divide the scaled infimum back by `λ` to recover a lower bound for the original family.
    have hdiv : (⨅ i, (lam : EReal) * g i) / (lam : EReal) ≤ ⨅ i, g i := by
      refine le_iInf fun i ↦ ?_
      rw [EReal.div_le_iff_le_mul hlam_pos hlam_ne_top]
      exact iInf_le (fun j ↦ (lam : EReal) * g j) i
    exact (EReal.div_le_iff_le_mul hlam_pos hlam_ne_top).1 hdiv

/-- The supremum of a set of extended reals is the negative of the infimum of its negated image. -/
theorem EReal.sSup_eq_neg_sInf_image_neg (S : Set EReal) :
    sSup S = -sInf ((-·) '' S) := by
  apply neg_injective
  rw [neg_neg]
  change (negOrderIso (sSup S) : ERealᵒᵈ) = sSup (negOrderIso '' S)
  exact (negOrderIso.isLUB_image'.2 (isLUB_sSup S)).unique (isLUB_sSup _)

/-- For a real `x` and `a : EReal`, `x - a` is the supremum of `x - β` over real `β` with `a ≤ β`. -/
lemma EReal.sub_eq_sSup_image_sub_of_le (x : Real) (a : EReal) :
    (x : EReal) - a =
      sSup ((fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)}) := by
  classical
  by_cases ha_top : a = ⊤
  · simp [ha_top]
  by_cases ha_bot : a = ⊥
  · -- Unbounded above, so the supremum is `⊤`.
    have htop :
        sSup ((fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)}) =
          (⊤ : EReal) := by
      refine (EReal.eq_top_iff_forall_lt _).2 ?_
      intro y
      have hy : y < y + 1 := by linarith
      let β : Real := x - (y + 1)
      have hβmem : β ∈ ({β : Real | a ≤ (β : EReal)} : Set Real) := by
        simp [ha_bot]
      have himg :
          ((x - β : Real) : EReal) ∈
            (fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)} := by
        exact ⟨β, hβmem, rfl⟩
      have hle :
          ((x - β : Real) : EReal) ≤
            sSup
              ((fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)}) :=
        le_sSup himg
      have hxβ : (x - β : Real) = y + 1 := by
        dsimp [β]
        ring
      have hy' : (y : EReal) < ((x - β : Real) : EReal) := by
        simpa [hxβ] using (EReal.coe_lt_coe_iff.2 hy)
      exact lt_of_lt_of_le hy' hle
    calc
      (x : EReal) - a = (⊤ : EReal) := by simp [ha_bot]
      _ = sSup ((fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)}) := by
        simpa using htop.symm
  -- Finite case: `a = r`.
  set r : Real := a.toReal
  have har : a = (r : EReal) := by
    have ha_ne_top : a ≠ ⊤ := ha_top
    have ha_ne_bot : a ≠ ⊥ := ha_bot
    simpa [r] using (EReal.coe_toReal (x := a) ha_ne_top ha_ne_bot).symm
  apply le_antisymm
  · -- `x - a ≤ sSup …` (use `β = r`).
    have hmem : r ∈ ({β : Real | a ≤ (β : EReal)} : Set Real) := by
      simp [har]
    have himg :
        ((x - r : Real) : EReal) ∈
          (fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)} := by
      exact ⟨r, hmem, rfl⟩
    have hxle :
        ((x - r : Real) : EReal) ≤
          sSup ((fun β : Real => ((x - β : Real) : EReal)) '' {β : Real | a ≤ (β : EReal)}) :=
      le_sSup himg
    simpa [har] using hxle
  · -- `sSup … ≤ x - a`.
    refine sSup_le ?_
    rintro z ⟨β, hβ, rfl⟩
    have hβ' : r ≤ β := by
      simpa [har, EReal.coe_le_coe_iff] using hβ
    have : (x - β : Real) ≤ x - r := by linarith
    simpa [har] using (EReal.coe_le_coe_iff.2 this)

/-- Negation turns `iInf` into `iSup` in `EReal`. -/
lemma ereal_iSup_neg_eq_neg_iInf {ι : Sort*} (g : ι → EReal) :
    (iSup fun i => -g i) = - (iInf fun i => g i) := by
  exact (EReal.negOrderIso.map_iInf g).symm
