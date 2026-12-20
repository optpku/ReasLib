/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Zichen Wang, Wanli Ma, Xuran Sun, Yifan Bai, Xinyi Guo, Zhiyan Wang, Siyuan Shao, Yunxi Duan, Yijie Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Bounds.Image
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Data.EReal.Inv

/-!
# Real bounds in the extended real line

Coercion from the reals preserves least and greatest elements, as well as infima
and suprema of nonempty real sets bounded on the appropriate side. Unbounded
real sets have the corresponding infinite extremum after coercion. The order
embedding from `WithBot ℝ` also preserves suprema of nonempty bounded-above sets.

The module shows that real upper bounds determine an extended real uniquely and
provides lemmas for splitting a real upper bound on a sum and transporting
inequalities under positive scaling.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 3.3 and 8.1.
* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 8.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 4, 5, 7, 12, 13, 15, and 19.
-/

public section

namespace EReal

/-- Multiplying on the right by a positive finite extended real preserves strict inequalities. -/
lemma mul_lt_mul_right_of_pos_of_ne_top {a b c : EReal}
    (hc0 : 0 < c) (hc_top : c ≠ ⊤) (hab : a < b) : a * c < b * c := by
  have cancel (x : EReal) : x * c / c = x :=
    (EReal.div_eq_iff (ne_bot_of_gt hc0) hc_top (ne_of_gt hc0)).2 rfl
  apply (EReal.strictMono_div_right_of_pos hc0 hc_top).lt_iff_lt.mp
  simpa only [cancel] using hab

/-- Coercing a greatest real element into `EReal` preserves greatestness
for the coerced image set. -/
lemma isGreatest_image_coe
    {s : Set ℝ}
    {r : ℝ}
    (hr : IsGreatest s r) :
    IsGreatest ((fun x : ℝ ↦ (x : EReal)) '' s) (r : EReal) := by
  -- The real-to-extended-real coercion is strictly monotone, so it preserves greatest elements.
  simpa using (StrictMono.map_isGreatest EReal.coe_strictMono).2 hr

/-- Coercing a least real element into `EReal` preserves leastness for
the coerced image set. -/
lemma isLeast_image_coe
    {s : Set ℝ}
    {r : ℝ}
    (hr : IsLeast s r) :
    IsLeast ((fun x : ℝ ↦ (x : EReal)) '' s) (r : EReal) := by
  -- The same monotonicity argument transports least elements to the `EReal` image.
  simpa using (StrictMono.map_isLeast EReal.coe_strictMono).2 hr

/-- An unbounded-above real set has `EReal` supremum `⊤` after coercion.
-/
lemma sSup_image_coe_eq_top_of_not_bddAbove
    {s : Set ℝ}
    (hs : ¬ BddAbove s) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' s) = ⊤ := by
  -- Any finite `EReal` threshold is exceeded by a real point because the original set is not
  -- bounded above.
  rw [sSup_eq_top]
  intro q hq
  rcases (EReal.lt_iff_exists_real_btwn).mp hq with ⟨r, hq_lt_r, hr_lt_top⟩
  rcases (not_bddAbove_iff.mp hs) r with ⟨x, hx, hrx⟩
  refine ⟨(x : EReal), ⟨x, hx, rfl⟩, ?_⟩
  have hrxE : (r : EReal) < (x : EReal) := by
    simpa using hrx
  exact hq_lt_r.trans hrxE

/-- An unbounded-below real set has `EReal` infimum `⊥` after coercion.
-/
lemma sInf_image_coe_eq_bot_of_not_bddBelow
    {s : Set ℝ}
    (hs : ¬ BddBelow s) :
    sInf ((fun x : ℝ ↦ (x : EReal)) '' s) = ⊥ := by
  -- Dually, any finite `EReal` threshold above `⊥` is undershot by some real point.
  rw [sInf_eq_bot]
  intro q hq
  rcases (EReal.lt_iff_exists_real_btwn).mp hq with ⟨r, hbot_lt_r, hr_lt_q⟩
  rcases (not_bddBelow_iff.mp hs) r with ⟨x, hx, hxr⟩
  refine ⟨(x : EReal), ⟨x, hx, rfl⟩, ?_⟩
  have hxrE : (x : EReal) < (r : EReal) := by
    simpa using hxr
  exact hxrE.trans hr_lt_q

/-- The canonical order embedding of reals with bottom into the extended reals sends each real
and bottom to the corresponding extended real. -/
@[expose] def withBotRealEmbedding : WithBot ℝ ↪o EReal :=
  (WithTop.coeOrderHom : ℝ ↪o WithTop ℝ).withBotMap

/-- The `WithBot`-to-`EReal` embedding sends real values to the same
real point in `EReal`. -/
@[simp] lemma withBotRealEmbedding_coe (r : ℝ) :
    withBotRealEmbedding (((r : ℝ) : WithBot ℝ)) = ((r : ℝ) : EReal) :=
  rfl

/-- The `WithBot`-to-`EReal` embedding preserves the bottom element. -/
@[simp] lemma withBotRealEmbedding_bot :
    withBotRealEmbedding (⊥ : WithBot ℝ) = (⊥ : EReal) :=
  rfl

/-- The order embedding from `WithBot ℝ` into `EReal` preserves the supremum of every
nonempty bounded-above set. -/
lemma withBotRealEmbedding_csSup
    {S : Set (WithBot ℝ)}
    (hS : S.Nonempty)
    (hBdd : BddAbove S) :
    withBotRealEmbedding (sSup S) = sSup (withBotRealEmbedding '' S) :=
by
  let R : Set ℝ := {r | ((r : ℝ) : WithBot ℝ) ∈ S}
  by_cases hR : R.Nonempty
  · have hRbdd : BddAbove R := by
      rcases hBdd with ⟨u, hu⟩
      rcases hR with ⟨r, hr⟩
      have hur : ((r : ℝ) : WithBot ℝ) ≤ u := hu <| by simpa [R] using hr
      rcases eq_or_ne u ⊥ with rfl | hu_ne_bot
      · exact (WithBot.not_coe_le_bot r hur).elim
      · rcases WithBot.ne_bot_iff_exists.mp hu_ne_bot with ⟨u', rfl⟩
        refine ⟨u', ?_⟩
        intro r hr
        simpa [R] using hu hr
    let T : Set (WithBot ℝ) := ((↑) : ℝ → WithBot ℝ) '' R
    have hTne : T.Nonempty := by
      rcases hR with ⟨r, hr⟩
      exact ⟨(r : WithBot ℝ), ⟨r, hr, rfl⟩⟩
    have hTsub : T ⊆ S := by
      rintro _ ⟨r, hr, rfl⟩
      simpa [R] using hr
    have hTbdd : BddAbove T := by
      rcases hBdd with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      intro x hx
      exact hu (hTsub hx)
    have hSsub : S ⊆ insert (⊥ : WithBot ℝ) T := by
      intro x hx
      rcases eq_or_ne x ⊥ with rfl | hxbot
      · simp [T]
      · rcases WithBot.ne_bot_iff_exists.mp hxbot with ⟨r, rfl⟩
        right
        refine ⟨r, ?_, rfl⟩
        simpa [R] using hx
    have hTsSup : (sSup T : WithBot ℝ) = ((sSup R : ℝ) : WithBot ℝ) := by
      refine le_antisymm ?_ ?_
      · refine csSup_le hTne ?_
        rintro _ ⟨r, hr, rfl⟩
        exact_mod_cast le_csSup hRbdd hr
      · have hsSupT_ne_bot : (sSup T : WithBot ℝ) ≠ (⊥ : WithBot ℝ) := by
          rcases hR with ⟨r, hr⟩
          have hmem : ((r : ℝ) : WithBot ℝ) ∈ T := ⟨r, hr, rfl⟩
          have hle : ((r : ℝ) : WithBot ℝ) ≤ (sSup T : WithBot ℝ) := le_csSup hTbdd hmem
          exact fun hbot ↦ WithBot.not_coe_le_bot r (hbot ▸ hle)
        have hsup_le : sSup R ≤ (sSup T : WithBot ℝ).unbot hsSupT_ne_bot := by
          refine csSup_le hR ?_
          intro r hr
          have hmem : ((r : ℝ) : WithBot ℝ) ∈ T := ⟨r, hr, rfl⟩
          have hle : ((r : ℝ) : WithBot ℝ) ≤ (sSup T : WithBot ℝ) := le_csSup hTbdd hmem
          simpa using hle
        simpa using hsup_le
    have hSsSup : (sSup S : WithBot ℝ) = ((sSup R : ℝ) : WithBot ℝ) := by
      refine le_antisymm ?_ ?_
      · have hleST : (sSup S : WithBot ℝ) ≤ (sSup T : WithBot ℝ) := by
          refine csSup_le hS ?_
          intro x hx
          rcases eq_or_ne x ⊥ with rfl | hxbot
          · rcases hR with ⟨r, hr⟩
            exact bot_le.trans <| le_csSup hTbdd ⟨r, hr, rfl⟩
          · rcases WithBot.ne_bot_iff_exists.mp hxbot with ⟨r, rfl⟩
            have hrT : ((r : ℝ) : WithBot ℝ) ∈ T := ⟨r, by simpa [R] using hx, rfl⟩
            exact le_csSup hTbdd hrT
        calc
          (sSup S : WithBot ℝ) ≤ (sSup T : WithBot ℝ) := hleST
          _ = ((sSup R : ℝ) : WithBot ℝ) := hTsSup
      · calc
          ((sSup R : ℝ) : WithBot ℝ) = (sSup T : WithBot ℝ) := hTsSup.symm
          _ ≤ (sSup S : WithBot ℝ) := by
            refine csSup_le hTne ?_
            intro x hx
            exact le_csSup hBdd (hTsub hx)
    let U : Set EReal := ((↑) : ℝ → EReal) '' R
    have hUsub : U ⊆ withBotRealEmbedding '' S := by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨((r : ℝ) : WithBot ℝ), ?_, ?_⟩
      · simpa [R] using hr
      · simp
    have hImageSub : withBotRealEmbedding '' S ⊆ insert (⊥ : EReal) U := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_ne x ⊥ with rfl | hxbot
      · simp
      · rcases WithBot.ne_bot_iff_exists.mp hxbot with ⟨r, rfl⟩
        right
        refine ⟨r, ?_, by simp⟩
        simpa [R] using hx
    have hUsSup : sSup (withBotRealEmbedding '' S) = ((sSup R : ℝ) : EReal) := by
      have hUsSup' : sSup U = ((sSup R : ℝ) : EReal) := by
        refine le_antisymm ?_ ?_
        · refine sSup_le ?_
          rintro _ ⟨r, hr, rfl⟩
          exact_mod_cast le_csSup hRbdd hr
        · have hUbdd : BddAbove U := by
            rcases hRbdd with ⟨u, hu⟩
            refine ⟨(u : EReal), ?_⟩
            rintro _ ⟨r, hr, rfl⟩
            exact_mod_cast hu hr
          have hsSupU_ne_bot : sSup U ≠ (⊥ : EReal) := by
            rcases hR with ⟨r, hr⟩
            have hmem : ((r : ℝ) : EReal) ∈ U := ⟨r, hr, rfl⟩
            have hle : ((r : ℝ) : EReal) ≤ sSup U := le_sSup hmem
            exact fun hbot ↦ (not_le_of_gt (EReal.bot_lt_coe r)) (hbot ▸ hle)
          have hsSupU_ne_top : sSup U ≠ (⊤ : EReal) := by
            rcases hRbdd with ⟨u, hu⟩
            have hsup_le : sSup U ≤ (u : EReal) := by
              refine sSup_le ?_
              rintro _ ⟨r, hr, rfl⟩
              exact_mod_cast hu hr
            exact fun htop ↦ (EReal.coe_lt_top u).not_ge (htop ▸ hsup_le)
          have hsup_le : sSup R ≤ (sSup U).toReal := by
            refine csSup_le hR ?_
            intro r hr
            have hmem : ((r : ℝ) : EReal) ∈ U := ⟨r, hr, rfl⟩
            have hle : ((r : ℝ) : EReal) ≤ sSup U := le_sSup hmem
            exact EReal.toReal_le_toReal hle (EReal.coe_ne_bot r) hsSupU_ne_top
          calc
            ((sSup R : ℝ) : EReal) ≤ (((sSup U).toReal : ℝ) : EReal) := by
              exact_mod_cast hsup_le
            _ ≤ sSup U := EReal.coe_toReal_le hsSupU_ne_bot
      refine le_antisymm ?_ ?_
      · calc
          sSup (withBotRealEmbedding '' S) ≤ sSup U :=
            sSup_le_sSup_of_subset_insert_bot (α := EReal) hImageSub
          _ = ((sSup R : ℝ) : EReal) := hUsSup'
      · calc
          ((sSup R : ℝ) : EReal) = sSup U := hUsSup'.symm
          _ ≤ sSup (withBotRealEmbedding '' S) := by
            refine sSup_le ?_
            intro x hx
            exact le_sSup (hUsub hx)
    rw [hSsSup, hUsSup]
    simp
  · have hbot : (⊥ : WithBot ℝ) ∈ S := by
      rcases hS with ⟨x, hx⟩
      rcases eq_or_ne x ⊥ with rfl | hxbot
      · simpa using hx
      · rcases WithBot.ne_bot_iff_exists.mp hxbot with ⟨r, rfl⟩
        exfalso
        apply hR
        exact ⟨r, by simpa [R] using hx⟩
    have hSeq : S = ({⊥} : Set (WithBot ℝ)) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        rcases eq_or_ne x ⊥ with rfl | hxbot
        · simp
        · rcases WithBot.ne_bot_iff_exists.mp hxbot with ⟨r, rfl⟩
          exfalso
          apply hR
          exact ⟨r, by simpa [R] using hx⟩
      · intro x hx
        simpa [Set.mem_singleton_iff.mp hx] using hbot
    have hImageEq : withBotRealEmbedding '' S = ({(⊥ : EReal)} : Set EReal) := by
      rw [hSeq]
      ext z
      simp
    rw [hImageEq, hSeq]
    simp

/-- A real upper bound on the sum of two extended reals distinct from `⊥` splits
into real upper bounds on the summands whose sum is the given bound. -/
lemma exists_real_split_of_add_le_coe {a b : EReal} {μ : ℝ}
    (ha_bot : a ≠ ⊥) (hb_bot : b ≠ ⊥) (hab : a + b ≤ (μ : EReal)) :
    ∃ μ₁ μ₂ : ℝ, a ≤ (μ₁ : EReal) ∧ b ≤ (μ₂ : EReal) ∧ μ₁ + μ₂ = μ := by
  have ha_top : a ≠ ⊤ := by
    intro ha
    rw [ha, EReal.top_add_of_ne_bot hb_bot] at hab
    exact EReal.coe_ne_top μ (top_unique hab)
  have hb_top : b ≠ ⊤ := by
    intro hb
    rw [hb, EReal.add_top_of_ne_bot ha_bot] at hab
    exact EReal.coe_ne_top μ (top_unique hab)
  have ha_coe := EReal.coe_toReal ha_top ha_bot
  have hb_coe := EReal.coe_toReal hb_top hb_bot
  have hab_real : b.toReal + a.toReal ≤ μ := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, ha_coe, hb_coe, add_comm]
    exact hab
  refine ⟨a.toReal, μ - a.toReal, ha_coe.ge, ?_,
    (add_comm _ _).trans (_root_.sub_add_cancel μ a.toReal)⟩
  rw [← hb_coe]
  exact EReal.coe_le_coe_iff.mpr ((_root_.le_sub_iff_add_le).2 hab_real)

end EReal

/-- The inequality `⊤ ≤ (r : EReal)` never holds for real `r`. -/
lemma not_top_le_coe (r : Real) : ¬ ((⊤ : EReal) ≤ (r : EReal)) :=
  not_le_of_gt (EReal.coe_lt_top r)

/-- Choose a real bound between an `EReal` value and a real upper bound. -/
lemma ereal_exists_real_between_of_lt {u : EReal} {α : Real} (h : u < (α : EReal)) :
    ∃ μ : Real, u ≤ (μ : EReal) ∧ μ < α := by
  rcases (EReal.lt_iff_exists_real_btwn).1 h with ⟨μ, hμ, hμ'⟩
  refine ⟨μ, le_of_lt hμ, ?_⟩
  exact (EReal.coe_lt_coe_iff).1 hμ'

/-- Strict inequality for convex combinations of real bounds in `EReal`. -/
lemma ereal_convex_combo_lt_of_lt {μ α v β t : Real} (hμ : μ < α) (hv : v < β)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t : Real) : EReal) * (μ : EReal) + ((t : Real) : EReal) * (v : EReal) <
      ((1 - t : Real) : EReal) * (α : EReal) + ((t : Real) : EReal) * (β : EReal) := by
  have h1 : (1 - t) * μ < (1 - t) * α := by
    have ht1' : 0 < 1 - t := sub_pos.mpr ht1
    exact mul_lt_mul_of_pos_left hμ ht1'
  have h2 : t * v < t * β := by
    exact mul_lt_mul_of_pos_left hv ht0
  have h : (1 - t) * μ + t * v < (1 - t) * α + t * β := by
    exact add_lt_add h1 h2
  have h' :
      (((1 - t) * μ + t * v : Real) : EReal) <
        (((1 - t) * α + t * β : Real) : EReal) :=
    (EReal.coe_lt_coe_iff).2 h
  simpa [EReal.coe_mul, EReal.coe_add] using h'

/-- An extended real bounded above by every real is `⊥`. -/
lemma ereal_eq_bot_of_le_all_coe {x : EReal}
    (h : ∀ μ : Real, x ≤ (μ : EReal)) : x = (⊥ : EReal) := by
  exact (EReal.eq_bot_iff_forall_lt x).2 fun r =>
    (h (r - 1)).trans_lt (EReal.coe_lt_coe_iff.2 (sub_lt_self r zero_lt_one))

/-- Multiplying by a positive real preserves order against a real upper bound. -/
lemma ereal_mul_le_mul_of_pos_left {t : Real} (ht : 0 < t)
    {x : EReal} {μ : Real} (hx : x ≤ (μ : EReal)) :
    (t : EReal) * x ≤ ((t * μ : Real) : EReal) := by
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr ht.le)

/-- Every extended real strictly above bottom exceeds some real number. -/
lemma exists_real_not_le_of_ne_bot {x : EReal} (hx : x ≠ ⊥) :
    ∃ α : ℝ, ¬ x ≤ (α : EReal) := by
  by_contra! h
  exact hx (ereal_eq_bot_of_le_all_coe h)

/-- The infimum of all real coercions in `EReal` is `⊥`. -/
lemma EReal.sInf_image_real_univ : sInf ((fun μ : ℝ => (μ : EReal)) '' Set.univ) = ⊥ := by
  apply EReal.sInf_image_coe_eq_bot_of_not_bddBelow
  exact not_bddBelow_iff.mpr fun r => ⟨r - 1, Set.mem_univ _, sub_lt_self _ zero_lt_one⟩

/-- Multiplying extended reals by a positive real preserves order. -/
lemma ereal_mul_le_mul_of_pos_left_general {t : ℝ} (ht : 0 < t) {x y : EReal} (h : x ≤ y) :
    (t : EReal) * x ≤ (t : EReal) * y :=
  mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr ht.le)

/-- Multiplication by a positive real cancels multiplication by its inverse on `EReal`. -/
lemma ereal_mul_inv_smul {t : ℝ} (ht : 0 < t) (x : EReal) :
    (t : EReal) * (((t⁻¹ : ℝ) : EReal) * x) = x := by
  rw [EReal.coe_inv t, EReal.mul_comm ((t : EReal)⁻¹) x]
  change (t : EReal) * (x / (t : EReal)) = x
  exact EReal.mul_div_cancel (EReal.coe_ne_bot t) (EReal.coe_ne_top t)
    (EReal.coe_ne_zero.mpr ht.ne')

open scoped Pointwise in
/-- Positive dilation of a real set scales the infimum of its coerced image in `EReal`,
including for empty and unbounded sets. -/
lemma sInf_image_real_smul {S : Set ℝ} {t : ℝ} (ht : 0 < t) :
    sInf ((fun μ : ℝ => (μ : EReal)) '' (t • S)) =
      (t : EReal) * sInf ((fun μ : ℝ => (μ : EReal)) '' S) := by
  apply le_antisymm
  · have hinv : ((t⁻¹ : ℝ) : EReal) *
        sInf ((fun μ : ℝ => (μ : EReal)) '' (t • S)) ≤
        sInf ((fun μ : ℝ => (μ : EReal)) '' S) := by
      apply le_sInf
      rintro _ ⟨r, hr, rfl⟩
      have hmem : ((t * r : ℝ) : EReal) ∈ (fun μ : ℝ => (μ : EReal)) '' (t • S) :=
        ⟨t • r, ⟨r, hr, rfl⟩, rfl⟩
      have h := ereal_mul_le_mul_of_pos_left_general (inv_pos.mpr ht) (sInf_le hmem)
      simpa only [← EReal.coe_mul, inv_mul_cancel_left₀ ht.ne'] using h
    simpa only [ereal_mul_inv_smul ht] using ereal_mul_le_mul_of_pos_left_general ht hinv
  · apply le_sInf
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hmem : (r : EReal) ∈ (fun μ : ℝ => (μ : EReal)) '' S := ⟨r, hr, rfl⟩
    exact ereal_mul_le_mul_of_pos_left ht (sInf_le hmem)

/-- The `EReal` infimum of a coerced real set matches the coerced real infimum
under nonemptiness and bounded-below hypotheses. -/
lemma sInf_coe_image_eq_sInf_real {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    sInf ((fun μ : ℝ => (μ : EReal)) '' A) = ((sInf A : ℝ) : EReal) := by
  classical
  set S : Set EReal := (fun μ : ℝ => (μ : EReal)) '' A
  have hle : ((sInf A : ℝ) : EReal) ≤ sInf S := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨r, hr, rfl⟩
    have hle' : sInf A ≤ r := csInf_le hbdd hr
    exact (EReal.coe_le_coe_iff).2 hle'
  have hge : sInf S ≤ ((sInf A : ℝ) : EReal) := by
    have hSne : S.Nonempty := by
      rcases hne with ⟨r, hr⟩
      exact ⟨(r : EReal), ⟨r, hr, rfl⟩⟩
    have hnot_top : sInf S ≠ (⊤ : EReal) := by
      rcases hSne with ⟨z, hz⟩
      rcases hz with ⟨r, hr, rfl⟩
      intro htop
      have hle' : sInf S ≤ (r : EReal) := sInf_le ⟨r, hr, rfl⟩
      rw [htop] at hle'
      exact (not_top_le_coe r) hle'
    rcases hbdd with ⟨m, hm⟩
    have hmS : (m : EReal) ≤ sInf S := by
      refine le_sInf ?_
      intro z hz
      rcases hz with ⟨r, hr, rfl⟩
      exact (EReal.coe_le_coe_iff).2 (hm hr)
    have hnot_bot : sInf S ≠ (⊥ : EReal) := by
      intro hbot
      have hmS' : (m : EReal) ≤ (⊥ : EReal) := by
        have hmS'' := hmS
        simp [hbot] at hmS''
      exact (not_le_of_gt (EReal.bot_lt_coe m)) hmS'
    have hlower : ∀ r ∈ A, (sInf S).toReal ≤ r := by
      intro r hr
      have hle' : sInf S ≤ (r : EReal) := sInf_le ⟨r, hr, rfl⟩
      exact EReal.toReal_le_toReal hle' hnot_bot (EReal.coe_ne_top r)
    have hle_real : (sInf S).toReal ≤ (sInf A : ℝ) :=
      le_csInf hne (by intro r hr; exact hlower r hr)
    have hcoe :
        ((sInf S).toReal : EReal) ≤ ((sInf A : ℝ) : EReal) :=
      (EReal.coe_le_coe_iff).2 hle_real
    have hcoe_eq : ((sInf S).toReal : EReal) = (sInf S : EReal) :=
      EReal.coe_toReal hnot_top hnot_bot
    simpa [hcoe_eq] using hcoe
  exact le_antisymm hge hle

/-- Two `EReal` values are equal if they have the same real upper bounds. -/
lemma EReal.eq_of_forall_le_coe_iff {a b : EReal}
    (h : ∀ μ : Real, a ≤ (μ : EReal) ↔ b ≤ (μ : EReal)) : a = b := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hab
    obtain ⟨μ, hbμ, hμa⟩ := EReal.exists_between_coe_real hab
    exact hμa.not_ge ((h μ).2 hbμ.le)
  · apply le_of_not_gt
    intro hba
    obtain ⟨μ, haμ, hμb⟩ := EReal.exists_between_coe_real hba
    exact hμb.not_ge ((h μ).1 haμ.le)

/-- Coercion commutes with `sSup` for a nonempty, bounded-above set of reals. -/
lemma EReal.sSup_coe_image_eq_sSup_real (S : Set ℝ) (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun r : ℝ => (r : EReal)) '' S) = ((sSup S : ℝ) : EReal) := by
  refine EReal.eq_of_forall_le_coe_iff ?_
  intro μ
  have hSup_le :
      sSup ((fun r : ℝ => (r : EReal)) '' S) ≤ (μ : EReal) ↔ ∀ r ∈ S, r ≤ μ := by
    constructor
    · intro h r hr
      have hr' : ((r : ℝ) : EReal) ∈ ((fun r : ℝ => (r : EReal)) '' S) := ⟨r, hr, rfl⟩
      have : ((r : ℝ) : EReal) ≤ (μ : EReal) := le_trans (le_sSup hr') h
      exact (EReal.coe_le_coe_iff.1 this)
    · intro h
      refine sSup_le ?_
      rintro y ⟨r, hr, rfl⟩
      exact EReal.coe_le_coe_iff.2 (h r hr)
  have hcsSup_le : (sSup S ≤ μ) ↔ (∀ r ∈ S, r ≤ μ) :=
    (csSup_le_iff (s := S) (a := μ) hbdd hne)
  calc
    sSup ((fun r : ℝ => (r : EReal)) '' S) ≤ (μ : EReal) ↔ ∀ r ∈ S, r ≤ μ := hSup_le
    _ ↔ sSup S ≤ μ := by simpa using hcsSup_le.symm
    _ ↔ ((sSup S : ℝ) : EReal) ≤ (μ : EReal) := by
      simp

/-- The strictly positive real numbers have infimum zero in the extended reals. -/
lemma sInf_pos_real_eq_zero :
    let S : Set EReal := {μ | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)}
    sInf S = (0 : EReal) := by
  have hset : {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} =
      (fun t : ℝ => (t : EReal)) '' Set.Ioi 0 := by
    ext μ
    exact exists_congr fun t => and_congr_right fun _ => eq_comm
  dsimp only
  rw [hset, sInf_coe_image_eq_sInf_real (Set.nonempty_Ioi) ⟨0, fun _ h => le_of_lt h⟩,
    csInf_Ioi, EReal.coe_zero]
