/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.PositiveScaling
public import ReasLib.Data.EReal.Supremum

/-!
# Weighted infima and suprema in the extended reals

Multiplication by a positive real scalar is an order isomorphism of `EReal`, so it
commutes with indexed infima and suprema. For independently indexed families, the
module bounds a weighted sum of suprema by the supremum over pairs. It also bounds
the infimum of pairwise sums by the sum of the separate infima when those infima
are not opposite infinities.

Negation interchanges suprema and infima, including nested suprema of infima.
The module also records the one-sided inequality for negating a sum in `EReal`.
-/

@[expose] public section

/-- Multiplying by a positive real scalar commutes with `iSup` in
`EReal`. -/
lemma EReal.coe_mul_iSup_of_pos {ι : Sort*}
    {a : ℝ} (ha : 0 < a) (f : ι → EReal) :
    ((a : EReal) * (⨆ i, f i)) = ⨆ i, (a : EReal) * f i := by
  exact (EReal.mulPosOrderIso a ha).map_iSup f

/-- Multiplying by a positive real scalar commutes with `iInf` in
`EReal`. -/
lemma EReal.coe_mul_iInf_of_pos {ι : Sort*}
    {a : ℝ} (ha : 0 < a) (f : ι → EReal) :
    ((a : EReal) * (⨅ i, f i)) = ⨅ i, (a : EReal) * f i := by
  exact (EReal.mulPosOrderIso a ha).map_iInf f

/-- Away from the exceptional `⊥/⊤` ambiguity of `EReal`,
the product-indexed infimum is bounded by the sum of the two endpoint infima. -/
lemma EReal.iInf_prod_add_le_add_iInf
    {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    {F : ι → EReal} {G : κ → EReal}
    (h₁ : (⨅ i, F i) ≠ ⊥ ∨ (⨅ j, G j) ≠ ⊤)
    (h₂ : (⨅ i, F i) ≠ ⊤ ∨ (⨅ j, G j) ≠ ⊥) :
    (⨅ p : ι × κ, F p.1 + G p.2) ≤ (⨅ i, F i) + (⨅ j, G j) := by
  -- Reduce the product-indexed infimum to strict upper bounds on each endpoint infimum and
  -- then choose independent near-minimizers from `iInf_lt_iff`.
  refine EReal.le_add_of_forall_gt h₁ h₂ ?_
  intro x hx y hy
  rcases iInf_lt_iff.mp hx with ⟨i, hi⟩
  rcases iInf_lt_iff.mp hy with ⟨j, hj⟩
  exact (iInf_le (fun p : ι × κ => F p.1 + G p.2) (i, j)).trans (EReal.add_lt_add hi hj).le

/-- Weighted sums of independent endpoint suprema are controlled by
the corresponding product-indexed supremum. -/
lemma EReal.add_weighted_iSup_le_iSup_prod
    {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ι → EReal) (g : κ → EReal) :
    ((a : EReal) * (⨆ i, f i)) + ((b : EReal) * (⨆ j, g j)) ≤
      ⨆ p : ι × κ, (a : EReal) * f p.1 + (b : EReal) * g p.2 := by
  rw [EReal.coe_mul_iSup_of_pos ha, EReal.coe_mul_iSup_of_pos hb]
  exact (EReal.iSup_add_eq_iSup_prod _ _).le

/-- Negating a supremum of negated values recovers the corresponding
infimum. -/
lemma EReal.neg_iSup_neg {ι : Sort*} (f : ι → EReal) :
    -(⨆ i, -f i) = ⨅ i, f i := by
  -- Compare both sides through the order-reversing equivalence `x ↦ -x` and the defining
  -- universal properties of `iSup` and `iInf`.
  apply le_antisymm
  · refine le_iInf ?_
    intro i
    exact (EReal.neg_le).2 (le_iSup (fun j => -f j) i)
  · refine (EReal.le_neg).2 ?_
    refine iSup_le ?_
    intro i
    simpa using (iInf_le f i)

/-- Negating an infimum of negated values recovers the corresponding
supremum. -/
lemma EReal.neg_iInf_neg {ι : Sort*} (f : ι → EReal) :
    -(⨅ i, -f i) = ⨆ i, f i := by
  -- Apply the previous identity to the negated family and negate both sides once more.
  have h := EReal.neg_iSup_neg (fun i => -f i)
  simpa [eq_comm] using congrArg Neg.neg h

/-- Negating a sum is always bounded below by the sum of the negated
terms in `EReal`. -/
lemma EReal.neg_add_neg_le_neg_add {x y : EReal} :
    -x + -y ≤ -(x + y) := by
  -- Away from the exceptional `⊥/⊤` branches, this is the usual equality `-(x + y) = -x - y`;
  -- the remaining branches are checked directly from the `EReal` conventions.
  rcases eq_or_ne x ⊥ with rfl | hxBot
  · simp
  rcases eq_or_ne y ⊥ with rfl | hyBot
  · simp
  rcases eq_or_ne x ⊤ with rfl | hxTop
  · simp [hyBot]
  rcases eq_or_ne y ⊤ with rfl | hyTop
  · simp [hxBot]
  rw [EReal.neg_add (.inl hxBot) (.inl hxTop)]
  simp [sub_eq_add_neg]

/-- Multiplying by a positive real scalar preserves the property of
being different from `⊥`. -/
lemma EReal.coe_mul_ne_bot_of_pos {a : ℝ}
    (ha : 0 < a) {x : EReal} (hx : x ≠ ⊥) :
    (a : EReal) * x ≠ ⊥ := by
  -- The positive finite scalar is neither `⊥` nor `⊤`, so the only way the product could be
  -- `⊥` would be for the second factor itself to be `⊥`.
  refine (EReal.mul_ne_bot (a : EReal) x).2 ?_
  constructor
  · exact Or.inl (by simp)
  constructor
  · exact Or.inr hx
  constructor
  · exact Or.inl (by simp)
  · exact Or.inl (by exact_mod_cast ha.le)

/-- Multiplying by a positive real scalar preserves the property of
being different from `⊤`. -/
lemma EReal.coe_mul_ne_top_of_pos {a : ℝ}
    (ha : 0 < a) {x : EReal} (hx : x ≠ ⊤) :
    (a : EReal) * x ≠ ⊤ := by
  -- The same positive finite scalar cannot create `⊤`; that would have to come from the second
  -- factor already being `⊤`.
  refine (EReal.mul_ne_top (a : EReal) x).2 ?_
  constructor
  · exact Or.inl (by simp)
  constructor
  · exact Or.inl (by exact_mod_cast ha.le)
  constructor
  · exact Or.inl (by simp)
  · exact Or.inr hx

/-- If an `EReal`-indexed infimum equals `⊤`, then every indexed value
already equals `⊤`. -/
lemma EReal.eq_top_of_iInf_eq_top {ι : Sort*}
    {F : ι → EReal} (hTop : (⨅ i, F i) = (⊤ : EReal)) :
    ∀ i, F i = (⊤ : EReal) := by
  intro i
  -- Compare each indexed value to the infimum and rewrite the `⊤` hypothesis.
  have hLe : (⊤ : EReal) ≤ F i := by
    simpa [hTop] using (iInf_le F i)
  exact top_le_iff.mp hLe

/-- The two-layer `sup-inf` closure is the negative of the
corresponding `inf-sup` closure of the negated family. -/
lemma EReal.iSup_iInf_eq_neg_iInf_iSup_neg
    {ι : Sort*} {κ : ι → Sort*} (F : ∀ i, κ i → EReal) :
    (⨆ i, ⨅ j, F i j) = -(⨅ i, ⨆ j, -F i j) := by
  -- Rewrite the inner `iInf` as a negated `iSup`, then rewrite the outer `iSup` in the same
  -- way.
  calc
    (⨆ i, ⨅ j, F i j) = ⨆ i, -(⨆ j, -F i j) := by
      simp [EReal.neg_iSup_neg]
    _ = -(⨅ i, ⨆ j, -F i j) := by
      symm
      simpa using
        EReal.neg_iInf_neg (fun i => -(⨆ j, -F i j))
