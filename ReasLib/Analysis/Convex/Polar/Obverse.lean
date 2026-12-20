/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Obverse
public import ReasLib.Analysis.Convex.Polar.Function
import ReasLib.Analysis.Convex.Polar.Epigraph
public import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Obverse, function polarity, and Fenchel conjugacy

For nonnegative closed convex functions vanishing at the origin, the
obverse is the polar of the Fenchel conjugate. It preserves these
properties and applying it twice recovers the original function. Polarity
and Fenchel conjugacy commute on this class, and either operation on an
obverse gives the other operation on the original function.

For a positive scalar `α`, the `α⁻¹` sublevel set of the polar is the
`α⁻¹` dilation of the `α` sublevel set of the Fenchel conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Matrix Pointwise

/-- Dilation feasibility yields the polar inequality for a positive scale. -/
private lemma dilation_le_one_pos_imp_polar_feasible {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) {x : Fin n → ℝ} {t : ℝ} (ht : 0 < t)
    (hle : (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal)) :
    ∀ y, ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y := by
  intro y
  have hfy :
      ((y ⬝ᵥ (t⁻¹ • x) : ℝ) : EReal) ≤ f ((t⁻¹) • x) + ERealConvex.fenchelConjugate f y := by
    have h := dotProduct_le_add_fenchelConjugate f hf_nonneg hf0 (t⁻¹ • x) y
    simpa [dotProduct_comm] using h
  have hmul :
      (t : EReal) * ((y ⬝ᵥ (t⁻¹ • x) : ℝ) : EReal) ≤
        (t : EReal) * (f ((t⁻¹) • x) + ERealConvex.fenchelConjugate f y) :=
    mul_le_mul_of_nonneg_left hfy (by exact_mod_cast (le_of_lt ht))
  have hleft :
      (t : EReal) * ((y ⬝ᵥ (t⁻¹ • x) : ℝ) : EReal) = ((y ⬝ᵥ x : ℝ) : EReal) := by
    have htne : (t : ℝ) ≠ 0 := by linarith
    have hreal :
        t * (y ⬝ᵥ (t⁻¹ • x) : ℝ) = (y ⬝ᵥ x : ℝ) := by
      calc
        t * (y ⬝ᵥ (t⁻¹ • x) : ℝ) = t * (t⁻¹ * (y ⬝ᵥ x : ℝ)) := by
          simp [dotProduct_smul, smul_eq_mul, mul_comm]
        _ = (t * t⁻¹) * (y ⬝ᵥ x : ℝ) := by ring
        _ = (1 : ℝ) * (y ⬝ᵥ x : ℝ) := by simp [htne]
        _ = (y ⬝ᵥ x : ℝ) := by ring
    exact_mod_cast hreal
  have hright :
      (t : EReal) * (f ((t⁻¹) • x) + ERealConvex.fenchelConjugate f y) =
        (t : EReal) * f ((t⁻¹) • x) + (t : EReal) * ERealConvex.fenchelConjugate f y := by
    have hf_nonneg' : (0 : EReal) ≤ f ((t⁻¹) • x) := hf_nonneg _
    have hfc_nonneg : (0 : EReal) ≤ ERealConvex.fenchelConjugate f y :=
      fenchelConjugate_nonneg_of_nonneg_zero f hf0 y
    exact EReal.left_distrib_of_nonneg hf_nonneg' hfc_nonneg
  have hmul' : ((y ⬝ᵥ x : ℝ) : EReal) ≤ (t : EReal) * f ((t⁻¹) • x) +
        (t : EReal) * ERealConvex.fenchelConjugate f y := by
    have hmul' := hmul
    rw [hleft] at hmul'
    rw [hright] at hmul'
    exact hmul'
  have hmul'' :
      (t : EReal) * f ((t⁻¹) • x) + (t : EReal) * ERealConvex.fenchelConjugate f y ≤
        (1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y := by
    have h := add_le_add_right hle ((t : EReal) * ERealConvex.fenchelConjugate f y)
    simpa [add_comm, add_left_comm, add_assoc] using h
  exact le_trans hmul' (by
    simpa [add_comm, add_left_comm, add_assoc] using hmul'')

/-- Polar feasibility implies the dilation inequality for a positive scale. -/
private lemma polar_feasible_imp_dilation_le_one_pos {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {x : Fin n → ℝ} {t : ℝ} (ht : 0 < t)
    (hfeas :
      ∀ y, ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y) :
    (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal) := by
  have ht_inv_pos : 0 < t⁻¹ := by exact inv_pos.mpr ht
  let tInv : EReal := (t⁻¹ : ℝ)
  have hscale :
      ∀ y,
        ((y ⬝ᵥ (t⁻¹ • x) : ℝ) : EReal) ≤
          tInv + ERealConvex.fenchelConjugate f y := by
    intro y
    have hmul :
        tInv * ((y ⬝ᵥ x : ℝ) : EReal) ≤
          tInv * ((1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y) :=
      mul_le_mul_of_nonneg_left (hfeas y) (by
        have : (0 : EReal) ≤ ((t⁻¹ : ℝ) : EReal) := by
          exact_mod_cast (le_of_lt ht_inv_pos)
        simpa [tInv] using this)
    have hleft :
        tInv * ((y ⬝ᵥ x : ℝ) : EReal) =
          ((y ⬝ᵥ (t⁻¹ • x) : ℝ) : EReal) := by
      simp [tInv, EReal.coe_mul, dotProduct_smul, smul_eq_mul, mul_comm]
    have hright :
        tInv * ((1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y) =
          tInv + ERealConvex.fenchelConjugate f y := by
      have htne : (t : ℝ) ≠ 0 := by linarith
      have hfc_nonneg : (0 : EReal) ≤ ERealConvex.fenchelConjugate f y :=
        fenchelConjugate_nonneg_of_nonneg_zero f hf0 y
      have hmul_nonneg : (0 : EReal) ≤ (t : EReal) * ERealConvex.fenchelConjugate f y := by
        have ht_nonneg : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast (le_of_lt ht)
        have h := mul_le_mul_of_nonneg_left hfc_nonneg ht_nonneg
        simpa using h
      have hdist :
          tInv * ((1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y) =
            tInv * (1 : EReal) + tInv * ((t : EReal) * ERealConvex.fenchelConjugate f y) := by
        exact EReal.left_distrib_of_nonneg (show (0 : EReal) ≤ (1 : EReal) by simp) hmul_nonneg
      have hmul' :
          tInv * ((t : EReal) * ERealConvex.fenchelConjugate f y) = ERealConvex.fenchelConjugate f y := by
        have htne' : (t : ℝ) ≠ 0 := by linarith
        calc
          tInv * ((t : EReal) * ERealConvex.fenchelConjugate f y) =
              (tInv * (t : EReal)) * ERealConvex.fenchelConjugate f y := by
                simp [mul_assoc]
          _ = (1 : EReal) * ERealConvex.fenchelConjugate f y := by
                have hmul_tt : tInv * (t : EReal) = (1 : EReal) := by
                  dsimp [tInv]
                  rw [← EReal.coe_mul]
                  simp [htne']
                simp [hmul_tt]
          _ = ERealConvex.fenchelConjugate f y := by simp
      have h1 : tInv * (1 : EReal) = tInv := by
        simp [tInv]
      calc
        tInv * ((1 : EReal) + (t : EReal) * ERealConvex.fenchelConjugate f y) =
            tInv * (1 : EReal) + tInv * ((t : EReal) * ERealConvex.fenchelConjugate f y) := hdist
        _ = tInv + ERealConvex.fenchelConjugate f y := by
            simp [h1, hmul']
    simpa [hleft, hright] using hmul
  have hsub :
      ∀ y,
        ((y ⬝ᵥ (t⁻¹ • x) : ℝ) : EReal) - ERealConvex.fenchelConjugate f y ≤ tInv := by
    intro y
    refine (EReal.sub_le_iff_le_add (Or.inr (by simp [tInv])) (Or.inr (by simp [tInv]))).2 ?_
    exact hscale y
  have hsup :
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) ((t⁻¹) • x) ≤ tInv := by
    unfold ERealConvex.fenchelConjugate
    refine sSup_le ?_
    rintro _ ⟨y, rfl⟩
    exact hsub y
  have hbiconj :
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = f :=
    fenchelConjugate_biconjugate_eq_of_nonneg_closedConvex_zero f hf_nonneg hf_closed hf0
  have hf_le : f ((t⁻¹) • x) ≤ tInv := by
    simpa [hbiconj] using hsup
  exact (mul_le_one_iff_le_inv_pos ht (hf_nonneg _)).2 (by simpa [tInv, EReal.coe_inv] using hf_le)

/-- A nonzero vector admits a dual vector with dot product greater than one. -/
private lemma exists_dotProduct_gt_one_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ y : Fin n → ℝ, (1 : ℝ) < (y ⬝ᵥ x : ℝ) := by
  obtain ⟨y, hy⟩ := exists_dotProduct_eq_of_ne_zero n x 2 hx
  exact ⟨y, by rw [hy]; norm_num⟩

/-- The polar of the Fenchel conjugate of a nonnegative closed convex function
vanishing at zero is its obverse. At each point, this is the infimum in `EReal`
of positive dilation scales for which the perspective is at most one. -/
theorem polarFenchelConjugate_eq_sInf_dilation_le_one {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    ∀ x : Fin n → ℝ, polarConvex (ERealConvex.fenchelConjugate f) x = obverseConvex f x := by
  intro x
  let fStar : (Fin n → ℝ) → EReal := ERealConvex.fenchelConjugate f
  let A : Set EReal :=
    {μStar : EReal |
      0 ≤ μStar ∧
        ∀ y : Fin n → ℝ,
          ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + μStar * fStar y}
  let B : Set EReal :=
    {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal) ∧ (t : EReal) * f (t⁻¹ • x) ≤ (1 : EReal)}
  have hg : polarConvex (ERealConvex.fenchelConjugate f) x = sInf A := by
    simp [polarConvex, A, fStar]
  have hBA : B ⊆ A := by
    intro μ hμ
    rcases hμ with ⟨t, ht, rfl, hle⟩
    refine ⟨?_, ?_⟩
    · exact_mod_cast (le_of_lt ht)
    · intro y
      exact dilation_le_one_pos_imp_polar_feasible (f := f) hf_nonneg hf0 (x := x) ht hle y
  have hle1 : sInf A ≤ sInf B := by
    refine le_sInf ?_
    intro μ hμ
    exact sInf_le (hBA hμ)
  have hle2 : sInf B ≤ sInf A := by
    by_cases hx : x = 0
    · have hB : sInf B = (0 : EReal) := by
        have hB' : B = {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} := by
          ext μ
          constructor
          · intro hμ
            rcases hμ with ⟨t, ht, rfl, -⟩
            exact ⟨t, ht, rfl⟩
          · intro hμ
            rcases hμ with ⟨t, ht, rfl⟩
            have hle : (t : EReal) * f (t⁻¹ • x) ≤ (1 : EReal) := by
              have hzero : (t : EReal) * f (t⁻¹ • x) = (0 : EReal) := by
                simp [hx, hf0]
              simp [hzero]
            exact ⟨t, ht, rfl, hle⟩
        simpa [hB'] using (sInf_pos_real_eq_zero)
      have hA : (0 : EReal) ≤ sInf A := by
        refine le_sInf ?_
        intro μ hμ
        exact hμ.1
      simpa [hB] using hA
    · refine le_sInf ?_
      intro μ hμ
      rcases hμ with ⟨hμ_nonneg, hμineq⟩
      cases hμ' : μ using EReal.rec with
      | bot =>
          have h0le : (0 : EReal) ≤ (⊥ : EReal) := by
            simp [hμ'] at hμ_nonneg
          have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le
          have h0eq' : False := by
            simp at h0eq
          exact (False.elim h0eq')
      | top =>
          exact le_top
      | coe t =>
          have ht_nonneg : 0 ≤ t := by
            have hμ_nonneg' := hμ_nonneg
            simp [hμ'] at hμ_nonneg'
            exact hμ_nonneg'
          have htne : t ≠ 0 := by
            intro ht0
            have hμ0 : μ = (0 : EReal) := by simp [hμ', ht0]
            rcases exists_dotProduct_gt_one_of_ne_zero (x := x) hx with ⟨y, hy⟩
            have hineq' :
                ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + (0 : EReal) := by
              have hineq'' :
                  ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + μ * fStar y := by
                simpa [hμ'] using hμineq y
              simpa [hμ0] using hineq''
            have hineqR :
                (y ⬝ᵥ x : ℝ) ≤ (1 : ℝ) := by
              have hineqR' :
                  ((y ⬝ᵥ x : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by
                simpa using hineq'
              exact (EReal.coe_le_coe_iff).1 hineqR'
            exact (not_lt_of_ge hineqR hy)
          have htpos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm htne)
          have hμineq' :
              ∀ y, ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + (t : EReal) * fStar y := by
            simpa [hμ'] using hμineq
          have hle :
              (t : EReal) * f ((t⁻¹) • x) ≤ (1 : EReal) :=
            polar_feasible_imp_dilation_le_one_pos (f := f) hf_nonneg hf_closed hf0
              (x := x) htpos hμineq'
          have hmemB : μ ∈ B := by
            exact ⟨t, htpos, hμ', hle⟩
          have hmemB' : (t : EReal) ∈ B := by
            simpa [hμ'] using hmemB
          simpa [hμ'] using (sInf_le hmemB')
  change polarConvex (ERealConvex.fenchelConjugate f) x = sInf B
  rw [hg]
  exact le_antisymm hle1 hle2

/-- The obverse of a nonnegative closed convex function vanishing at zero is the polar
of its Fenchel conjugate. -/
lemma obverseConvex.eq_polar_fenchelConjugate {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    obverseConvex f = polarConvex (ERealConvex.fenchelConjugate f) := by
  funext x
  exact (polarFenchelConjugate_eq_sInf_dilation_le_one f hf_nonneg hf_closed hf0 x).symm

/-- The polar of the obverse recovers the Fenchel conjugate. -/
lemma obverseConvex.polar_eq_fenchelConjugate {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    polarConvex (obverseConvex f) = ERealConvex.fenchelConjugate f := by
  have hStar_nonneg : ∀ x, 0 ≤ ERealConvex.fenchelConjugate f x :=
    fenchelConjugate_nonneg_of_nonneg_zero f hf0
  have hStar_closed : ERealFunction.ClosedConvexFunction (ERealConvex.fenchelConjugate f) := by
    have h := fenchelConjugate_closedConvex n f
    exact ⟨h.2, h.1⟩
  have hStar0 : ERealConvex.fenchelConjugate f 0 = 0 :=
    ERealConvex.fenchelConjugate_zero_of_nonneg_zero (f := f) hf_nonneg hf0
  have h_invol :=
    polarConvex.bipolar_eq_self_on_subtype (n := n)
      (⟨ERealConvex.fenchelConjugate f, ⟨hStar_nonneg, hStar_closed, hStar0⟩⟩ :
        {g : (Fin n → ℝ) → EReal //
          (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0})
  rw [obverseConvex.eq_polar_fenchelConjugate (f := f) hf_nonneg hf_closed hf0]
  simpa using h_invol

/-- A feasible dilation inequality bounds the obverse at a scaled point. -/
private lemma obverseConvex_smul_le_coe_of_mul_le_one {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {t : ℝ} (ht : 0 < t) {y : Fin n → ℝ} :
    ((t : EReal) * f y ≤ (1 : EReal)) → obverseConvex f (t • y) ≤ (t : EReal) := by
  intro hle
  have hiff :=
    (obverseConvex_le_coe_pos_iff_perspective_le_one f hf_nonneg hf_closed hf0
      (x := t • y) (lam := t) ht)
  have htne : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hle' : (t : EReal) * f ((t⁻¹) • (t • y)) ≤ (1 : EReal) := by
    simpa [smul_smul, htne] using hle
  exact hiff.mpr hle'

/-- A polar-feasible `μ⋆` bounds the Fenchel conjugate of the obverse. -/
lemma obverseConvex.conjugate_le_of_polar_feasible {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    {xStar : Fin n → ℝ} {μStar : EReal}
    (hμ : 0 ≤ μStar ∧
      ∀ y, ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μStar * f y) :
    ERealConvex.fenchelConjugate (obverseConvex f) xStar ≤ μStar := by
  classical
  by_cases htop : μStar = ⊤
  · subst htop
    exact le_top
  cases hμ' : μStar using EReal.rec with
  | bot =>
      have h0le : (0 : EReal) ≤ (⊥ : EReal) := by simpa [hμ'] using hμ.1
      have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
      exact (False.elim (not_le_of_gt hbotlt h0le))
  | top =>
      exact (False.elim (htop hμ'))
  | coe μ =>
      have hμ_nonneg : (0 : EReal) ≤ (μ : EReal) := by
        simpa [hμ'] using hμ.1
      unfold ERealConvex.fenchelConjugate
      refine sSup_le ?_
      rintro z ⟨x, rfl⟩
      have hlower :
          ((x ⬝ᵥ xStar : ℝ) : EReal) - (μ : EReal) ≤ obverseConvex f x := by
        unfold obverseConvex
        refine le_sInf ?_
        intro μ' hμ'
        rcases hμ' with ⟨t, ht, rfl, hle_t⟩
        have hμineq :
            ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : EReal) ≤
              (1 : EReal) + (μ : EReal) * f ((t⁻¹) • x) := by
          simpa [hμ'] using hμ.2 ((t⁻¹) • x)
        have hmul :
            (t : EReal) * ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : EReal) ≤
              (t : EReal) * ((1 : EReal) + (μ : EReal) * f ((t⁻¹) • x)) :=
          mul_le_mul_of_nonneg_left hμineq (by exact_mod_cast (le_of_lt ht))
        have hleft :
            (t : EReal) * ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : EReal) =
              ((x ⬝ᵥ xStar : ℝ) : EReal) := by
          have hreal :
              (t : ℝ) * ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : ℝ) = (x ⬝ᵥ xStar : ℝ) := by
            have hdot :
                ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : ℝ) = (t⁻¹) * (x ⬝ᵥ xStar : ℝ) := by
              simp [smul_eq_mul, smul_dotProduct]
            calc
              (t : ℝ) * ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : ℝ) =
                  (t : ℝ) * ((t⁻¹) * (x ⬝ᵥ xStar : ℝ)) := by
                    simp [hdot]
              _ = (t * t⁻¹) * (x ⬝ᵥ xStar : ℝ) := by ring
              _ = (x ⬝ᵥ xStar : ℝ) := by simp [ht.ne']
          have hreal' :
              ((t * ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : ℝ) : ℝ) : EReal) =
                ((x ⬝ᵥ xStar : ℝ) : EReal) := by
            exact_mod_cast hreal
          simpa [EReal.coe_mul] using hreal'
        have hmul' :
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
              (t : EReal) * ((1 : EReal) + (μ : EReal) * f ((t⁻¹) • x)) := by
          calc
            ((x ⬝ᵥ xStar : ℝ) : EReal) =
                (t : EReal) * ((t⁻¹ • x ⬝ᵥ xStar : ℝ) : EReal) := by
                  simpa using hleft.symm
            _ ≤ (t : EReal) * ((1 : EReal) + (μ : EReal) * f ((t⁻¹) • x)) := hmul
        have hfy_nonneg : (0 : EReal) ≤ f ((t⁻¹) • x) := hf_nonneg _
        have hfy_le : f ((t⁻¹) • x) ≤ (t⁻¹ : EReal) := by
          have h := (mul_le_one_iff_le_inv_pos (ht := ht) (a := f ((t⁻¹) • x)) hfy_nonneg)
          exact (h.mp hle_t)
        have hmul_f :
            (μ : EReal) * f ((t⁻¹) • x) ≤ (μ : EReal) * (t⁻¹ : EReal) := by
          exact mul_le_mul_of_nonneg_left hfy_le hμ_nonneg
        have hright_le :
            (t : EReal) * ((1 : EReal) + (μ : EReal) * f ((t⁻¹) • x)) ≤
              (t : EReal) * ((1 : EReal) + (μ : EReal) * (t⁻¹ : EReal)) := by
          have hle_add :
              (1 : EReal) + (μ : EReal) * f ((t⁻¹) • x) ≤
                (1 : EReal) + (μ : EReal) * (t⁻¹ : EReal) :=
            add_le_add_right hmul_f (1 : EReal)
          exact mul_le_mul_of_nonneg_left
            hle_add
            (by exact_mod_cast (le_of_lt ht))
        have hright :
            (t : EReal) * ((1 : EReal) + (μ : EReal) * (t⁻¹ : EReal)) =
              ((t + μ : ℝ) : EReal) := by
          have hreal :
              (t : ℝ) * (1 + μ * t⁻¹) = t + μ := by
            field_simp [ht.ne']
          have hreal' :
              ((t * (1 + μ * t⁻¹) : ℝ) : EReal) = ((t + μ : ℝ) : EReal) := by
            exact_mod_cast hreal
          simpa [EReal.coe_add, EReal.coe_mul, EReal.coe_inv] using hreal'
        have hle_add :
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((t + μ : ℝ) : EReal) :=
          le_trans hmul' (by simpa [hright] using hright_le)
        have hsub :
            ((x ⬝ᵥ xStar : ℝ) : EReal) - (μ : EReal) ≤ (t : EReal) := by
          have h1 : (μ : EReal) ≠ (⊥ : EReal) ∨ (t : EReal) ≠ (⊤ : EReal) := by
            exact Or.inl (by simp)
          have h2 : (μ : EReal) ≠ (⊤ : EReal) ∨ (t : EReal) ≠ (⊥ : EReal) := by
            exact Or.inr (by simp)
          have hle_add' :
              ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (t : EReal) + (μ : EReal) := by
            simpa [EReal.coe_add, add_comm, add_left_comm, add_assoc] using hle_add
          exact (EReal.sub_le_iff_le_add h1 h2).2 hle_add'
        exact hsub
      have hfinal :
          ((x ⬝ᵥ xStar : ℝ) : EReal) - obverseConvex f x ≤ (μ : EReal) := by
        have h1 : (μ : EReal) ≠ (⊥ : EReal) ∨ obverseConvex f x ≠ (⊤ : EReal) := by
          exact Or.inl (by
            intro hbot
            have h0le : (0 : EReal) ≤ (⊥ : EReal) := by
              simp [hbot] at hμ_nonneg
            have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
            exact (not_le_of_gt hbotlt h0le))
        have h2 : (μ : EReal) ≠ (⊤ : EReal) ∨ obverseConvex f x ≠ (⊥ : EReal) := by
          exact Or.inl (by simp)
        have hle_add :
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (μ : EReal) + obverseConvex f x := by
          have hle' :
              ((x ⬝ᵥ xStar : ℝ) : EReal) - (μ : EReal) ≤ obverseConvex f x := hlower
          have hle'' : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ obverseConvex f x + (μ : EReal) :=
            (EReal.sub_le_iff_le_add h1 h2).1 hle'
          simpa [add_comm, add_left_comm, add_assoc] using hle''
        have h1' : obverseConvex f x ≠ (⊥ : EReal) ∨ (μ : EReal) ≠ (⊤ : EReal) := by
          exact Or.inl (by
            intro hbot
            have h0le : (0 : EReal) ≤ (⊥ : EReal) := by
              simpa [hbot] using (obverseConvex_nonneg f x)
            have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
            exact (not_le_of_gt hbotlt h0le))
        have h2' : obverseConvex f x ≠ (⊤ : EReal) ∨ (μ : EReal) ≠ (⊥ : EReal) := by
          exact Or.inr (by simp)
        exact (EReal.sub_le_iff_le_add h1' h2').2 (by
          simpa [add_comm, add_left_comm, add_assoc] using hle_add)
      simpa [hμ'] using hfinal

/-- Positive finite values of `f` yield a polar-feasible inner bound. -/
private lemma inner_le_one_add_mul_of_fenchelConjugate_obverse_of_pos {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {xStar : Fin n → ℝ} {μ ε : ℝ}
    (hμ : ERealConvex.fenchelConjugate (obverseConvex f) xStar = (μ : EReal)) (hε : 0 < ε)
    {y : Fin n → ℝ} {r : ℝ} (hfy : f y = (r : EReal)) (hr : 0 < r) :
    ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + ((μ + ε : ℝ) : EReal) * f y := by
  classical
  let t : ℝ := r⁻¹
  have ht : 0 < t := inv_pos.mpr hr
  have hle : (t : EReal) * f y ≤ (1 : EReal) := by
    have htr : (t : EReal) * (r : EReal) = (1 : EReal) := by
      exact_mod_cast (by simp [t, hr.ne'])
    simpa [hfy] using (le_of_eq htr)
  have h_obv : obverseConvex f (t • y) ≤ (t : EReal) :=
    obverseConvex_smul_le_coe_of_mul_le_one (f := f) hf_nonneg hf_closed hf0 ht hle
  have hfenchel :
      ((t • y ⬝ᵥ xStar : ℝ) : EReal) ≤
        obverseConvex f (t • y) + ERealConvex.fenchelConjugate (obverseConvex f) xStar := by
    exact
      dotProduct_le_add_fenchelConjugate (obverseConvex f)
        (fun x => obverseConvex_nonneg f x)
        (obverseConvex.zero (f := f) hf0) (t • y) xStar
  have hdot :
      ((t • y ⬝ᵥ xStar : ℝ) : EReal) ≤ (t : EReal) + (μ : EReal) := by
    have h' :
        obverseConvex f (t • y) + ERealConvex.fenchelConjugate (obverseConvex f) xStar ≤
          (t : EReal) + (μ : EReal) := by
      simpa [hμ, add_comm, add_left_comm, add_assoc] using
        (add_le_add_right h_obv (ERealConvex.fenchelConjugate (obverseConvex f) xStar))
    exact le_trans hfenchel h'
  have hdot' :
      ((t * (y ⬝ᵥ xStar : ℝ) : ℝ) : EReal) ≤ ((t + μ : ℝ) : EReal) := by
    simpa [smul_eq_mul, smul_dotProduct, EReal.coe_add, EReal.coe_mul] using hdot
  have hdot_real : t * (y ⬝ᵥ xStar : ℝ) ≤ t + μ :=
    (EReal.coe_le_coe_iff).1 hdot'
  have hmul :
      r * (t * (y ⬝ᵥ xStar : ℝ)) ≤ r * (t + μ) :=
    mul_le_mul_of_nonneg_left hdot_real (le_of_lt hr)
  have hleft : r * (t * (y ⬝ᵥ xStar : ℝ)) = (y ⬝ᵥ xStar : ℝ) := by
    have hrt : r * t = 1 := by
      simp [t, hr.ne']
    calc
      r * (t * (y ⬝ᵥ xStar : ℝ)) = (r * t) * (y ⬝ᵥ xStar : ℝ) := by ring
      _ = (y ⬝ᵥ xStar : ℝ) := by simp [hrt]
  have hright : r * (t + μ) = 1 + μ * r := by
    calc
      r * (t + μ) = r * t + r * μ := by ring
      _ = 1 + μ * r := by
        simp [t, hr.ne', mul_comm]
  have hdot_real' : (y ⬝ᵥ xStar : ℝ) ≤ 1 + μ * r := by
    simpa [hleft, hright] using hmul
  have hineqE' :
      ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ ((1 + μ * r : ℝ) : EReal) := by
    exact_mod_cast hdot_real'
  have hineqE :
      ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + (μ : EReal) * f y := by
    simpa [hfy, EReal.coe_add, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hineqE'
  have hμle : (μ : EReal) ≤ ((μ + ε : ℝ) : EReal) := by
    exact_mod_cast (by linarith)
  have hmul' : (μ : EReal) * f y ≤ ((μ + ε : ℝ) : EReal) * f y := by
    have hmul'' : f y * (μ : EReal) ≤ f y * ((μ + ε : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left hμle (hf_nonneg y)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul''
  have hineqE'' :
      ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + ((μ + ε : ℝ) : EReal) * f y := by
    have h := add_le_add_left hmul' (1 : EReal)
    exact le_trans hineqE (by
      simpa [add_comm, add_left_comm, add_assoc] using h)
  exact hineqE''

/-- A zero value of `f` forces the inner product to be at most one. -/
private lemma inner_le_one_of_f_eq_zero_of_fenchelConjugate_obverse_finite {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {xStar : Fin n → ℝ} {μ : ℝ}
    (hμ : ERealConvex.fenchelConjugate (obverseConvex f) xStar = (μ : EReal))
    {y : Fin n → ℝ} (hfy : f y = (0 : EReal)) :
    ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) := by
  classical
  by_contra hle
  have hlt : (1 : EReal) < ((y ⬝ᵥ xStar : ℝ) : EReal) := lt_of_not_ge hle
  have hlt_real : (1 : ℝ) < (y ⬝ᵥ xStar : ℝ) := (EReal.coe_lt_coe_iff).1 hlt
  have hμ_nonneg : (0 : EReal) ≤ (μ : EReal) := by
    have h :=
      fenchelConjugate_nonneg_of_nonneg_zero (obverseConvex f)
        (obverseConvex.zero (f := f) hf0) xStar
    simpa [hμ] using h
  have hμ_nonneg_real : 0 ≤ μ := (EReal.coe_le_coe_iff).1 hμ_nonneg
  set a : ℝ := (y ⬝ᵥ xStar : ℝ) - 1 with ha_def
  have ha_pos : 0 < a := by linarith
  set t : ℝ := (μ + 1) / a with ht_def
  have ht : 0 < t := by
    have hpos : 0 < μ + 1 := by linarith
    exact div_pos hpos ha_pos
  have hle' : (t : EReal) * f y ≤ (1 : EReal) := by
    simp [hfy]
  have h_obv : obverseConvex f (t • y) ≤ (t : EReal) :=
    obverseConvex_smul_le_coe_of_mul_le_one (f := f) hf_nonneg hf_closed hf0 ht hle'
  have hfenchel :
      ((t • y ⬝ᵥ xStar : ℝ) : EReal) ≤
        obverseConvex f (t • y) + ERealConvex.fenchelConjugate (obverseConvex f) xStar := by
    exact
      dotProduct_le_add_fenchelConjugate (obverseConvex f)
        (fun x => obverseConvex_nonneg f x)
        (obverseConvex.zero (f := f) hf0) (t • y) xStar
  have hdot :
      ((t • y ⬝ᵥ xStar : ℝ) : EReal) ≤ (t : EReal) + (μ : EReal) := by
    have h' :
        obverseConvex f (t • y) + ERealConvex.fenchelConjugate (obverseConvex f) xStar ≤
          (t : EReal) + (μ : EReal) := by
      simpa [hμ, add_comm, add_left_comm, add_assoc] using
        (add_le_add_right h_obv (ERealConvex.fenchelConjugate (obverseConvex f) xStar))
    exact le_trans hfenchel h'
  have hdot' :
      ((t * (y ⬝ᵥ xStar : ℝ) : ℝ) : EReal) ≤ ((t + μ : ℝ) : EReal) := by
    simpa [smul_eq_mul, smul_dotProduct, EReal.coe_add, EReal.coe_mul] using hdot
  have hdot_real : t * (y ⬝ᵥ xStar : ℝ) ≤ t + μ :=
    (EReal.coe_le_coe_iff).1 hdot'
  have hdot_real' : t * a ≤ μ := by
    have htmp : t * (y ⬝ᵥ xStar : ℝ) - t ≤ μ := by linarith
    simpa [ha_def, mul_sub, mul_one] using htmp
  have ht_mul : t * a = μ + 1 := by
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    calc
      t * a = ((μ + 1) / a) * a := by simp [t]
      _ = (μ + 1) * a / a := by
        simpa using (div_mul_eq_mul_div (μ + 1) a a)
      _ = μ + 1 := by
        simpa using (mul_div_cancel_right₀ (μ + 1) ha_ne)
  have hcontr : μ + 1 ≤ μ := by
    simpa [ht_mul] using hdot_real'
  linarith

/-- The Fenchel conjugate value yields a polar-feasible bound with `μ + ε`. -/
private lemma polar_feasible_of_fenchelConjugate_obverse_add_pos {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    {xStar : Fin n → ℝ} {μ ε : ℝ}
    (hμ : ERealConvex.fenchelConjugate (obverseConvex f) xStar = (μ : EReal)) (hε : 0 < ε) :
    0 ≤ ((μ + ε : ℝ) : EReal) ∧
      ∀ y, ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + ((μ + ε : ℝ) : EReal) * f y := by
  have hμ_nonneg : (0 : EReal) ≤ (μ : EReal) := by
    have h :=
      fenchelConjugate_nonneg_of_nonneg_zero (obverseConvex f)
        (obverseConvex.zero (f := f) hf0) xStar
    simpa [hμ] using h
  have hμ_nonneg_real : 0 ≤ μ := (EReal.coe_le_coe_iff).1 hμ_nonneg
  have hμeps_nonneg : (0 : EReal) ≤ ((μ + ε : ℝ) : EReal) := by
    exact_mod_cast (by linarith)
  refine ⟨hμeps_nonneg, ?_⟩
  intro y
  cases hfy : f y using EReal.rec with
  | bot =>
      have h0le : (0 : EReal) ≤ (⊥ : EReal) := by
        simpa [hfy] using hf_nonneg y
      have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
      exact (False.elim (not_le_of_gt hbotlt h0le))
  | top =>
      have hpos : 0 < μ + ε := by linarith
      have htop : ((μ + ε : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
        simpa using (EReal.coe_mul_top_of_pos hpos)
      have htop' :
          ((μ : EReal) + (ε : EReal)) * (⊤ : EReal) = (⊤ : EReal) := by
        simpa [EReal.coe_add] using htop
      have hright :
          (1 : EReal) + ((μ : EReal) + (ε : EReal)) * (⊤ : EReal) = (⊤ : EReal) := by
        calc
          (1 : EReal) + ((μ : EReal) + (ε : EReal)) * (⊤ : EReal) = (1 : EReal) + ⊤ := by
            simp [htop']
          _ = ⊤ + (1 : EReal) := by
            simp [add_comm]
          _ = (⊤ : EReal) := by
            have hne : (1 : EReal) ≠ (⊥ : EReal) := by
              exact EReal.coe_ne_bot (1 : ℝ)
            exact EReal.top_add_of_ne_bot hne
      simp [hright]
  | coe r =>
      by_cases hr0 : r = 0
      · have hinner :
            ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) := by
          apply
            inner_le_one_of_f_eq_zero_of_fenchelConjugate_obverse_finite (f := f)
              hf_nonneg hf_closed hf0 (xStar := xStar) (μ := μ) hμ
          simpa [hr0] using hfy
        simpa [hfy, hr0] using hinner
      · have hr0E : (0 : EReal) ≤ (r : EReal) := by
          simpa [hfy] using hf_nonneg y
        have hr0' : 0 ≤ r := (EReal.coe_le_coe_iff).1 hr0E
        have hrpos : 0 < r := lt_of_le_of_ne hr0' (Ne.symm hr0)
        have hinner :
            ((y ⬝ᵥ xStar : ℝ) : EReal) ≤
              (1 : EReal) + ((μ + ε : ℝ) : EReal) * f y :=
          inner_le_one_add_mul_of_fenchelConjugate_obverse_of_pos (f := f)
            hf_nonneg hf_closed hf0 (xStar := xStar) (μ := μ) (ε := ε) hμ hε
            (y := y) (r := r) hfy hrpos
        simpa [hfy] using hinner

/-- The polar is bounded above by the Fenchel conjugate of the obverse. -/
private lemma polarConvex_le_fenchelConjugate_obverseConvex {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0)
    (xStar : Fin n → ℝ) :
    polarConvex f xStar ≤ ERealConvex.fenchelConjugate (obverseConvex f) xStar := by
  classical
  by_cases htop : ERealConvex.fenchelConjugate (obverseConvex f) xStar = ⊤
  · simp [htop]
  · cases hμ : ERealConvex.fenchelConjugate (obverseConvex f) xStar using EReal.rec with
    | bot =>
        have h0le :
            (0 : EReal) ≤ ERealConvex.fenchelConjugate (obverseConvex f) xStar := by
          exact
            fenchelConjugate_nonneg_of_nonneg_zero (obverseConvex f)
              (obverseConvex.zero (f := f) hf0) xStar
        have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
          simp [hμ] at h0le
        have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
        exact (False.elim (not_le_of_gt hbotlt h0le'))
    | top =>
        exact (False.elim (htop hμ))
    | coe μ =>
        have hle_pos :
            ∀ ε : ℝ, 0 < ε → polarConvex f xStar ≤ ((μ + ε : ℝ) : EReal) := by
          intro ε hε
          have hfeasible :
              0 ≤ ((μ + ε : ℝ) : EReal) ∧
                ∀ y, ((y ⬝ᵥ xStar : ℝ) : EReal) ≤
                  (1 : EReal) + ((μ + ε : ℝ) : EReal) * f y :=
            polar_feasible_of_fenchelConjugate_obverse_add_pos (f := f) hf_nonneg hf_closed hf0
              (xStar := xStar) (μ := μ) (ε := ε) (by simp [hμ]) hε
          have hmem :
              ((μ + ε : ℝ) : EReal) ∈
                {μStar : EReal |
                  0 ≤ μStar ∧
                    ∀ y, ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μStar * f y} :=
            hfeasible
          unfold polarConvex
          exact sInf_le hmem
        have hleμ : polarConvex f xStar ≤ (μ : EReal) := by
          by_cases htop' : polarConvex f xStar = ⊤
          · have h := hle_pos 1 (by norm_num)
            have htop_le : (⊤ : EReal) ≤ ((μ + 1 : ℝ) : EReal) := by
              simpa [htop'] using h
            exact (False.elim (not_top_le_coe (μ + 1) htop_le))
          · cases hpolar : polarConvex f xStar using EReal.rec with
            | bot =>
                have h0le : (0 : EReal) ≤ polarConvex f xStar :=
                  polarConvex.nonneg f xStar
                have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
                  simp [hpolar] at h0le
                have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
                exact (False.elim (not_le_of_gt hbotlt h0le'))
            | top =>
                exact (False.elim (htop' hpolar))
            | coe r =>
                have hle_r : ∀ ε : ℝ, 0 < ε → r ≤ μ + ε := by
                  intro ε hε
                  have hle' : (r : EReal) ≤ ((μ + ε : ℝ) : EReal) := by
                    simpa [hpolar] using hle_pos ε hε
                  exact (EReal.coe_le_coe_iff).1 hle'
                have hle_rμ : r ≤ μ := by
                  refine le_of_forall_pos_le_add ?_
                  intro ε hε
                  simpa [add_comm, add_left_comm, add_assoc] using (hle_r ε hε)
                simpa [hpolar] using (EReal.coe_le_coe_iff).2 hle_rμ
        simpa [hμ] using hleμ

/-- The Fenchel conjugate of the obverse of a nonnegative closed convex function
vanishing at zero is its polar. -/
lemma obverseConvex.conjugate_eq_polar {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    ERealConvex.fenchelConjugate (obverseConvex f) = polarConvex f := by
  classical
  funext xStar
  apply le_antisymm
  · refine le_sInf ?_
    intro μStar hμStar
    exact
      obverseConvex.conjugate_le_of_polar_feasible (f := f) hf_nonneg
        (xStar := xStar) hμStar
  · exact polarConvex_le_fenchelConjugate_obverseConvex (f := f) hf_nonneg hf_closed hf0 xStar

/-- The obverse of the Fenchel conjugate is the polar. -/
lemma obverseConvex.fenchelConjugate_eq_polar {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    obverseConvex (ERealConvex.fenchelConjugate f) = polarConvex f := by
  have hStar_nonneg : ∀ x, 0 ≤ ERealConvex.fenchelConjugate f x :=
    fenchelConjugate_nonneg_of_nonneg_zero f hf0
  have hStar_closed : ERealFunction.ClosedConvexFunction (ERealConvex.fenchelConjugate f) := by
    have h := fenchelConjugate_closedConvex n f
    exact ⟨h.2, h.1⟩
  have hStar0 : ERealConvex.fenchelConjugate f 0 = 0 :=
    ERealConvex.fenchelConjugate_zero_of_nonneg_zero (f := f) hf_nonneg hf0
  have h_obv :
      obverseConvex (ERealConvex.fenchelConjugate f) =
        polarConvex (ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f)) :=
    obverseConvex.eq_polar_fenchelConjugate (f := ERealConvex.fenchelConjugate f)
      hStar_nonneg hStar_closed hStar0
  have hbiconj :=
    fenchelConjugate_biconjugate_eq_of_nonneg_closedConvex_zero f hf_nonneg hf_closed hf0
  simpa [hbiconj] using h_obv

/-- The obverse of a nonnegative closed convex function vanishing at zero preserves
these three properties and taking the obverse twice recovers the function. Polarity
and Fenchel conjugacy exchange the original function and its obverse, and the polar
and conjugate of the original function are obverses of each other. -/
theorem obverseConvex.involution_and_duality {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf0 : f 0 = 0) (hg : g = obverseConvex f) :
    (∀ x, 0 ≤ g x) ∧
      ERealFunction.ClosedConvexFunction g ∧
        g 0 = 0 ∧
          obverseConvex g = f ∧
            polarConvex f = ERealConvex.fenchelConjugate g ∧
              ERealConvex.fenchelConjugate f = polarConvex g ∧
    obverseConvex (polarConvex f) = ERealConvex.fenchelConjugate f ∧
      obverseConvex (ERealConvex.fenchelConjugate f) = polarConvex f := by
  classical
  subst hg
  let fStar : (Fin n → ℝ) → EReal := ERealConvex.fenchelConjugate f
  have hStar_nonneg : ∀ x, 0 ≤ fStar x := fenchelConjugate_nonneg_of_nonneg_zero f hf0
  have hStar_closed : ERealFunction.ClosedConvexFunction fStar := by
    have h := fenchelConjugate_closedConvex n f
    exact ⟨h.2, h.1⟩
  have hStar0 : fStar 0 = 0 :=
    ERealConvex.fenchelConjugate_zero_of_nonneg_zero (f := f) hf_nonneg hf0
  have h_g_props :=
    polarConvex.preserves_nonneg_closedConvex_zero (n := n)
      (⟨fStar, ⟨hStar_nonneg, hStar_closed, hStar0⟩⟩ :
        {g : (Fin n → ℝ) → EReal //
          (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0})
  have h_obv_eq :
      obverseConvex f = polarConvex fStar :=
    obverseConvex.eq_polar_fenchelConjugate (f := f) hf_nonneg hf_closed hf0
  have h_g_nonneg : ∀ x, 0 ≤ obverseConvex f x := by
    simpa [h_obv_eq] using h_g_props.1
  have h_g_closed : ERealFunction.ClosedConvexFunction (obverseConvex f) := by
    simpa [h_obv_eq] using h_g_props.2.1
  have h_g0 : obverseConvex f 0 = 0 := by
    simpa [h_obv_eq] using h_g_props.2.2
  have h_polar_g :
      polarConvex (obverseConvex f) = ERealConvex.fenchelConjugate f :=
    obverseConvex.polar_eq_fenchelConjugate (f := f) hf_nonneg hf_closed hf0
  have h_conj_g :
      ERealConvex.fenchelConjugate (obverseConvex f) = polarConvex f :=
    obverseConvex.conjugate_eq_polar (f := f) hf_nonneg hf_closed hf0
  have h_invol_f :=
    polarConvex.bipolar_eq_self_on_subtype (n := n)
      (⟨f, ⟨hf_nonneg, hf_closed, hf0⟩⟩ :
        {g : (Fin n → ℝ) → EReal //
          (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0})
  have h_obv_obv : obverseConvex (obverseConvex f) = f := by
    have h_obv_obv' :
        obverseConvex (obverseConvex f) =
          polarConvex (ERealConvex.fenchelConjugate (obverseConvex f)) :=
      obverseConvex.eq_polar_fenchelConjugate (f := obverseConvex f)
        h_g_nonneg h_g_closed h_g0
    calc
      obverseConvex (obverseConvex f) =
          polarConvex (ERealConvex.fenchelConjugate (obverseConvex f)) := h_obv_obv'
      _ = polarConvex (polarConvex f) := by simp [h_conj_g]
      _ = f := by simpa using h_invol_f
  have h_obv_fStar :
      obverseConvex (ERealConvex.fenchelConjugate f) = polarConvex f :=
    obverseConvex.fenchelConjugate_eq_polar (f := f) hf_nonneg hf_closed hf0
  have h_obv_polar : obverseConvex (polarConvex f) = ERealConvex.fenchelConjugate f := by
    have h_obv_conj_g :
        obverseConvex (ERealConvex.fenchelConjugate (obverseConvex f)) =
          polarConvex (obverseConvex f) :=
      obverseConvex.fenchelConjugate_eq_polar (f := obverseConvex f)
        h_g_nonneg h_g_closed h_g0
    simpa [h_conj_g, h_polar_g] using h_obv_conj_g
  refine ⟨h_g_nonneg, h_g_closed, h_g0, ?_, ?_, ?_, h_obv_polar, h_obv_fStar⟩
  · simpa using h_obv_obv
  · simpa using h_conj_g.symm
  · simpa using h_polar_g.symm

/-- Polarity and Fenchel conjugacy commute on nonnegative closed convex functions
vanishing at zero. -/
theorem polarConvex.conjugate_comm {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf0 : f 0 = 0) :
    ERealConvex.fenchelConjugate (polarConvex f) = polarConvex (ERealConvex.fenchelConjugate f) := by
  let g : (Fin n → ℝ) → EReal := obverseConvex f
  rcases
      obverseConvex.involution_and_duality (n := n) (f := f) (g := g)
        hf_nonneg hf_closed hf0 rfl with
    ⟨hg_nonneg, hg_closed, hg0, -, h_polar, h_star, -, -⟩
  have h_biconj : ERealConvex.fenchelConjugate (polarConvex f) = g := by
    have hbiconj :=
      fenchelConjugate_biconjugate_eq_of_nonneg_closedConvex_zero g hg_nonneg
        hg_closed hg0
    calc
      ERealConvex.fenchelConjugate (polarConvex f) =
          ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate g) := by
            simp [h_polar]
      _ = g := by simpa using hbiconj
  have h_bipolar : polarConvex (ERealConvex.fenchelConjugate f) = g := by
    have h_invol :=
      polarConvex.bipolar_eq_self_on_subtype (n := n)
        (⟨g, ⟨hg_nonneg, hg_closed, hg0⟩⟩ :
          {f : (Fin n → ℝ) → EReal //
            (∀ x, 0 ≤ f x) ∧ ERealFunction.ClosedConvexFunction f ∧ f 0 = 0})
    calc
      polarConvex (ERealConvex.fenchelConjugate f) = polarConvex (polarConvex g) := by
        simp [h_star]
      _ = g := by simpa using h_invol
  calc
    ERealConvex.fenchelConjugate (polarConvex f) = g := h_biconj
    _ = polarConvex (ERealConvex.fenchelConjugate f) := by
      simpa using h_bipolar.symm

/-- For a nonnegative closed convex `f` vanishing at zero and `α > 0`, the `α⁻¹` sublevel
of the polar is the `α⁻¹`-scaled image of the `α` sublevel of the Fenchel conjugate. -/
theorem polarConvex.sublevel_inv_eq_smul_conjugate_sublevel {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf0 : f 0 = 0) {α : ℝ} (hα : 0 < α) :
    {xStar | polarConvex f xStar ≤ ((α⁻¹ : ℝ) : EReal)} =
      (α⁻¹) • {xStar | ERealConvex.fenchelConjugate f xStar ≤ (α : EReal)} := by
  have hStar_nonneg : ∀ x, 0 ≤ ERealConvex.fenchelConjugate f x :=
    fenchelConjugate_nonneg_of_nonneg_zero f hf0
  have hStar_closed : ERealFunction.ClosedConvexFunction (ERealConvex.fenchelConjugate f) := by
    have h := fenchelConjugate_closedConvex n f
    exact ⟨h.2, h.1⟩
  have hStar0 : ERealConvex.fenchelConjugate f 0 = 0 :=
    ERealConvex.fenchelConjugate_zero_of_nonneg_zero (f := f) hf_nonneg hf0
  have h_obv :
      polarConvex f = obverseConvex (ERealConvex.fenchelConjugate f) := by
    simpa using
      (obverseConvex.fenchelConjugate_eq_polar (f := f) hf_nonneg hf_closed hf0).symm
  have hαinv : 0 < (α⁻¹) := inv_pos.2 hα
  simpa [inv_inv] using
    (obverseConvex.sublevel_eq_smul (n := n) (f := ERealConvex.fenchelConjugate f)
      (g := polarConvex f) hStar_nonneg hStar_closed hStar0 h_obv (α := α⁻¹) hαinv)

/-- The polar of a nonnegative closed convex `f` vanishing at zero is the obverse of
its Fenchel conjugate. For `α > 0` its `α⁻¹` sublevel is the `α⁻¹`-scaled image
of the `α` sublevel of the conjugate. -/
theorem polarConvex.eq_obverse_conjugate_and_sublevel_inv {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf0 : f 0 = 0) {α : ℝ} (hα : 0 < α) :
    polarConvex f = obverseConvex (ERealConvex.fenchelConjugate f) ∧
      {xStar | polarConvex f xStar ≤ ((α⁻¹ : ℝ) : EReal)} =
        (α⁻¹) • {xStar | ERealConvex.fenchelConjugate f xStar ≤ (α : EReal)} := by
  refine ⟨?_, ?_⟩
  · simpa using
      (obverseConvex.fenchelConjugate_eq_polar (f := f) hf_nonneg hf_closed hf0).symm
  · simpa using
      (polarConvex.sublevel_inv_eq_smul_conjugate_sublevel (f := f) hf_nonneg
        hf_closed hf0 (α := α) hα)
