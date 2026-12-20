/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Cofinite
public import ReasLib.Analysis.Convex.RecessionFunction.Lipschitz
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import Mathlib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.SupportFunction.Separation
import ReasLib.Analysis.Normed.Lp.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz bounds and the effective domain of the conjugate

A proper convex function on real coordinate space has bounded conjugate
effective domain exactly when the function is finite everywhere and globally
Lipschitz. The least Lipschitz constant for the coordinate supremum norm is
the supremum of the coordinate ℓ¹ norms on the conjugate effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 13.
-/

public section

namespace ERealConvex

open ERealFunction

variable {n : ℕ}

/-- The supremum of the coordinate ℓ¹ norms in the effective domain of the
Fenchel conjugate of `f`. -/
@[expose] noncomputable def conjugateDomainRadius (f : (Fin n → ℝ) → EReal) : ℝ :=
  sSup ((fun x : Fin n → ℝ => ‖WithLp.toLp 1 x‖) '' effective_domain (fenchelConjugate f))

/-- A proper convex function with bounded conjugate effective domain is finite everywhere. -/
theorem finite_of_isBounded_conjugateDomain {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f)
    (hbounded : Bornology.IsBounded (effective_domain (fenchelConjugate f))) :
    ∀ z, f z ≠ ⊤ ∧ f z ≠ ⊥ := by
  have hclosedStar' := fenchelConjugate_closedConvex n f
  have hclosedStar : ClosedConvexFunction (fenchelConjugate f) :=
    ⟨hclosedStar'.2, hclosedStar'.1⟩
  have hcofinite := isCofinite_of_isBounded_effectiveDomain _ hclosedStar
    (proper_fenchelConjugate_of_proper n hf) hbounded
  have hdom : effective_domain f = Set.univ := by
    refine SupportFunction.eq_univ_of_coordinate_eq_top _ ?_ ?_ ?_
    · rw [← effectiveDomain_univ_eq_effective_domain]
      exact effectiveDomain_convex hf.1
    · rw [← effectiveDomain_univ_eq_effective_domain]
      exact properConvexFunctionOn_effectiveDomain_nonempty hf
    · rw [support_domain_eq_recession_conjugate f hf]
      exact hcofinite.2.2
  intro z
  have hz : z ∈ effective_domain f := hdom.symm ▸ Set.mem_univ z
  exact ⟨(mem_effective_domain.1 hz).ne, hf.2.2 z (Set.mem_univ z)⟩

/-- A proper convex function with bounded conjugate effective domain has a
global Lipschitz bound with a nonnegative coefficient. -/
theorem exists_lipschitzBound_of_isBounded_conjugateDomain {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f)
    (hbounded : Bornology.IsBounded (effective_domain (fenchelConjugate f))) :
    ∃ α : ℝ, 0 ≤ α ∧ HasLipschitzBound f α := by
  have hfinite := finite_of_isBounded_conjugateDomain hf hbounded
  have hclosed := (closedProper_of_convex_finite hf.1 hfinite).1
  obtain ⟨R, hR, hsupport⟩ := SupportFunction.exists_coordinate_le_mul_norm_of_isBounded _ hbounded
  rw [support_domain_conjugate_eq_recession f hf hclosed] at hsupport
  exact ⟨R, hR, hasLipschitzBound_of_recession_le_mul_norm hfinite hsupport⟩

/-- The image of a bounded coordinate set under the ℓ¹ norm is bounded above. -/
private theorem bddAbove_image_l1_of_isBounded (C : Set (Fin n → ℝ))
    (hbounded : Bornology.IsBounded C) :
    BddAbove ((fun x : Fin n → ℝ => ‖WithLp.toLp 1 x‖) '' C) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbounded
  refine ⟨(n : ℝ) * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsum : (∑ i, ‖x i‖) ≤ (n : ℝ) * ‖x‖ := by
    simpa [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm x
  change ‖WithLp.toLp 1 x‖ ≤ _
  rw [PiLp.norm_eq_of_L1]
  exact hsum.trans (mul_le_mul_of_nonneg_left (hM x hx) (Nat.cast_nonneg _))

/-- Each point of a bounded conjugate effective domain has coordinate ℓ¹ norm
at most the conjugate-domain radius. -/
theorem l1_le_conjugateDomainRadius (f : (Fin n → ℝ) → EReal)
    (hbounded : Bornology.IsBounded (effective_domain (fenchelConjugate f)))
    (xStar : Fin n → ℝ) (hxStar : xStar ∈ effective_domain (fenchelConjugate f)) :
    ‖WithLp.toLp 1 xStar‖ ≤ conjugateDomainRadius f := by
  exact le_csSup (bddAbove_image_l1_of_isBounded _ hbounded) ⟨xStar, hxStar, rfl⟩

/-- The coordinate support of a bounded conjugate effective domain at `y`
is bounded by the conjugate-domain radius times the sup norm of `y`. -/
theorem support_conjugateDomain_le_radius_mul_norm (f : (Fin n → ℝ) → EReal)
    (hbounded : Bornology.IsBounded (effective_domain (fenchelConjugate f))) :
    ∀ y : Fin n → ℝ, SupportFunction.coordinate (effective_domain (fenchelConjugate f)) y ≤
      ((conjugateDomainRadius f * ‖y‖ : ℝ) : EReal) := by
  intro y
  refine (SupportFunction.coordinate_le_coe_iff _ y _).2 fun xStar hxStar => ?_
  have hpair : dotProduct xStar y ≤ ‖WithLp.toLp 1 xStar‖ * ‖y‖ := by
    rw [dotProduct_comm xStar y]
    simpa only [dotProduct, PiLp.norm_eq_of_L1, PiLp.toLp_apply,
      Real.norm_eq_abs, mul_comm ‖y‖] using CoordinatePairing.dot_le_norm_mul_sum_abs y xStar
  exact hpair.trans (mul_le_mul_of_nonneg_right
    (l1_le_conjugateDomainRadius f hbounded xStar hxStar) (norm_nonneg _))

/-- If `f` is finite everywhere and satisfies a global Lipschitz condition with constant `α`,
then any `xStar` with `α < ‖xStar‖₁` lies outside `dom f*` (equivalently, `f* xStar = ⊤`). -/
lemma fenchelConjugate_eq_top_of_lipschitzBound_lt_l1
    {f : (Fin n → Real) → EReal} {α : ℝ}
    (hfinite : ∀ z : Fin n → Real, f z ≠ ⊤ ∧ f z ≠ ⊥) (hα0 : 0 ≤ α)
    (hLip : HasLipschitzBound f α) :
    ∀ xStar : Fin n → Real, α < ‖WithLp.toLp 1 xStar‖ → fenchelConjugate f xStar = ⊤ := by
  classical
  intro xStar hlt
  -- Build a sign vector `s` with `⟪s, xStar⟫ = ‖xStar‖₁`.
  let s := CoordinatePairing.signVertex xStar
  have hs_dot : dotProduct s xStar = ‖WithLp.toLp 1 xStar‖ := by
    simpa only [s, dotProduct, PiLp.norm_eq_of_L1, PiLp.toLp_apply, Real.norm_eq_abs] using
      CoordinatePairing.sum_signVertex_mul xStar
  have hs_norm : ‖s‖ ≤ 1 := CoordinatePairing.norm_signVertex_le_one xStar
  have hδpos : 0 < ‖WithLp.toLp 1 xStar‖ - α := sub_pos.2 hlt
  refine (EReal.eq_top_iff_forall_lt (fenchelConjugate f xStar)).2 ?_
  intro y
  by_cases hN : y + (f 0).toReal + 1 ≤ 0
  · have hy : y < - (f 0).toReal := by linarith
    have h0_ne_top : f 0 ≠ (⊤ : EReal) := (hfinite 0).1
    have h0_ne_bot : f 0 ≠ (⊥ : EReal) := (hfinite 0).2
    have h0_coe : ((f 0).toReal : EReal) = f 0 := EReal.coe_toReal h0_ne_top h0_ne_bot
    have hyE : (y : EReal) < ((- (f 0).toReal : Real) : EReal) :=
      (EReal.coe_lt_coe_iff.2 hy)
    have hval : ((- (f 0).toReal : Real) : EReal) = ((0 ⬝ᵥ xStar : Real) : EReal) - f 0 := by
      rw [EReal.coe_neg, zero_dotProduct, EReal.coe_zero, zero_sub, h0_coe]
    have hle : ((0 ⬝ᵥ xStar : Real) : EReal) - f 0 ≤ fenchelConjugate f xStar := by
      unfold fenchelConjugate
      exact le_sSup ⟨0, rfl⟩
    exact lt_of_lt_of_le (hyE.trans_eq hval) hle
  · have hNpos : 0 < y + (f 0).toReal + 1 := lt_of_not_ge hN
    let t : Real := (y + (f 0).toReal + 1) / (‖WithLp.toLp 1 xStar‖ - α)
    have htpos : 0 < t := div_pos hNpos hδpos
    have ht0 : 0 ≤ t := le_of_lt htpos
    let x : Fin n → Real := t • s
    have hx_ne_top : f x ≠ (⊤ : EReal) := (hfinite x).1
    have hx_ne_bot : f x ≠ (⊥ : EReal) := (hfinite x).2
    have hx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_ne_top hx_ne_bot
    have hxnorm : ‖x‖ ≤ t := by
      have hx_eq : ‖x‖ = |t| * ‖s‖ := by simp [x, norm_smul]
      have hx_eq' : ‖x‖ = t * ‖s‖ := by simp [hx_eq, abs_of_pos htpos]
      calc
        ‖x‖ = t * ‖s‖ := hx_eq'
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hs_norm ht0
        _ = t := by simp
    have hfx_le : (f x).toReal ≤ (f 0).toReal + α * t := by
      have hLip0 : |(f x).toReal - (f 0).toReal| ≤ α * ‖x - 0‖ := by
        simpa using (hLip x 0)
      have hle : (f x).toReal - (f 0).toReal ≤ α * ‖x‖ := by
        have : (f x).toReal - (f 0).toReal ≤ |(f x).toReal - (f 0).toReal| :=
          le_abs_self _
        exact le_trans this (by simpa [sub_eq_add_neg] using hLip0)
      have : (f x).toReal ≤ (f 0).toReal + α * ‖x‖ := by linarith
      have hαt : α * ‖x‖ ≤ α * t := mul_le_mul_of_nonneg_left hxnorm hα0
      exact le_trans this (by linarith)
    have hdotx : dotProduct x xStar = t * ‖WithLp.toLp 1 xStar‖ := by
      have : dotProduct x xStar = t * dotProduct s xStar := by
        simp [x]
      simp [this, hs_dot]
    have hreal_gt : y < dotProduct x xStar - (f x).toReal := by
      have h1 : dotProduct x xStar - (f x).toReal ≥ (t * ‖WithLp.toLp 1 xStar‖) - ((f 0).toReal + α * t) := by
        have hfx : (f x).toReal ≤ (f 0).toReal + α * t := hfx_le
        have : - (f x).toReal ≥ - ((f 0).toReal + α * t) := by linarith
        nlinarith [hdotx, this]
      have htdef : t * (‖WithLp.toLp 1 xStar‖ - α) = y + (f 0).toReal + 1 := by
        have hδne : (‖WithLp.toLp 1 xStar‖ - α) ≠ 0 := ne_of_gt hδpos
        exact div_mul_cancel₀ _ hδne
      have h2 : (t * ‖WithLp.toLp 1 xStar‖) - ((f 0).toReal + α * t) = (y + 1) := by
        have : (t * ‖WithLp.toLp 1 xStar‖) - ((f 0).toReal + α * t) =
            t * (‖WithLp.toLp 1 xStar‖ - α) - (f 0).toReal := by ring
        nlinarith [this, htdef]
      have hge : dotProduct x xStar - (f x).toReal ≥ y + 1 := by
        nlinarith [h1, h2]
      have : y < y + 1 := by linarith
      exact lt_of_lt_of_le this hge
    have hyE :
        (y : EReal) < ((dotProduct x xStar - (f x).toReal : Real) : EReal) :=
      (EReal.coe_lt_coe_iff.2 hreal_gt)
    have hval :
        ((dotProduct x xStar - (f x).toReal : Real) : EReal) =
          ((dotProduct x xStar : Real) : EReal) - f x := by
      rw [EReal.coe_sub, hx_coe]
    have hle : ((dotProduct x xStar : Real) : EReal) - f x ≤ fenchelConjugate f xStar := by
      unfold fenchelConjugate
      exact le_sSup ⟨x, rfl⟩
    exact lt_of_lt_of_le (hyE.trans_eq hval) hle

/-- The conjugate effective domain of a proper convex function is bounded
exactly when the function is everywhere finite and has a global Lipschitz
bound with a nonnegative coefficient. -/
theorem isBounded_conjugateDomain_iff_finite_lipschitz
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f) :
    Bornology.IsBounded (effective_domain (fenchelConjugate f)) ↔
      (∀ z, f z ≠ ⊤ ∧ f z ≠ ⊥) ∧ ∃ α : ℝ, 0 ≤ α ∧ HasLipschitzBound f α := by
  constructor
  · intro hbounded
    exact ⟨finite_of_isBounded_conjugateDomain hf hbounded,
      exists_lipschitzBound_of_isBounded_conjugateDomain hf hbounded⟩
  · rintro ⟨hfinite, α, hα, hLip⟩
    refine isBounded_iff_forall_norm_le.2 ⟨α, fun xStar hxStar => ?_⟩
    have hl1 : ‖WithLp.toLp 1 xStar‖ ≤ α := by
      by_contra! hlt
      exact (mem_effective_domain.1 hxStar).ne
        (fenchelConjugate_eq_top_of_lipschitzBound_lt_l1 hfinite hα hLip xStar hlt)
    refine (pi_norm_le_iff_of_nonneg hα).2 fun i => ?_
    rw [PiLp.norm_eq_of_L1] at hl1
    exact (Finset.single_le_sum (f := fun j : Fin n => ‖xStar j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans hl1

/-- For an everywhere-finite proper convex function with bounded conjugate
effective domain, the conjugate-domain radius is a global Lipschitz bound and
is at most every admissible nonnegative coefficient. -/
theorem lipschitzBound_conjugateDomainRadius_and_minimal
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f)
    (hbounded : Bornology.IsBounded (effective_domain (fenchelConjugate f)))
    (hfinite : ∀ z, f z ≠ ⊤ ∧ f z ≠ ⊥) :
    HasLipschitzBound f (conjugateDomainRadius f) ∧
      ∀ α : ℝ, 0 ≤ α → HasLipschitzBound f α → conjugateDomainRadius f ≤ α := by
  have hclosed := (closedProper_of_convex_finite hf.1 hfinite).1
  have hsupport := support_conjugateDomain_le_radius_mul_norm f hbounded
  rw [support_domain_conjugate_eq_recession f hf hclosed] at hsupport
  refine ⟨hasLipschitzBound_of_recession_le_mul_norm hfinite hsupport, ?_⟩
  intro α hα hLip
  have hne : (effective_domain (fenchelConjugate f)).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty (proper_fenchelConjugate_of_proper n hf)
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨xStar, hxStar, rfl⟩
  by_contra! hlt
  exact (mem_effective_domain.1 hxStar).ne
    (fenchelConjugate_eq_top_of_lipschitzBound_lt_l1 hfinite hα hLip xStar hlt)

end ERealConvex
