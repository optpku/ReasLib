/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.MonotoneRay
public import ReasLib.Analysis.Convex.Gauge.Polar
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.Gauge.Closed
public import ReasLib.Analysis.Convex.Gauge.Like
import ReasLib.Analysis.Convex.Gauge.PolarSupport
import Mathlib.Tactic.Linarith

/-!
# Composition of gauges with scalar functions

Composing a finite gauge with a nondecreasing scalar function that is
closed and convex on the nonnegative ray and finite at a positive
argument gives a proper convex function. A separate epigraph argument
gives lower semicontinuity when a scalar function with closed epigraph
on that ray is composed with a continuous nonnegative function.

For a closed gauge and a nondecreasing scalar function that fixes positive
infinity and is finite at a positive argument, the Fenchel conjugate of
the composition is the monotone conjugate of the scalar function on the
nonnegative ray evaluated at the polar gauge. The module also relates
sublevel sets of these compositions to sublevel sets of their gauges.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Matrix

/-- Sublevels of `g⁺ ∘ kᵒ` are `kᵒ`-sublevels at the real cutoff. -/
lemma sublevel_monotoneConjugate_comp_polarGauge_eq_sublevel_polarGauge_csSup {n : ℕ}
    {k : (Fin n → ℝ) → EReal} {g : EReal → EReal} (hg_top : g ⊤ = ⊤)
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) {αr : ℝ}
    (hA_bdd : BddAbove
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)})
    (hA_nonempty :
      ({s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)}).Nonempty) :
    {xStar | monotoneConjugateERealNonneg g (polarGauge k xStar) ≤ (αr : EReal)} =
      {xStar |
        polarGauge k xStar ≤
          ((sSup
              {s : ℝ | 0 ≤ s ∧
                monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)} : ℝ) : EReal)} := by
  ext xStar
  exact monotoneConjugateERealNonneg_le_iff_le_csSup hg_top hζ hA_bdd hA_nonempty
    (polarGauge_nonneg xStar)

/-- Sublevels of `g ∘ k` are contained in the `k`-sublevel at the `sSup` cutoff. -/
lemma sublevel_comp_subset_sublevel_gauge_sSup {n : ℕ} {k : (Fin n → ℝ) → EReal}
    {g : EReal → EReal} (hk : IsGauge k) {α : EReal} :
    {x | g (k x) ≤ α} ⊆ {x | k x ≤ sSup {t : EReal | 0 ≤ t ∧ g t ≤ α}} := by
  intro x hx
  have hkx_nonneg : (0 : EReal) ≤ k x := hk.2.1 x
  have hxmem : k x ∈ {t : EReal | 0 ≤ t ∧ g t ≤ α} := ⟨hkx_nonneg, hx⟩
  exact le_sSup hxmem

/-- If `f x = g (k x)` for a closed gauge `k` and a monotone profile `g` that is finite at
some positive real and sends `⊤` to `⊤`, then the Fenchel conjugate of `f` is the
nonnegative-ray monotone conjugate of `g` evaluated at the polar gauge of `k`. -/
lemma ERealConvex.fenchelConjugate_closedGauge_comp {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {k : (Fin n → ℝ) → EReal} {g : EReal → EReal}
    (hk : IsClosedGauge k) (hfg : f = fun x => g (k x)) (hg_mono : Monotone g)
    (hg_top : g ⊤ = ⊤)
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) :
    ∀ xStar : Fin n → ℝ,
      ERealConvex.fenchelConjugate f xStar = monotoneConjugateERealNonneg g (polarGauge k xStar) := by
  classical
  intro xStar
  apply le_antisymm
  · by_cases hpol_top : polarGauge k xStar = ⊤
    · have htop' :
          monotoneConjugateERealNonneg g (polarGauge k xStar) = ⊤ := by
        simpa [hpol_top] using
          monotoneConjugateERealNonneg_top_of_exists_finite (g := g) hζ
      simp [htop']
    ·
      have hle : ∀ x : Fin n → ℝ,
          ((x ⬝ᵥ xStar : ℝ) : EReal) - f x ≤
            monotoneConjugateERealNonneg g (polarGauge k xStar) := by
        intro x
        by_cases hkx_top : k x = ⊤
        · have hfx : f x = ⊤ := by simp [hfg, hkx_top, hg_top]
          simp [hfx]
        · have hkx_nonneg : (0 : EReal) ≤ k x := (hk.1).2.1 x
          have hdot_le :
              ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ k x * polarGauge k xStar :=
            inner_le_mul_polarGauge (hk := hk.1) (x := x) (xStar := xStar) hkx_top hpol_top
          have hterm_le :
              ((x ⬝ᵥ xStar : ℝ) : EReal) - g (k x) ≤
                k x * polarGauge k xStar - g (k x) :=
            by
              have h := add_le_add_left hdot_le (- g (k x))
              simpa [sub_eq_add_neg] using h
          have hterm_le2 :
              k x * polarGauge k xStar - g (k x) ≤
                monotoneConjugateERealNonneg g (polarGauge k xStar) :=
            term_le_monotoneConjugateERealNonneg (g := g) (s := polarGauge k xStar)
              (t := k x) hkx_nonneg
          simpa [hfg] using hterm_le.trans hterm_le2
      have hle_iSup :
          iSup (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x) ≤
            monotoneConjugateERealNonneg g (polarGauge k xStar) :=
        iSup_le hle
      simpa [fenchelConjugate_eq_iSup] using hle_iSup
  ·
    unfold monotoneConjugateERealNonneg
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases ht_top : t = ⊤
    · simp [ht_top, hg_top]
    ·
      have ht_ne_bot : t ≠ (⊥ : EReal) := by
        intro hbot
        rw [hbot] at ht
        have hbot_lt : (⊥ : EReal) < (0 : EReal) := by
          simp
        exact (not_le_of_gt hbot_lt) ht
      set r : ℝ := t.toReal
      have ht_eq : (r : EReal) = t := by
        exact EReal.coe_toReal (x := t) ht_top ht_ne_bot
      have hr_nonneg : 0 ≤ r := by
        have : (0 : EReal) ≤ (r : EReal) := by simpa [ht_eq] using ht
        exact (EReal.coe_le_coe_iff).1 this
      let C : Set (Fin n → ℝ) := {y | k y ≤ (1 : EReal)}
      have hpol_r : t * polarGauge k xStar = polarGauge k (r • xStar) := by
        have hkpol : IsGauge (polarGauge k) := polarGauge_isGauge (k := k)
        calc
          t * polarGauge k xStar = ((r : ℝ) : EReal) * polarGauge k xStar := by
            simp [ht_eq]
          _ = polarGauge k (r • xStar) := by
            simpa using (hkpol.2.2.1 xStar r hr_nonneg).symm
      have hpol_support :
          polarGauge k (r • xStar) = SupportFunction.coordinate C (r • xStar) := by
        exact (SupportFunction.coordinate_unitSublevel_eq_polarGauge hk.1 (r • xStar)).symm
      have hle_support :
          SupportFunction.coordinate C (r • xStar) - g t ≤ ERealConvex.fenchelConjugate f xStar := by
        by_cases hgtop : g t = ⊤
        ·
          have hbot : SupportFunction.coordinate C (r • xStar) - g t = (⊥ : EReal) := by
            simp [hgtop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
          simp [hbot]
        ·
          by_cases hgbot : g t = ⊥
          ·
            have h0bot : g (0 : EReal) = ⊥ := by
              have hle0 : g (0 : EReal) ≤ g t := hg_mono (by simpa using ht)
              have hle0' : g (0 : EReal) ≤ (⊥ : EReal) := by simpa [hgbot] using hle0
              exact le_bot_iff.mp hle0'
            have hf0 : f 0 = ⊥ := by
              have hk0 : k 0 = 0 := (hk.1).2.2.2
              simp [hfg, hk0, h0bot]
            have htop_term :
                ((0 ⬝ᵥ xStar : ℝ) : EReal) - f 0 = (⊤ : EReal) := by
              have hdot : (0 ⬝ᵥ xStar : ℝ) = 0 := by simp
              simp [hdot, hf0]
            have htop_le : (⊤ : EReal) ≤ ERealConvex.fenchelConjugate f xStar := by
              have hle' :
                  ((0 ⬝ᵥ xStar : ℝ) : EReal) - f 0 ≤
                    iSup (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x) :=
                le_iSup (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x) 0
              have hle'' :
                  (⊤ : EReal) ≤
                    iSup (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x) := by
                have hle'' := hle'
                rw [htop_term] at hle''
                exact hle''
              simpa [fenchelConjugate_eq_iSup] using hle''
            have hfen_top : ERealConvex.fenchelConjugate f xStar = ⊤ := top_le_iff.mp htop_le
            simp [hfen_top]
          ·
            lift g t to ℝ using ⟨hgtop, hgbot⟩ with μ hμ
            have hμ' : g t = (μ : EReal) := hμ.symm
            set A : Set EReal :=
              (fun y => ((dotProduct y (r • xStar) : ℝ) : EReal)) '' C
            set B : Set EReal :=
              {z : EReal | ∃ y ∈ C, z = ((dotProduct y (r • xStar) : ℝ) : EReal) - g t}
            have hterm :
                ∀ y ∈ C,
                  ((y ⬝ᵥ (r • xStar) : ℝ) : EReal) - g t ≤
                    ERealConvex.fenchelConjugate f xStar := by
              intro y hyC
              have hdot :
                  (y ⬝ᵥ (r • xStar) : ℝ) = ((r • y) ⬝ᵥ xStar : ℝ) := by
                simp [dotProduct_smul, smul_dotProduct]
              have hk_y : k y ≤ (1 : EReal) := hyC
              have hkxy : k (r • y) = ((r : ℝ) : EReal) * k y :=
                hk.1.2.2.1 y r hr_nonneg
              have hkxy_le : k (r • y) ≤ (r : EReal) := by
                have hmul_le :
                    ((r : ℝ) : EReal) * k y ≤ ((r : ℝ) : EReal) * (1 : EReal) := by
                  refine mul_le_mul_of_nonneg_left hk_y ?_
                  exact_mod_cast hr_nonneg
                have hmul : ((r : ℝ) : EReal) * (1 : EReal) = (r : EReal) := by simp
                simpa [hkxy, hmul] using hmul_le
              have hgle : g (k (r • y)) ≤ g t := by
                have hle : g (k (r • y)) ≤ g ((r : ℝ) : EReal) := hg_mono hkxy_le
                simpa [ht_eq] using hle
              have hsub :
                  ((r • y ⬝ᵥ xStar : ℝ) : EReal) - g t ≤
                    ((r • y ⬝ᵥ xStar : ℝ) : EReal) - g (k (r • y)) := by
                have hneg : - g t ≤ - g (k (r • y)) := (EReal.neg_le_neg_iff).2 hgle
                have hle' := add_le_add_left hneg ((r • y ⬝ᵥ xStar : ℝ) : EReal)
                simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hle'
              have hfenchel :
                  ((r • y ⬝ᵥ xStar : ℝ) : EReal) - g (k (r • y)) ≤
                    ERealConvex.fenchelConjugate f xStar := by
                have hle :
                    ((r • y ⬝ᵥ xStar : ℝ) : EReal) - f (r • y) ≤
                      ERealConvex.fenchelConjugate f xStar := by
                  have hle' :
                      ((r • y ⬝ᵥ xStar : ℝ) : EReal) - f (r • y) ≤
                        iSup (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x) :=
                    le_iSup (fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - f x) (r • y)
                  simpa [fenchelConjugate_eq_iSup] using hle'
                simpa [hfg] using hle
              have hterm :
                  ((y ⬝ᵥ (r • xStar) : ℝ) : EReal) - g t ≤
                    ERealConvex.fenchelConjugate f xStar := by
                simpa [hdot] using hsub.trans hfenchel
              exact hterm
            have hLUB : IsLUB B (SupportFunction.coordinate C (r • xStar) - g t) := by
              refine ⟨?ub, ?lub⟩
              · intro z hz
                rcases hz with ⟨y, hyC, rfl⟩
                have hmem :
                    ((dotProduct y (r • xStar) : ℝ) : EReal) ∈ A := ⟨y, hyC, rfl⟩
                have hle : ((dotProduct y (r • xStar) : ℝ) : EReal) ≤ sSup A := le_sSup hmem
                have hle' := add_le_add_right hle (- g t)
                simpa [SupportFunction.coordinate_apply, A, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
                  using hle'
              · intro u hu
                have hupperA : ∀ z ∈ A, z ≤ u + g t := by
                  intro z hz
                  rcases hz with ⟨y, hyC, rfl⟩
                  have hzB :
                      ((dotProduct y (r • xStar) : ℝ) : EReal) - g t ∈ B := ⟨y, hyC, rfl⟩
                  have hleB : ((dotProduct y (r • xStar) : ℝ) : EReal) - g t ≤ u := hu hzB
                  have hleB' := add_le_add_left hleB (g t)
                  have hleB'' :
                      ((dotProduct y (r • xStar) : ℝ) : EReal) - (μ : EReal) + (μ : EReal) ≤
                        u + (μ : EReal) := by
                    simpa [hμ'] using hleB'
                  have hleB''' :
                      ((dotProduct y (r • xStar) : ℝ) : EReal) ≤ u + (μ : EReal) := by
                    simpa [EReal.sub_add_cancel] using hleB''
                  simpa [hμ', add_comm] using hleB'''
                have hsup_le : sSup A ≤ u + g t := sSup_le hupperA
                have hle' := add_le_add_right hsup_le (- g t)
                have hle'' :
                    SupportFunction.coordinate C (r • xStar) - g t ≤ u + g t - g t := by
                  simpa [SupportFunction.coordinate_apply, A, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
                    using hle'
                have hle''' :
                    SupportFunction.coordinate C (r • xStar) - (μ : EReal) ≤ u + (μ : EReal) - (μ : EReal) := by
                  simpa [hμ'] using hle''
                have hle'''' : SupportFunction.coordinate C (r • xStar) - (μ : EReal) ≤ u := by
                  simpa [EReal.add_sub_cancel_right] using hle'''
                simpa [hμ] using hle''''
            have hsup_eq : sSup B = SupportFunction.coordinate C (r • xStar) - g t :=
              (IsLUB.sSup_eq hLUB)
            have hsup_le : sSup B ≤ ERealConvex.fenchelConjugate f xStar := by
              refine sSup_le ?_
              rintro _ ⟨y, hyC, rfl⟩
              exact hterm y hyC
            have hsup_le' :
                SupportFunction.coordinate C (r • xStar) - (μ : EReal) ≤ ERealConvex.fenchelConjugate f xStar := by
              have hsup_le'' := hsup_le
              rw [hsup_eq] at hsup_le''
              rw [hμ'] at hsup_le''
              exact hsup_le''
            exact hsup_le'
      calc
        t * polarGauge k xStar - g t =
            polarGauge k (r • xStar) - g t := by simp [hpol_r]
        _ = SupportFunction.coordinate C (r • xStar) - g t := by simp [hpol_support]
        _ ≤ ERealConvex.fenchelConjugate f xStar := hle_support

open scoped Pointwise

/-- If `f = g ∘ k` with `k` a closed gauge and `g` monotone, equal to `⊤` at `⊤`,
and finite at some positive real, then the Fenchel conjugate of `f` is gauge-like. At each
dual vector it equals the nonnegative-ray monotone conjugate of `g` evaluated at the polar gauge of `k`. -/
theorem fenchelConjugate_eq_monotoneConjugate_polarGauge_of_comp {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {k : (Fin n → ℝ) → EReal} {g : EReal → EReal}
    (hk : IsClosedGauge k) (hfg : f = fun x => g (k x)) (hg_mono : Monotone g)
    (hg_top : g ⊤ = ⊤)
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) :
    IsGaugeLike (ERealConvex.fenchelConjugate f) ∧
      ∀ xStar : Fin n → ℝ,
        ERealConvex.fenchelConjugate f xStar = monotoneConjugateERealNonneg g (polarGauge k xStar) := by
  classical
  have hformula :
      ∀ xStar : Fin n → ℝ,
        ERealConvex.fenchelConjugate f xStar = monotoneConjugateERealNonneg g (polarGauge k xStar) :=
    ERealConvex.fenchelConjugate_closedGauge_comp (hk := hk) (hfg := hfg)
      (hg_mono := hg_mono) (hg_top := hg_top) hζ
  have hgl : IsGaugeLike (ERealConvex.fenchelConjugate f) := by
    let gPlus : EReal → EReal := monotoneConjugateERealNonneg g
    let kStar : (Fin n → ℝ) → EReal := polarGauge k
    have hkStar : IsGauge kStar := by
      simpa [kStar] using (polarGauge_isGauge (k := k))
    have hconv : ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) (ERealConvex.fenchelConjugate f) := by
      have hclosed := _root_.fenchelConjugate_closedConvex n f
      have hconv' : ConvexFunction (ERealConvex.fenchelConjugate f) := hclosed.2
      simpa [ConvexFunction] using hconv'
    have h0_le :
        ∀ xStar : Fin n → ℝ, ERealConvex.fenchelConjugate f 0 ≤ ERealConvex.fenchelConjugate f xStar := by
      intro xStar
      have hmon := monotoneConjugateERealNonneg_mono (g := g)
      have hk0 : kStar 0 = 0 := by simpa [kStar] using hkStar.2.2.2
      have hk_nonneg : (0 : EReal) ≤ kStar xStar := by
        simpa [kStar] using hkStar.2.1 xStar
      have hle : gPlus (kStar 0) ≤ gPlus (kStar xStar) :=
        hmon (by simpa [hk0] using hk_nonneg)
      simpa [hformula, gPlus, kStar, hk0] using hle
    have hmin : ERealConvex.fenchelConjugate f 0 = sInf (Set.range (ERealConvex.fenchelConjugate f)) := by
      apply le_antisymm
      · refine le_sInf ?_
        intro y hy
        rcases hy with ⟨x, rfl⟩
        exact h0_le x
      · exact sInf_le ⟨0, rfl⟩
    refine ⟨hconv, hmin, ?_⟩
    intro α β hα0 hαtop hβ0 hβtop
    have hαtop' : α ≠ ⊤ := ne_of_lt hαtop
    have hβtop' : β ≠ ⊤ := ne_of_lt hβtop
    have hαbot : α ≠ ⊥ := by
      intro hbot
      have hα0' := hα0
      simp [hbot] at hα0'
    have hβbot : β ≠ ⊥ := by
      intro hbot
      have hβ0' := hβ0
      simp [hbot] at hβ0'
    set αr : ℝ := α.toReal
    set βr : ℝ := β.toReal
    have hαcoe : (αr : EReal) = α := by
      simpa [αr] using (EReal.coe_toReal (x := α) hαtop' hαbot)
    have hβcoe : (βr : EReal) = β := by
      simpa [βr] using (EReal.coe_toReal (x := β) hβtop' hβbot)
    have hα0' : gPlus (0 : EReal) < α := by
      have hk0 : kStar 0 = 0 := by simpa [kStar] using hkStar.2.2.2
      simpa [hformula, gPlus, kStar, hk0] using hα0
    have hβ0' : gPlus (0 : EReal) < β := by
      have hk0 : kStar 0 = 0 := by simpa [kStar] using hkStar.2.2.2
      simpa [hformula, gPlus, kStar, hk0] using hβ0
    let Aα : Set ℝ := {s : ℝ | 0 ≤ s ∧ gPlus (s : EReal) ≤ (αr : EReal)}
    let Aβ : Set ℝ := {s : ℝ | 0 ≤ s ∧ gPlus (s : EReal) ≤ (βr : EReal)}
    let rα : ℝ := sSup Aα
    let rβ : ℝ := sSup Aβ
    have hAα_bdd : BddAbove Aα := by
      simpa [Aα, gPlus] using
        (bddAbove_cutoff_real_of_monotoneConjugateERealNonneg_of_exists_finite (g := g) hζ
          (αr := αr))
    have hAβ_bdd : BddAbove Aβ := by
      simpa [Aβ, gPlus] using
        (bddAbove_cutoff_real_of_monotoneConjugateERealNonneg_of_exists_finite (g := g) hζ
          (αr := βr))
    have hAα_nonempty : Aα.Nonempty := by
      refine ⟨0, ?_⟩
      refine ⟨by simp, ?_⟩
      exact le_of_lt (by simpa [hαcoe] using hα0')
    have hAβ_nonempty : Aβ.Nonempty := by
      refine ⟨0, ?_⟩
      refine ⟨by simp, ?_⟩
      exact le_of_lt (by simpa [hβcoe] using hβ0')
    have hsubα :
        {xStar | gPlus (kStar xStar) ≤ (αr : EReal)} =
          {xStar | kStar xStar ≤ (rα : EReal)} := by
      simpa [Aα, rα, gPlus, kStar] using
        (sublevel_monotoneConjugate_comp_polarGauge_eq_sublevel_polarGauge_csSup (k := k) (g := g)
          hg_top hζ (αr := αr) hAα_bdd hAα_nonempty)
    have hsubβ :
        {xStar | gPlus (kStar xStar) ≤ (βr : EReal)} =
          {xStar | kStar xStar ≤ (rβ : EReal)} := by
      simpa [Aβ, rβ, gPlus, kStar] using
        (sublevel_monotoneConjugate_comp_polarGauge_eq_sublevel_polarGauge_csSup (k := k) (g := g)
          hg_top hζ (αr := βr) hAβ_bdd hAβ_nonempty)
    have h0_ne_bot : gPlus (0 : EReal) ≠ ⊥ := by
      rcases hζ with ⟨ζ, hζpos, hζtop, hζbot⟩
      have hterm :
          (ζ : EReal) * (0 : EReal) - g (ζ : EReal) ≤ gPlus (0 : EReal) :=
        term_le_monotoneConjugateERealNonneg (g := g) (s := (0 : EReal)) (t := (ζ : EReal))
          (by exact_mod_cast (le_of_lt hζpos))
      have hterm' : (- g (ζ : EReal)) ≤ gPlus (0 : EReal) := by simpa using hterm
      intro hbot
      have hle : (- g (ζ : EReal)) ≤ (⊥ : EReal) := by simpa [hbot] using hterm'
      have hbot' : - g (ζ : EReal) = (⊥ : EReal) := le_bot_iff.mp hle
      have hco : ((g (ζ : EReal)).toReal : EReal) = g (ζ : EReal) := by
        simpa using (EReal.coe_toReal (x := g (ζ : EReal)) hζtop hζbot)
      have hneg_coe : ((- (g (ζ : EReal)).toReal : ℝ) : EReal) = - g (ζ : EReal) := by
        simp [hco]
      have hne : ((- (g (ζ : EReal)).toReal : ℝ) : EReal) ≠ (⊥ : EReal) := by
        simp
      exact hne (by simpa [hneg_coe] using hbot')
    have hcutoff :
        (rα = 0 ∧ rβ = 0) ∨ (0 < rα ∧ 0 < rβ) := by
      simpa [Aα, Aβ, rα, rβ, gPlus] using
        (cutoff_pos_or_all_zero_of_monotoneConjugateERealNonneg (g := g) hg_top h0_ne_bot
          (αr := αr) (βr := βr) (by simpa [gPlus, hαcoe] using hα0')
          (by simpa [gPlus, hβcoe] using hβ0')
          hAα_bdd hAβ_bdd)
    rcases hcutoff with ⟨hαz, hβz⟩ | ⟨hαpos, hβpos⟩
    · refine ⟨1, by norm_num, ?_⟩
      have hsubα' :
          {xStar | ERealConvex.fenchelConjugate f xStar ≤ α} =
            {xStar | kStar xStar ≤ (0 : EReal)} := by
        have hsubα'' :
            {xStar | gPlus (kStar xStar) ≤ α} =
              {xStar | kStar xStar ≤ (0 : EReal)} := by
          simpa [hαcoe, hαz] using hsubα
        simpa [hformula, gPlus, kStar] using hsubα''
      have hsubβ' :
          {xStar | ERealConvex.fenchelConjugate f xStar ≤ β} =
            {xStar | kStar xStar ≤ (0 : EReal)} := by
        have hsubβ'' :
            {xStar | gPlus (kStar xStar) ≤ β} =
              {xStar | kStar xStar ≤ (0 : EReal)} := by
          simpa [hβcoe, hβz] using hsubβ
        simpa [hformula, gPlus, kStar] using hsubβ''
      calc
        {xStar | ERealConvex.fenchelConjugate f xStar ≤ α} =
            {xStar | kStar xStar ≤ (0 : EReal)} := hsubα'
        _ = (1 : ℝ) • {xStar | kStar xStar ≤ (0 : EReal)} := by
          simp
        _ = (1 : ℝ) • {xStar | ERealConvex.fenchelConjugate f xStar ≤ β} := by
          rw [hsubβ']
    · refine ⟨rα / rβ, by exact div_pos hαpos hβpos, ?_⟩
      have hsubα' :
          {xStar | ERealConvex.fenchelConjugate f xStar ≤ α} =
            {xStar | kStar xStar ≤ (rα : EReal)} := by
        have hsubα'' :
            {xStar | gPlus (kStar xStar) ≤ α} =
              {xStar | kStar xStar ≤ (rα : EReal)} := by
          simpa [hαcoe] using hsubα
        simpa [hformula, gPlus, kStar] using hsubα''
      have hsubβ' :
          {xStar | ERealConvex.fenchelConjugate f xStar ≤ β} =
            {xStar | kStar xStar ≤ (rβ : EReal)} := by
        have hsubβ'' :
            {xStar | gPlus (kStar xStar) ≤ β} =
              {xStar | kStar xStar ≤ (rβ : EReal)} := by
          simpa [hβcoe] using hsubβ
        simpa [hformula, gPlus, kStar] using hsubβ''
      have hαsmul :
          {xStar | kStar xStar ≤ (rα : EReal)} =
            rα • {xStar | kStar xStar ≤ (1 : EReal)} :=
        sublevel_eq_smul_sublevel_one_of_isGauge hkStar hαpos
      have hβsmul :
          {xStar | kStar xStar ≤ (rβ : EReal)} =
            rβ • {xStar | kStar xStar ≤ (1 : EReal)} :=
        sublevel_eq_smul_sublevel_one_of_isGauge hkStar hβpos
      have hmul : (rα / rβ) * rβ = rα := by
        field_simp [ne_of_gt hβpos]
      calc
        {xStar | ERealConvex.fenchelConjugate f xStar ≤ α}
            = rα • {xStar | kStar xStar ≤ (1 : EReal)} := by
          rw [hsubα']
          exact hαsmul
        _ = (rα / rβ) • (rβ • {xStar | kStar xStar ≤ (1 : EReal)}) := by
          simp [smul_smul, hmul]
        _ = (rα / rβ) • {xStar | ERealConvex.fenchelConjugate f xStar ≤ β} := by
          rw [hsubβ', hβsmul]
  exact ⟨hgl, hformula⟩

/-- A monotone profile that is convex with closed epigraph on the nonnegative ray
and is finite at a positive real gives a convex composition with a finite gauge. -/
theorem IsGauge.convexFunction_comp_profile {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk_gauge : IsGauge k) (hk_finite : ∀ x, k x ≠ ⊤) {g : EReal → EReal}
    (hgζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hg_mono : Monotone g)
    (hg_convex :
      ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))) :
    ConvexFunction (fun x ↦ g (k x)) := by
  classical
  let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
  have h0_ne_bot : g (0 : EReal) ≠ ⊥ :=
    g0_ne_bot_of_convex_closed_and_exists_finite_nonneg (g := g) hg_convex hg_closed hgζ
  have hnotbot_f : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ ⊥ := by
    intro x hx
    have hk_nonneg : (0 : EReal) ≤ k x := hk_gauge.2.1 x
    exact monotone_ne_bot_of_nonneg (g := g) hg_mono h0_ne_bot (k x) hk_nonneg
  have hnotbot_k : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), k x ≠ ⊥ := by
    intro x hx
    exact IsGauge.ne_bot hk_gauge x
  have hseg_k :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
        ∀ y ∈ (Set.univ : Set (Fin n → ℝ)),
          ∀ t : ℝ, 0 < t → t < 1 →
            k ((1 - t) • x + t • y) ≤
              ((1 - t : ℝ) : EReal) * k x + ((t : ℝ) : EReal) * k y :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → ℝ))) (f := k)
        (hC := convex_univ) (hnotbot := hnotbot_k)).1 hk_gauge.1
  let S : Set (Fin 1 → ℝ) := {t : Fin 1 → ℝ | 0 ≤ t 0}
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx0 : 0 ≤ x 0 := hx
    have hy0 : 0 ≤ y 0 := hy
    have hcomb : 0 ≤ a * x 0 + b * y 0 := by nlinarith
    simpa [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb
  have hnotbot_g : ∀ t ∈ S, g (t 0 : EReal) ≠ ⊥ := by
    intro t ht
    have ht0 : 0 ≤ t 0 := by simpa [S] using ht
    have hmono_ne_bot := monotone_ne_bot_of_nonneg (g := g) hg_mono h0_ne_bot
    exact hmono_ne_bot (t 0 : EReal) (by exact_mod_cast ht0)
  have hseg_g :
      ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
        g (((1 - t) • x + t • y) 0 : EReal) ≤
          ((1 - t : ℝ) : EReal) * g (x 0 : EReal) + ((t : ℝ) : EReal) * g (y 0 : EReal) :=
    (convexFunctionOn_iff_segment_inequality (C := S)
        (f := fun t : Fin 1 → ℝ ↦ g (t 0 : EReal)) (hC := hSconv) (hnotbot := hnotbot_g)).1
      hg_convex
  have hseg_f :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
        ∀ y ∈ (Set.univ : Set (Fin n → ℝ)),
          ∀ t : ℝ, 0 < t → t < 1 →
            f ((1 - t) • x + t • y) ≤
              ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
    intro x hx y hy t ht0 ht1
    have hk_ineq := hseg_k x (by simp) y (by simp) t ht0 ht1
    have hmono_ineq :
        g (k ((1 - t) • x + t • y)) ≤
          g (((1 - t : ℝ) : EReal) * k x + ((t : ℝ) : EReal) * k y) := hg_mono hk_ineq
    let rx : ℝ := (k x).toReal
    let ry : ℝ := (k y).toReal
    have hkx : k x = (rx : EReal) :=
      (EReal.coe_toReal (hk_finite x) (hk_gauge.ne_bot x)).symm
    have hky : k y = (ry : EReal) :=
      (EReal.coe_toReal (hk_finite y) (hk_gauge.ne_bot y)).symm
    have hrx : 0 ≤ rx := by
      apply EReal.coe_le_coe_iff.mp
      rw [← hkx, EReal.coe_zero]
      exact hk_gauge.2.1 x
    have hry : 0 ≤ ry := by
      apply EReal.coe_le_coe_iff.mp
      rw [← hky, EReal.coe_zero]
      exact hk_gauge.2.1 y
    have hcomb :
        ((1 - t : ℝ) : EReal) * k x + ((t : ℝ) : EReal) * k y =
          (((1 - t) * rx + t * ry : ℝ) : EReal) := by
      simp [hkx, hky, EReal.coe_mul, EReal.coe_add]
    let tx : Fin 1 → ℝ := fun _ ↦ rx
    let ty : Fin 1 → ℝ := fun _ ↦ ry
    have htx : tx ∈ S := by
      exact hrx
    have hty : ty ∈ S := by
      exact hry
    have hseg_g' := hseg_g tx htx ty hty t ht0 ht1
    have hconv_g' :
        g (((1 - t) * rx + t * ry : ℝ) : EReal) ≤
          ((1 - t : ℝ) : EReal) * g (rx : EReal) + ((t : ℝ) : EReal) * g (ry : EReal) := by
      simpa [tx, ty, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hseg_g'
    have hmono_ineq' :
        f ((1 - t) • x + t • y) ≤ g (((1 - t) * rx + t * ry : ℝ) : EReal) := by
      rw [← hcomb]
      exact hmono_ineq
    have hconv_g'' :
        g (((1 - t) * rx + t * ry : ℝ) : EReal) ≤
          ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
      simpa [f, hkx, hky] using hconv_g'
    exact hmono_ineq'.trans hconv_g''
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    refine (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → ℝ)))
        (f := f) (hC := convex_univ) (hnotbot := hnotbot_f)).2 ?_
    exact hseg_f
  simpa [ConvexFunction] using hconv_on

/-- A monotone profile that is convex with closed epigraph on the nonnegative ray
and is finite at a positive real gives a proper convex composition with a finite gauge. -/
theorem IsGauge.properConvexFunctionOn_comp_profile {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk_gauge : IsGauge k) (hk_finite : ∀ x, k x ≠ ⊤) {g : EReal → EReal}
    (hgζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hg_mono : Monotone g)
    (hg_convex :
      ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun x ↦ g (k x)) := by
  classical
  let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
  have h0_ne_bot : g (0 : EReal) ≠ ⊥ :=
    g0_ne_bot_of_convex_closed_and_exists_finite_nonneg (g := g) hg_convex hg_closed hgζ
  rcases hgζ with ⟨ζ, hζpos, hζtop, hζbot⟩
  have h0_ne_top : g (0 : EReal) ≠ ⊤ := by
    have hle : g (0 : EReal) ≤ g (ζ : EReal) := by
      have hz : (0 : EReal) ≤ (ζ : EReal) := by exact_mod_cast (le_of_lt hζpos)
      exact hg_mono hz
    intro h0top
    have htop : (⊤ : EReal) ≤ g (ζ : EReal) := by simpa [h0top] using hle
    exact hζtop (top_le_iff.mp htop)
  have hconv : ConvexFunction f :=
    hk_gauge.convexFunction_comp_profile hk_finite ⟨ζ, hζpos, hζtop, hζbot⟩
      hg_mono hg_convex hg_closed
  have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    simpa [ConvexFunction] using hconv
  have hnotbot : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ ⊥ := by
    intro x hx
    have hk_nonneg : (0 : EReal) ≤ k x := hk_gauge.2.1 x
    exact monotone_ne_bot_of_nonneg (g := g) hg_mono h0_ne_bot (k x) hk_nonneg
  have hne_epi : Set.Nonempty (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
    refine ⟨(0, (g (0 : EReal)).toReal), ?_⟩
    have hco : ((g (0 : EReal)).toReal : EReal) = g (0 : EReal) := by
      simpa using (EReal.coe_toReal (x := g (0 : EReal)) h0_ne_top h0_ne_bot)
    have hk0 : k 0 = 0 := hk_gauge.2.2.2
    have hle0 : f 0 ≤ ((g (0 : EReal)).toReal : EReal) := by
      have : f 0 = g (0 : EReal) := by simp [f, hk0]
      simp [this, hco]
    exact ⟨by
      change True
      trivial, hle0⟩
  exact ⟨hconv_on, hne_epi, hnotbot⟩

/-- A profile with closed real-height epigraph on the nonnegative ray is lower
semicontinuous after composition with a continuous nonnegative real-valued map. -/
theorem lowerSemicontinuous_comp_nonneg_profile {X : Type*} [TopologicalSpace X]
    {r : X → ℝ} (hr : Continuous r) (hr_nonneg : ∀ x, 0 ≤ r x) {g : EReal → EReal}
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))) :
    LowerSemicontinuous (fun x ↦ g (r x : EReal)) := by
  let Φ : X × ℝ → (Fin 1 → ℝ) × ℝ := fun p ↦ (fun _ ↦ r p.1, p.2)
  have hΦ : Continuous Φ :=
    (continuous_pi fun _ ↦ hr.comp continuous_fst).prodMk continuous_snd
  apply (lowerSemicontinuous_iff_isClosed_real_epigraph _).2
  have hpreimage :
      realEpigraph (fun x ↦ g (r x : EReal)) =
        Φ ⁻¹' epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)) := by
    ext ⟨x, a⟩
    change g (r x : EReal) ≤ (a : EReal) ↔ 0 ≤ r x ∧ g (r x : EReal) ≤ (a : EReal)
    exact ⟨fun h ↦ ⟨hr_nonneg x, h⟩, And.right⟩
  rw [hpreimage]
  exact hg_closed.preimage hΦ
