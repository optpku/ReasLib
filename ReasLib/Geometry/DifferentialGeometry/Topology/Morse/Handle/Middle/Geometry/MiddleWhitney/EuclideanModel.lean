/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.TietzeExtension

/-!
# The Euclidean Whitney model and normal frames

A compactly supported isotopy separates the two model sheets. On the closed half-disc,
opposite corner signs give compatible boundary frames, whose prescribed normal vectors
extend over the interior. Polar coordinates near the corners give a smooth
reparametrization of a strip along the diameter.
-/

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff _root_.Topology

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def whitneyDom (m : ℕ) (η : ℝ) : Set (Fin m → ℝ) :=
  {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 < (1 + η) ^ 2 ∧ -η < coordN y 1 ∧
    ∀ j, 2 ≤ j → |coordN y j| < η}

def whitneyA (m r : ℕ) : Set (Fin m → ℝ) :=
  {y | coordN y 1 = 0 ∧ ∀ j, r + 1 ≤ j → coordN y j = 0}

def whitneyB (m r : ℕ) : Set (Fin m → ℝ) :=
  {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 = 1 ∧ ∀ j, 2 ≤ j → j ≤ r → coordN y j = 0}

def whitneyPt (m : ℕ) (σ : ℝ) : Fin m → ℝ := fun i => if (i : ℕ) = 0 then σ else 0

theorem exists_whitney_isotopy (m r : ℕ) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (Fin m → ℝ), IsCompact K ∧ K ⊆ whitneyDom m η ∧
      ∃ Hs : ℝ → (Fin m → ℝ) → (Fin m → ℝ),
        ContDiff ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) ∧
        (∀ t, Function.Bijective (Hs t)) ∧ (∀ t y, Function.Bijective (fderiv ℝ (Hs t) y)) ∧
        (∀ t y, y ∉ K → Hs t y = y) ∧ (∀ t, t ≤ 0 → ∀ y, Hs t y = y) ∧
        (∀ t, 1 ≤ t → ∀ y, Hs t y = Hs 1 y) ∧
        ∀ y ∈ whitneyA m r, y ∈ whitneyDom m η → Hs 1 y ∉ whitneyB m r := by
  classical
  have hm3 : 3 ≤ m := by omega
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, (i : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin m, (i : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h01 : i₀ ≠ i₁ := by
    intro h; rw [h] at hi₀; omega
  have hc0 : ∀ y : Fin m → ℝ, coordN y 0 = y i₀ := fun y => by
    have h : 0 < m := by omega
    simp only [coordN, h, dite_true]; congr 1; exact Fin.ext hi₀.symm
  have hc1 : ∀ y : Fin m → ℝ, coordN y 1 = y i₁ := fun y => by
    have h : 1 < m := by omega
    simp only [coordN, h, dite_true]; congr 1; exact Fin.ext hi₁.symm
  have hge2 : ∀ i : Fin m, i ≠ i₀ → i ≠ i₁ → 2 ≤ (i : ℕ) := by
    intro i h0 h1
    have h0' : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext (by rw [h, hi₀]))
    have h1' : (i : ℕ) ≠ 1 := fun h => h1 (Fin.ext (by rw [h, hi₁]))
    omega
  obtain ⟨a, a₂, γ, L, δ, ε, c, ha1, haa₂, ha₂γ, hL1, hLγ, hδ0, hδ1, hδγ, hε0, hεη, hc0', hc1',
      hcγ, hγη⟩ :
      ∃ a a₂ γ L δ ε c : ℝ, 1 < a ∧ a < a₂ ∧ a₂ ^ 2 < γ ∧ 1 < L ∧ L ^ 2 * γ < (1 + η) ^ 2 ∧
        0 < δ ∧ δ ≤ 1 ∧ δ ^ 2 * γ < η ^ 2 ∧ 0 < ε ∧ ε < η ∧ 0 < c ∧ c < 1 ∧ 1 < c ^ 2 * γ ∧
        γ < (1 + η) ^ 2 := by
    set e : ℝ := min η 1 with he
    have he0 : 0 < e := lt_min hη one_pos
    have he1 : e ≤ 1 := min_le_right _ _
    have heη : e ≤ η := min_le_left _ _
    have hpos : 0 < 1 + e / 2 := by linarith
    refine ⟨1 + e / 8, 1 + e / 4, (1 + e / 2) ^ 2, 1 + e / 8, e / 4, e / 2,
      (1 + e / 4) / (1 + e / 2), by linarith, by linarith, ?_, by linarith, ?_, by linarith,
      by linarith, ?_, by linarith, by linarith, by positivity, ?_, ?_, ?_⟩
    · exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    · have hee : e * e ≤ e * 1 := mul_le_mul_of_nonneg_left he1 he0.le
      have h1 : (1 + e / 8) * (1 + e / 2) < 1 + η := by linarith only [hee, he0, heη]
      have h2 : 0 ≤ (1 + e / 8) * (1 + e / 2) := by positivity
      calc (1 + e / 8) ^ 2 * (1 + e / 2) ^ 2 = ((1 + e / 8) * (1 + e / 2)) ^ 2 := by ring
        _ < (1 + η) ^ 2 := pow_lt_pow_left₀ h1 h2 two_ne_zero
    · have hee : e * e ≤ e * 1 := mul_le_mul_of_nonneg_left he1 he0.le
      have h1 : e / 4 * (1 + e / 2) < η := by linarith only [hee, he0, heη]
      have h2 : 0 ≤ e / 4 * (1 + e / 2) := by positivity
      calc (e / 4) ^ 2 * (1 + e / 2) ^ 2 = (e / 4 * (1 + e / 2)) ^ 2 := by ring
        _ < η ^ 2 := pow_lt_pow_left₀ h1 h2 two_ne_zero
    · rw [div_lt_one hpos]; linarith
    · rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      have : (1 : ℝ) ^ 2 < (1 + e / 4) ^ 2 := pow_lt_pow_left₀ (by linarith) zero_le_one two_ne_zero
      simpa using this
    · exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  obtain ⟨T, hTs, hTm, hT0, hT1, hTz, hTo⟩ : ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ Monotone T ∧
      (∀ x, 0 ≤ T x) ∧ (∀ x, T x ≤ 1) ∧ (∀ x, x ≤ 0 → T x = 0) ∧ (∀ x, 1 ≤ x → T x = 1) :=
    ⟨Real.smoothTransition, Real.smoothTransition.contDiff, Real.smoothTransition.monotone,
      Real.smoothTransition.nonneg, Real.smoothTransition.le_one,
      fun _ hx => Real.smoothTransition.zero_of_nonpos hx,
      fun _ hx => Real.smoothTransition.one_of_one_le hx⟩
  obtain ⟨S, hSs, hSm, hSlo, hShi, hS0⟩ : ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Monotone S ∧
      (∀ x, x ≤ -δ → S x = x) ∧ (∀ x, L ≤ x → S x = x) ∧ S 0 = 1 := by
    have hu1 : ∀ x : ℝ, 0 ≤ x → T ((x + δ) / δ) = 1 := fun x hx =>
      hTo _ (by rw [le_div_iff₀ hδ0]; linarith)
    have hw0 : ∀ x : ℝ, x ≤ 1 → T ((x - 1) / (L - 1)) = 0 := fun x hx =>
      hTz _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hlo : ∀ x : ℝ, x ≤ 0 → x + T ((x + δ) / δ) * (1 - T ((x - 1) / (L - 1))) * (1 - x) =
        x + T ((x + δ) / δ) * (1 - x) := fun x hx => by rw [hw0 x (by linarith)]; ring
    have hhi : ∀ x : ℝ, 0 ≤ x → x + T ((x + δ) / δ) * (1 - T ((x - 1) / (L - 1))) * (1 - x) =
        1 + T ((x - 1) / (L - 1)) * (x - 1) := fun x hx => by rw [hu1 x hx]; ring
    have hhi1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ 1 + T ((x - 1) / (L - 1)) * (x - 1) := by
      intro x hx
      rcases le_total x 1 with h | h
      · rw [hw0 x h]; simp
      · linarith only [mul_nonneg (hT0 ((x - 1) / (L - 1))) (show (0 : ℝ) ≤ x - 1 by linarith)]
    refine ⟨fun x => x + T ((x + δ) / δ) * (1 - T ((x - 1) / (L - 1))) * (1 - x), by fun_prop,
      ?_, ?_, ?_, ?_⟩
    · intro x x' hxx'
      dsimp only
      rcases le_total x' 0 with h' | h'
      · rw [hlo x (by linarith), hlo x' h']
        have hm : T ((x + δ) / δ) ≤ T ((x' + δ) / δ) :=
          hTm (div_le_div_of_nonneg_right (by linarith) hδ0.le)
        linarith only [mul_nonneg (sub_nonneg.2 hxx') (sub_nonneg.2 (hT1 ((x' + δ) / δ))),
          mul_nonneg (sub_nonneg.2 hm) (show (0 : ℝ) ≤ 1 - x by linarith)]
      · rw [hhi x' h']
        rcases le_total x 0 with h | h
        · rw [hlo x h]
          have := hhi1 x' h'
          linarith only [this, mul_nonneg (sub_nonneg.2 (hT1 ((x + δ) / δ))) (show (0 : ℝ) ≤ 1 - x by linarith)]
        · rw [hhi x h]
          rcases le_total x 1 with h1 | h1
          · rw [hw0 x h1]; have := hhi1 x' h'; linarith
          · have hm : T ((x - 1) / (L - 1)) ≤ T ((x' - 1) / (L - 1)) :=
              hTm (div_le_div_of_nonneg_right (by linarith) (by linarith))
            linarith only [
              mul_le_mul hm (show x - 1 ≤ x' - 1 by linarith) (by linarith)
                (le_trans (hT0 _) hm)]
    · intro x hx
      dsimp only
      rw [hTz ((x + δ) / δ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)]; ring
    · intro x hx
      dsimp only
      rw [hTo ((x - 1) / (L - 1)) (by rw [le_div_iff₀ (by linarith)]; linarith)]; ring
    · dsimp only
      rw [hu1 0 le_rfl, hw0 0 (by norm_num)]; ring
  obtain ⟨χ, hχs, hχ0, hχ1, hχsupp, hχone, hχupd⟩ : ∃ χ : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧
      (∀ y, χ y ≠ 0 → y i₀ ^ 2 ≤ a ^ 2 ∧ ∀ i : Fin m, 2 ≤ (i : ℕ) → y i ^ 2 ≤ ε ^ 2) ∧
      (∀ y, y i₀ ^ 2 ≤ 1 → (∀ i : Fin m, 2 ≤ (i : ℕ) → y i = 0) → χ y = 1) ∧
      (∀ y r, χ (Function.update y i₁ r) = χ y) := by
    refine ⟨fun y => (1 - T ((y i₀ ^ 2 - 1) / (a ^ 2 - 1))) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => 2 ≤ (i : ℕ)), (1 - T (y i ^ 2 / ε ^ 2)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ContDiff.mul (by fun_prop) (contDiff_prod fun i _ => by fun_prop)
    · intro y
      exact mul_nonneg (sub_nonneg.2 (hT1 _))
        (Finset.prod_nonneg fun i _ => sub_nonneg.2 (hT1 _))
    · intro y
      have hp0 := Finset.prod_nonneg (s := Finset.univ.filter (fun i : Fin m => 2 ≤ (i : ℕ)))
        fun i _ => sub_nonneg.2 (hT1 (y i ^ 2 / ε ^ 2))
      have hp1 := Finset.prod_le_one₀ (s := Finset.univ.filter (fun i : Fin m => 2 ≤ (i : ℕ)))
        (fun i _ => sub_nonneg.2 (hT1 (y i ^ 2 / ε ^ 2)))
        fun i _ => by linarith [hT0 (y i ^ 2 / ε ^ 2)]
      have hq0 := hT0 ((y i₀ ^ 2 - 1) / (a ^ 2 - 1))
      have hq1 := hT1 ((y i₀ ^ 2 - 1) / (a ^ 2 - 1))
      dsimp only
      linarith only [hp1, mul_le_mul_of_nonneg_right (show 1 - T ((y i₀ ^ 2 - 1) / (a ^ 2 - 1)) ≤ 1 by linarith) hp0]
    · intro y hy
      have hy' := mul_ne_zero_iff.1 hy
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        apply hy'.1
        rw [hTo _ (by rw [le_div_iff₀ (by nlinarith only [ha1])]; linarith)]; ring
      · intro i hi
        have := (Finset.prod_ne_zero_iff.1 hy'.2) i (by simp [hi])
        by_contra hlt
        push Not at hlt
        apply this
        rw [hTo _ (by rw [le_div_iff₀ (by positivity)]; linarith)]; ring
    · intro y hy hyi
      dsimp only
      rw [hTz _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith only [ha1])),
        Finset.prod_eq_one fun i hi => by
          rw [hyi i (Finset.mem_filter.1 hi).2]; simp [hTz 0 le_rfl]]
      ring
    · intro y r
      dsimp only
      rw [Function.update_of_ne h01]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ (i : ℕ) := (Finset.mem_filter.1 hi).2
      have hi' : i ≠ i₁ := by
        intro h; rw [h, hi₁] at hi2; omega
      rw [Function.update_of_ne hi']
  obtain ⟨Rf, hRs, hRpos, hRγ, hReq, hRupd⟩ : ∃ Rf : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ Rf ∧
      (∀ y, 0 < Rf y) ∧ (∀ y, Rf y ^ 2 ≤ γ) ∧
      (∀ y, y i₀ ^ 2 ≤ a ^ 2 → Rf y ^ 2 = γ - y i₀ ^ 2) ∧
      (∀ y r, Rf (Function.update y i₁ r) = Rf y) := by
    have hF : ∀ y : Fin m → ℝ,
        0 < γ - y i₀ ^ 2 * (1 - T ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2))) := by
      intro y
      have hden : 0 < a₂ ^ 2 - a ^ 2 := by nlinarith only [ha1, haa₂]
      by_cases hv : 1 ≤ (y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2)
      · rw [hTo _ hv]; nlinarith only [ha₂γ, sq_nonneg a₂]
      · push Not at hv
        rw [div_lt_one hden] at hv
        linarith only [hv, ha₂γ,
          mul_nonneg (sq_nonneg (y i₀)) (hT0 ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2)))]
    refine ⟨fun y => Real.sqrt (γ - y i₀ ^ 2 * (1 - T ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2)))),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact ContDiff.sqrt (by fun_prop) fun y => (hF y).ne'
    · intro y; exact Real.sqrt_pos.2 (hF y)
    · intro y
      dsimp only
      rw [Real.sq_sqrt (hF y).le]
      linarith only [mul_nonneg (sq_nonneg (y i₀)) (sub_nonneg.2 (hT1 ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2))))]
    · intro y hy
      dsimp only
      rw [Real.sq_sqrt (hF y).le, hTz _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by nlinarith only [ha1, haa₂]))]
      ring
    · intro y r
      dsimp only
      rw [Function.update_of_ne h01]
  have hfix : ∀ k R r : ℝ, 0 < R → (r / R ≤ -δ ∨ L ≤ r / R) →
      (1 - k) * r + k * R * S (r / R) = r := by
    intro k R r hR hr
    have : S (r / R) = r / R := hr.elim (hSlo _) (hShi _)
    rw [this]; field_simp; ring
  have fib : ∀ k R : ℝ, 0 ≤ k → k ≤ c → 0 < R →
      StrictMono (fun r => (1 - k) * r + k * R * S (r / R)) ∧
      Function.Surjective (fun r => (1 - k) * r + k * R * S (r / R)) ∧
      ∀ r d, HasDerivAt (fun r => (1 - k) * r + k * R * S (r / R)) d r → 0 < d := by
    intro k R hk0 hkc hR
    have hmono : Monotone (fun r => k * R * S (r / R)) := by
      intro r r' hrr'
      exact mul_le_mul_of_nonneg_left (hSm (div_le_div_of_nonneg_right hrr' hR.le))
        (mul_nonneg hk0 hR.le)
    refine ⟨?_, ?_, ?_⟩
    · intro r r' hrr'
      have h1 := hmono hrr'.le
      dsimp only at h1 ⊢
      have : (1 - k) * r < (1 - k) * r' := mul_lt_mul_of_pos_left hrr' (by linarith)
      linarith
    · intro z
      by_cases hz : z / R ≤ -δ ∨ L ≤ z / R
      · exact ⟨z, hfix k R z hR hz⟩
      · push Not at hz
        have hcont : Continuous (fun r => (1 - k) * r + k * R * S (r / R)) := by
          have := hSs.continuous; fun_prop
        have hab : -δ * R ≤ L * R := by nlinarith only [hδ0, hL1, hR]
        have hlo : -δ * R / R = -δ := by field_simp
        have hhi : L * R / R = L := by field_simp
        obtain ⟨r, -, hr⟩ := intermediate_value_Icc hab hcont.continuousOn
          (show z ∈ Set.Icc _ _ from ⟨by
            rw [hfix k R _ hR (Or.inl hlo.le)]
            have := (lt_div_iff₀ hR).1 hz.1; linarith, by
            rw [hfix k R _ hR (Or.inr hhi.ge)]
            have := (div_lt_iff₀ hR).1 hz.2; linarith⟩)
        exact ⟨r, hr⟩
    · intro r d hd
      have hd' : HasDerivAt (fun r => k * R * S (r / R)) (d - (1 - k)) r := by
        have := hd.sub ((hasDerivAt_id r).const_mul (1 - k))
        convert this using 1
        · funext x; simp
        · simp
      have := hmono.deriv_nonneg (x := r)
      rw [hd'.deriv] at this
      linarith
  have hκ0 : ∀ t y, 0 ≤ T t * c * χ y := fun t y =>
    mul_nonneg (mul_nonneg (hT0 t) hc0'.le) (hχ0 y)
  have hκc : ∀ t y, T t * c * χ y ≤ c := fun t y => by
    have h1 : T t * χ y ≤ 1 := by
      calc T t * χ y ≤ 1 * χ y := mul_le_mul_of_nonneg_right (hT1 t) (hχ0 y)
        _ ≤ 1 := by linarith [hχ1 y]
    calc T t * c * χ y = c * (T t * χ y) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc0'.le
      _ = c := mul_one c
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℝ → (Fin m → ℝ) → (Fin m → ℝ), ∀ t y i, Hs t y i =
      if i = i₁ then (1 - T t * c * χ y) * y i₁ + T t * c * χ y * Rf y * S (y i₁ / Rf y)
      else y i := ⟨_, fun _ _ _ => rfl⟩
  have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) := by
    have heq : (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) = fun p i => if i = i₁ then
        (1 - T p.1 * c * χ p.2) * p.2 i₁ + T p.1 * c * χ p.2 * Rf p.2 * S (p.2 i₁ / Rf p.2)
        else p.2 i := by
      funext p i; exact hHs _ _ _
    rw [heq]
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = i₁
    · simp only [hi, ite_true]
      fun_prop (disch := exact fun _ => (hRpos _).ne')
    · simp only [hi, ite_false]
      fun_prop
  have hline : ∀ t y r, Hs t (Function.update y i₁ r) i₁ =
      (1 - T t * c * χ y) * r + T t * c * χ y * Rf y * S (r / Rf y) := by
    intro t y r
    rw [hHs, ite_eq_left rfl, hχupd, hRupd, Function.update_self]
  have hoff : ∀ t y i, i ≠ i₁ → Hs t y i = y i := fun t y i hi => by rw [hHs, ite_eq_right hi]
  set K : Set (Fin m → ℝ) := {y | y i₀ ^ 2 ≤ a ^ 2 ∧ (∀ i : Fin m, 2 ≤ (i : ℕ) → y i ^ 2 ≤ ε ^ 2) ∧
    -δ * Rf y ≤ y i₁ ∧ y i₁ ≤ L * Rf y} with hK
  have hKy1 : ∀ y ∈ K, y i₁ ^ 2 ≤ L ^ 2 * γ := by
    rintro y ⟨-, -, h1, h2⟩
    have hR := hRpos y
    have hRg := hRγ y
    have h3 : -(L * Rf y) ≤ y i₁ := by
      linarith [mul_le_mul_of_nonneg_right (show δ ≤ L by linarith) hR.le]
    have : y i₁ ^ 2 ≤ (L * Rf y) ^ 2 := sq_le_sq' h3 h2
    have h4 : (L * Rf y) ^ 2 = L ^ 2 * Rf y ^ 2 := by ring
    have h5 : L ^ 2 * Rf y ^ 2 ≤ L ^ 2 * γ := mul_le_mul_of_nonneg_left hRg (sq_nonneg L)
    linarith
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hRc := hRs.continuous
      simp only [hK, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) (by fun_prop))
          (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
            (isClosed_le (by fun_prop) (by fun_prop))))
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨a + 1 + η + ε, fun y hy => ?_⟩
      have hM : 0 ≤ a + 1 + η + ε := by linarith
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
      have hy1 := hKy1 y hy
      obtain ⟨hK0, hK2, -, -⟩ := hy
      intro i
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hM
      by_cases h0 : i = i₀
      · rw [h0]
        have : a ^ 2 ≤ (a + 1 + η + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith only [this, hK0]
      by_cases h1 : i = i₁
      · rw [h1]
        have : (1 + η) ^ 2 ≤ (a + 1 + η + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith only [this, hy1, hLγ]
      · have := hK2 i (hge2 i h0 h1)
        have h2 : ε ^ 2 ≤ (a + 1 + η + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith only [this, h2]
  have hKdom : K ⊆ whitneyDom m η := by
    intro y hy
    have hR := hRpos y
    have hRe := hReq y hy.1
    have hy1 := hKy1 y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [hc0, hc1]
      have h3 : -(L * Rf y) ≤ y i₁ := by
        linarith only [hy.2.2.1, mul_le_mul_of_nonneg_right (show δ ≤ L by linarith) hR.le]
      have : y i₁ ^ 2 ≤ (L * Rf y) ^ 2 := sq_le_sq' h3 hy.2.2.2
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
      have hLR : (L * Rf y) ^ 2 = L ^ 2 * γ - L ^ 2 * y i₀ ^ 2 := by rw [mul_pow, hRe]; ring
      have h4 := mul_le_mul_of_nonneg_right hL2 (sq_nonneg (y i₀))
      linarith only [this, hLR, h4, hLγ]
    · rw [hc1]
      have hRg := hRγ y
      have : δ * Rf y < η := by
        by_contra hh
        push Not at hh
        have h5 : δ ^ 2 * Rf y ^ 2 ≤ δ ^ 2 * γ := mul_le_mul_of_nonneg_left hRg (sq_nonneg δ)
        have h6 := mul_le_mul hh hh hη.le (by positivity)
        have h7 : δ * Rf y * (δ * Rf y) = δ ^ 2 * Rf y ^ 2 := by ring
        linarith only [h5, h6, h7, hδγ]
      linarith [hy.2.2.1]
    · intro j hj
      unfold coordN
      split_ifs with hjm
      · have := hy.2.1 ⟨j, hjm⟩ hj
        exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt this (pow_lt_pow_left₀ hεη hε0.le two_ne_zero)) hη.le
      · simpa using hη
  refine ⟨K, hKc, hKdom, Hs, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · intro y y' h
      have hi : ∀ i, i ≠ i₁ → y i = y' i := fun i hi => by
        have := congrFun h i; rwa [hoff t y i hi, hoff t y' i hi] at this
      have hy' : y' = Function.update y i₁ (y' i₁) := by
        funext i
        by_cases hii : i = i₁
        · rw [hii]; simp
        · rw [Function.update_of_ne hii, hi i hii]
      have h1 := congrFun h i₁
      rw [hy', hline, ← Function.update_eq_self i₁ y, hline, Function.update_eq_self] at h1
      have := (fib (T t * c * χ y) (Rf y) (hκ0 t y) (hκc t y) (hRpos y)).1.injective h1
      rw [hy', ← this, Function.update_eq_self]
    · intro z
      obtain ⟨r, hr⟩ := (fib (T t * c * χ z) (Rf z) (hκ0 t z) (hκc t z) (hRpos z)).2.1 (z i₁)
      refine ⟨Function.update z i₁ r, funext fun i => ?_⟩
      by_cases hii : i = i₁
      · rw [hii, hline]; exact hr
      · rw [hoff t _ i hii, Function.update_of_ne hii]
  · intro t y
    have hsm_t : ContDiff ℝ ∞ (Hs t) := hsmooth.comp (contDiff_const.prodMk contDiff_id)
    have hD : HasFDerivAt (Hs t) (fderiv ℝ (Hs t) y) y :=
      ((hsm_t.differentiable (by simp)) y).hasFDerivAt
    set D := fderiv ℝ (Hs t) y with hDdef
    have hcomp : ∀ i, i ≠ i₁ → ∀ v, D v i = v i := by
      intro i hi v
      have h1 := (hasFDerivAt_pi'.1 hD) i
      have heq : (fun x => Hs t x i) = fun x => x i := funext fun x => hoff t x i hi
      rw [heq] at h1
      have := h1.unique (hasFDerivAt_apply i y)
      exact congrArg (fun φ : (Fin m → ℝ) →L[ℝ] ℝ => φ v) this
    have hD' : HasFDerivAt (Hs t) D (Function.update y i₁ (y i₁)) := by
      rwa [Function.update_eq_self]
    have hl := hD'.comp_hasDerivAt (y i₁) (hasDerivAt_update y i₁ (y i₁))
    have hl1 := (hasDerivAt_pi.1 hl) i₁
    have heq : (fun r => (Hs t ∘ Function.update y i₁) r i₁) =
        fun r => (1 - T t * c * χ y) * r + T t * c * χ y * Rf y * S (r / Rf y) :=
      funext fun r => hline t y r
    rw [heq] at hl1
    have hpos := (fib (T t * c * χ y) (Rf y) (hκ0 t y) (hκc t y) (hRpos y)).2.2 _ _ hl1
    have hinj : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      have hvi : ∀ i, i ≠ i₁ → v i = 0 := fun i hi => by
        rw [← hcomp i hi v, hv]; rfl
      have hvd : v = v i₁ • Pi.single i₁ 1 := by
        funext i
        by_cases hii : i = i₁
        · rw [hii]; simp
        · rw [hvi i hii]; simp [hii]
      have h2 : D v i₁ = v i₁ * D (Pi.single i₁ 1) i₁ := by
        conv_lhs => rw [hvd]
        simp
      rw [hv] at h2
      have h3 : v i₁ = 0 := by
        rcases mul_eq_zero.1 h2.symm with h | h
        · exact h
        · exact absurd h hpos.ne'
      rw [hvd, h3, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (D : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))).1 hinj⟩
  · intro t y hy
    by_contra hne
    apply hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hii : i = i₁ := by
      by_contra hii; exact hi (hoff t y i hii)
    rw [hii, hHs, ite_eq_left rfl] at hi
    have hχne : χ y ≠ 0 := by
      intro h0; apply hi; rw [h0]; ring
    have hS : ¬ (y i₁ / Rf y ≤ -δ ∨ L ≤ y i₁ / Rf y) := fun hh => hi (hfix _ _ _ (hRpos y) hh)
    push Not at hS
    obtain ⟨h1, h2⟩ := hχsupp y hχne
    exact ⟨h1, h2, ((lt_div_iff₀ (hRpos y)).1 hS.1).le, ((div_lt_iff₀ (hRpos y)).1 hS.2).le⟩
  · intro t ht y
    funext i
    by_cases hii : i = i₁
    · rw [hii, hHs, ite_eq_left rfl, hTz t ht]; ring
    · exact hoff t y i hii
  · intro t ht y
    funext i
    rw [hHs, hHs, hTo t ht, hTo 1 le_rfl]
  · intro y hA _ hB
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hB1, hB2⟩ := hB
    have hy1 : y i₁ = 0 := by rw [← hc1 y]; exact hA1
    have hyi : ∀ i : Fin m, 2 ≤ (i : ℕ) → y i = 0 := by
      intro i hi
      have hne : i ≠ i₁ := by
        intro h; rw [h, hi₁] at hi; omega
      by_cases hir : (i : ℕ) ≤ r
      · have := hB2 i hi hir
        simp only [coordN, dite_eq_left i.isLt, Fin.eta] at this
        rwa [hoff 1 y i hne] at this
      · have := hA2 i (by omega)
        simpa [coordN, dite_eq_left i.isLt] using this
    rw [hc0, hc1, hoff 1 y i₀ h01, hHs, ite_eq_left rfl, hy1, hTo 1 le_rfl, zero_div, hS0] at hB1
    by_cases hy0 : y i₀ ^ 2 ≤ 1
    · rw [hχone y hy0 hyi] at hB1
      have hRe := hReq y (by nlinarith only [hy0, ha1])
      have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc0', hc1']
      have hcR : (c * Rf y) ^ 2 = c ^ 2 * γ - c ^ 2 * y i₀ ^ 2 := by rw [mul_pow, hRe]; ring
      have h8 := mul_nonneg (sub_nonneg.2 hc2) (sq_nonneg (y i₀))
      have h9 : (1 - 1 * c * 1) * 0 + 1 * c * 1 * Rf y * 1 = c * Rf y := by ring
      rw [h9] at hB1
      linarith only [hB1, hcR, h8, hcγ]
    · push Not at hy0
      have h9 : (1 - 1 * c * χ y) * 0 + 1 * c * χ y * Rf y * 1 = c * χ y * Rf y := by ring
      rw [h9] at hB1
      linarith only [hB1, hy0, sq_nonneg (c * χ y * Rf y)]

def frameExtends {k N : ℕ} (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N)) :
    Prop :=
  ∃ G : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N),
    ContinuousOn G (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (G z)) ∧
    ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G z = F z

theorem frameExtends_of_homotopy {k N : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (hH : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => H p.1 p.2)
      (Icc 0 1 ×ˢ Metric.sphere 0 1))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      LinearIndependent ℝ (H t z))
    (h0 : frameExtends (H 0)) (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (h1 : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, H 1 z = F z) : frameExtends F := by
  obtain ⟨G₀, hG₀c, hG₀i, hG₀b⟩ := h0
  refine ⟨fun z => if ‖z‖ ≤ 1 / 2 then G₀ ((2 : ℝ) • z) else H (2 * ‖z‖ - 1) (‖z‖⁻¹ • z),
    ?_, ?_, ?_⟩
  · have hfr : frontier {a : EuclideanSpace ℝ (Fin 2) | ‖a‖ ≤ 1 / 2} ⊆
        {a | ‖a‖ = 1 / 2} :=
      frontier_le_subset_eq continuous_norm continuous_const
    have hcl1 : closure {a : EuclideanSpace ℝ (Fin 2) | ‖a‖ ≤ 1 / 2} ⊆
        {a | ‖a‖ ≤ 1 / 2} :=
      (isClosed_le continuous_norm continuous_const).closure_subset
    have hcl2 : closure {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖a‖ ≤ 1 / 2} ⊆
        {a | 1 / 2 ≤ ‖a‖} := by
      have : {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖a‖ ≤ 1 / 2} = {a | 1 / 2 < ‖a‖} := by
        ext a; simp [not_le]
      rw [this]
      exact closure_lt_subset_le continuous_const continuous_norm
    apply ContinuousOn.if
    · intro a ha
      have hn : ‖a‖ = 1 / 2 := hfr ha.2
      have hs : (2 : ℝ) • a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, hn]; norm_num
      rw [hG₀b _ hs, hn]
      have : (1 / 2 : ℝ)⁻¹ • a = (2 : ℝ) • a := by norm_num
      rw [this]
      norm_num
    · have h2 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => (2 : ℝ) • z)
          (Metric.closedBall 0 1 ∩ closure {a | ‖a‖ ≤ 1 / 2}) :=
        (continuous_id.const_smul (2 : ℝ)).continuousOn
      refine hG₀c.comp h2 ?_
      intro a ha
      have hn : ‖a‖ ≤ 1 / 2 := hcl1 ha.2
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      norm_num
      linarith
    · have hmaps : MapsTo
          (fun z : EuclideanSpace ℝ (Fin 2) => ((2 * ‖z‖ - 1 : ℝ), ‖z‖⁻¹ • z))
          (Metric.closedBall 0 1 ∩ closure {a | ¬ ‖a‖ ≤ 1 / 2})
          (Icc 0 1 ×ˢ Metric.sphere 0 1) := by
        intro a ha
        have hn : 1 / 2 ≤ ‖a‖ := hcl2 ha.2
        have hn1 : ‖a‖ ≤ 1 := by
          have := ha.1
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have ha0 : a ≠ 0 := by
          intro h; rw [h, norm_zero] at hn; norm_num at hn
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
      have hφ : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin 2) => ((2 * ‖z‖ - 1 : ℝ), ‖z‖⁻¹ • z))
          (Metric.closedBall 0 1 ∩ closure {a | ¬ ‖a‖ ≤ 1 / 2}) := by
        intro a ha
        have hn : 1 / 2 ≤ ‖a‖ := hcl2 ha.2
        have hne : ‖a‖ ≠ 0 := by linarith
        apply ContinuousAt.continuousWithinAt
        refine ContinuousAt.prodMk ?_ ?_
        · exact ((continuous_const.mul continuous_norm).sub continuous_const).continuousAt
        · exact (continuous_norm.continuousAt.inv₀ hne).smul continuousAt_id
      exact hH.comp hφ hmaps
  · intro z hz
    have hz1 : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hn : ‖z‖ ≤ 1 / 2
    · dsimp only
      simp only [hn, ↓reduceIte]
      apply hG₀i
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      norm_num
      linarith
    · dsimp only
      simp only [hn, ↓reduceIte]
      have hn' : 1 / 2 < ‖z‖ := lt_of_not_ge hn
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hn'; norm_num at hn'
      apply hind
      · constructor <;> linarith
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  · intro z hz
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hn' : ¬ ‖z‖ ≤ 1 / 2 := by rw [hn]; norm_num
    dsimp only
    simp only [hn', ↓reduceIte]
    rw [hn]
    norm_num
    exact h1 z hz

theorem exists_smooth_frame_near {k N : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hind : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (F z)) :
    ∃ F' : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 F' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearIndependent ℝ ((1 - t) • F' z + t • F z) := by
  obtain ⟨δ, hδ, hδO⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image_of_continuousOn
    hF).exists_thickening_subset_open
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (ι := Fin k))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hind z hz)
  let tS : EuclideanSpace ℝ (Fin 2) → Set (Fin k → EuclideanSpace ℝ (Fin N)) :=
    fun z => {v | z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → dist v (F z) < δ}
  have htS : ∀ z, Convex ℝ (tS z) := fun z => (convex_ball (F z) δ).setOfPred_const_imp
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := 1) htS (by
      intro x
      refine ⟨F x, ?_⟩
      by_cases hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      · have hc := hF x hx
        have hev : ∀ᶠ y in nhdsWithin x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
            dist (F y) (F x) < δ := hc (Metric.ball_mem_nhds (F x) hδ)
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with y hy hys
        rw [dist_comm]
        exact hy hys
      · filter_upwards [(Metric.isClosed_sphere).isOpen_compl.mem_nhds hx] with y hy hys
        exact absurd hys hy)
  refine ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, ?_⟩
  intro t ht z hz
  have hmem : (1 - t) • g z + t • F z ∈ Metric.ball (F z) δ :=
    convex_ball (F z) δ (hg z hz) (Metric.mem_ball_self hδ) (by linarith [ht.2]) ht.1
      (by ring)
  exact hδO (Metric.mem_thickening_iff.mpr ⟨F z, ⟨z, hz, rfl⟩, hmem⟩)

theorem exists_vector_notMem_span {k N : ℕ} (hkN : k + 2 ≤ N)
    (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N)) (hF : ContDiff ℝ 1 F) :
    ∃ e : EuclideanSpace ℝ (Fin N), ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e ∉ Submodule.span ℝ (Set.range (F z)) := by
  classical
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ] with hγdef
  have hγ : Differentiable ℝ γ := by
    have h1 : Differentiable ℝ (fun θ : ℝ => (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)) := by
      refine differentiable_pi.2 fun i => ?_
      fin_cases i
      · simp
      · simp
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiable.comp h1
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  set g : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun p => ∑ i, p.2 i • F (γ p.1) i with hgdef
  have hg : Differentiable ℝ g := by
    refine Differentiable.fun_sum fun i _ => ?_
    have h1 : Differentiable ℝ (fun p : ℝ × (Fin k → ℝ) => p.2 i) :=
      by fun_prop
    have h2 : Differentiable ℝ (fun p : ℝ × (Fin k → ℝ) => F (γ p.1) i) :=
      by
        have hFi : Differentiable ℝ (fun x => F x i) := differentiable_pi.1 hFd i
        exact hFi.comp (hγ.comp differentiable_fst)
    exact h1.smul h2
  have hdim : Module.finrank ℝ (ℝ × (Fin k → ℝ)) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  obtain ⟨e, he⟩ := (hg.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
  refine ⟨e, fun z hz => ?_⟩
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hz1 : ‖z‖ = 1 := by simpa using hz
  set w : ℂ := ⟨z 0, z 1⟩ with hwdef
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hz1
    simpa [hwdef, Real.norm_eq_abs, sq_abs] using hz1
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff w).1 hw
  have hzθ : z = γ θ := by
    have hre := Complex.exp_ofReal_mul_I_re θ
    have him := Complex.exp_ofReal_mul_I_im θ
    rw [hθ] at hre him
    ext i
    fin_cases i
    · simp [hγdef, ← hre, hwdef]
    · simp [hγdef, ← him, hwdef]
  apply he
  refine ⟨(θ, c), ?_⟩
  simp only [hgdef]
  rw [← hzθ]
  exact hc

theorem frameExtends_cons {k N : ℕ}
    (hind : ∀ G : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N),
      ContinuousOn G (Metric.sphere 0 1) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (G z)) →
      frameExtends G)
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e ≠ 0)
    (F : EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N + 1)))
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hFi : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (F z))
    (he0 : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F z 0 = e) : frameExtends F := by
  classical
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) := (ℝ ∙ e)ᗮ with hKdef
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1) := ⟨by simp⟩
  have hKrank : Module.finrank ℝ K = N := Submodule.finrank_orthogonal_span_singleton he
  let ψ : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hKrank)).repr
  let L : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin N) :=
    fun v => ψ (K.orthogonalProjectionOnto v)
  let ι : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun w => ((ψ.symm w : K) : EuclideanSpace ℝ (Fin (N + 1)))
  have hKK : Kᗮ = ℝ ∙ e := by
    rw [hKdef]; exact Submodule.orthogonal_orthogonal _
  have hLcont : Continuous L := ψ.continuous.comp K.orthogonalProjectionOnto.continuous
  have hιcont : Continuous ι := continuous_subtype_val.comp ψ.symm.continuous
  have hLsum : ∀ (g : Fin k → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin (N + 1))),
      L (∑ i, g i • v i) = ∑ i, g i • L (v i) := by
    intro g v
    simp [L, map_sum, map_smul]
  have hιsum : ∀ (g : Fin k → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin N)),
      ι (∑ i, g i • v i) = ∑ i, g i • ι (v i) := by
    intro g v
    simp [ι, map_sum, map_smul]
  have hLker : ∀ v, L v = 0 → ∃ a : ℝ, a • e = v := by
    intro v hv
    have h1 : K.orthogonalProjectionOnto v = 0 := by
      simpa [L] using hv
    have h2 : v ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h1
    rw [hKK] at h2
    exact Submodule.mem_span_singleton.mp h2
  have hdec : ∀ v, ∃ a : ℝ, v = ι (L v) + a • e := by
    intro v
    have h1 : v - K.starProjection v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
    rw [hKK] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
    refine ⟨a, ?_⟩
    have : ι (L v) = K.starProjection v := by
      simp only [ι, L, LinearIsometryEquiv.symm_apply_apply, Submodule.starProjection_apply]
    rw [this, ha]
    abel
  have hperp : ∀ w, inner ℝ e (ι w) = 0 := by
    intro w
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ψ.symm w).2
  have hιinj : ∀ w, ι w = 0 → w = 0 := by
    intro w hw
    have : ψ.symm w = 0 := Subtype.ext hw
    simpa using this
  have hee : inner ℝ e e ≠ 0 := by
    simpa using he
  let G₀ : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N) :=
    fun z i => L (F z i.succ)
  have hG₀c : ContinuousOn G₀ (Metric.sphere 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    exact hLcont.comp_continuousOn (continuousOn_pi.1 hF i.succ)
  have hG₀i : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      LinearIndependent ℝ (G₀ z) := by
    intro z hz
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hL0 : L (∑ i, g i • F z i.succ) = 0 := by
      rw [hLsum]; exact hg
    obtain ⟨a, ha⟩ := hLker _ hL0
    have hsum : ∑ j, (Fin.cons (-a) g : Fin (k + 1) → ℝ) j • F z j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [he0 z hz, ← ha]
      simp
    have h0 := (Fintype.linearIndependent_iff.mp (hFi z hz)) _ hsum
    intro i
    simpa using h0 i.succ
  obtain ⟨G', hG'c, hG'i, hG'eq⟩ := hind G₀ hG₀c hG₀i
  let H : ℝ → EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun t z => Fin.cons e (fun i => (1 - t) • ι (L (F z i.succ)) + t • F z i.succ)
  have hHc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => H p.1 p.2)
      (Icc 0 1 ×ˢ Metric.sphere 0 1) := by
    refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [H, Fin.cons_zero]
      exact continuousOn_const
    · simp only [H, Fin.cons_succ]
      have hFs : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.2 i.succ)
          (Icc 0 1 ×ˢ Metric.sphere 0 1) :=
        (continuousOn_pi.1 hF i.succ).comp continuousOn_snd (fun p hp => hp.2)
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.sub continuousOn_fst).smul
          ((hιcont.comp hLcont).comp_continuousOn hFs)
      · exact continuousOn_fst.smul hFs
  have hHi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      LinearIndependent ℝ (H t z) := by
    intro t _ z hz
    choose a ha using fun i : Fin k => hdec (F z i.succ)
    have hHs : ∀ i, H t z i.succ = F z i.succ - ((1 - t) * a i) • e := by
      intro i
      simp only [H, Fin.cons_succ]
      have hai := ha i
      generalize ι (L (F z i.succ)) = u at hai ⊢
      rw [hai]
      module
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [hHs] at hg
    have hH0 : H t z 0 = e := by simp [H]
    rw [hH0] at hg
    let g' : Fin (k + 1) → ℝ :=
      Fin.cons (g 0 - ∑ i, g i.succ * ((1 - t) * a i)) (fun i => g i.succ)
    have hsum : ∑ j, g' j • F z j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [g', Fin.cons_zero, Fin.cons_succ]
      rw [he0 z hz, ← hg]
      simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul, smul_smul]
      abel
    have h0 := (Fintype.linearIndependent_iff.mp (hFi z hz)) _ hsum
    have hs : ∀ i : Fin k, g i.succ = 0 := fun i => by simpa [g'] using h0 i.succ
    intro j
    refine Fin.cases ?_ (fun i => hs i) j
    have := h0 0
    simpa [g', hs] using this
  let Gext : EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun z => Fin.cons e (fun i => ι (G' z i))
  have hH0 : frameExtends (H 0) := by
    refine ⟨Gext, ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun j => ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Gext, Fin.cons_zero]
        exact continuousOn_const
      · simp only [Gext, Fin.cons_succ]
        exact hιcont.comp_continuousOn (continuousOn_pi.1 hG'c i)
    · intro z hz
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_succ] at hg
      simp only [Gext, Fin.cons_zero, Fin.cons_succ] at hg
      rw [← hιsum] at hg
      have hin : inner ℝ e (g 0 • e + ι (∑ i, g i.succ • G' z i)) = 0 := by
        rw [hg]; simp
      rw [inner_add_right, hperp, inner_smul_right, add_zero] at hin
      have hg0 : g 0 = 0 := by
        rcases mul_eq_zero.mp hin with h | h
        · exact h
        · exact absurd h hee
      rw [hg0, zero_smul, zero_add] at hg
      have h1 := (Fintype.linearIndependent_iff.mp (hG'i z hz)) _ (hιinj _ hg)
      intro j
      exact Fin.cases hg0 (fun i => h1 i) j
    · intro z hz
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [Gext, H]
      · simp only [Gext, H, Fin.cons_succ]
        rw [hG'eq z hz]
        simp [G₀]
  refine frameExtends_of_homotopy H hHc hHi hH0 F ?_
  intro z hz
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [H, he0 z hz]
  · simp [H]

theorem exists_frame_extension {k N : ℕ} (hkN : k + 2 ≤ N)
    (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hind : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (F z)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N),
      ContinuousOn G (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (G z)) ∧
      ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G z = F z := by
  induction k generalizing N with
  | zero =>
    refine ⟨F, ?_, fun z _ => linearIndependent_empty_type, fun z _ => rfl⟩
    have : F = fun _ => (fun i => Fin.elim0 i) := by
      funext z i; exact Fin.elim0 i
    rw [this]
    exact continuousOn_const
  | succ k ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hk' : k + 2 ≤ N' := by omega
    obtain ⟨F', hF'C, hF'ind⟩ := exists_smooth_frame_near F hF hind
    have hF'c : Continuous F' := hF'C.continuous
    have hF'lin : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearIndependent ℝ (F' z) := by
      intro z hz
      have h := hF'ind 0 ⟨le_refl _, zero_le_one⟩ z hz
      simpa using h
    obtain ⟨e, he⟩ := exists_vector_notMem_span hkN F' hF'C
    obtain ⟨z₀, hz₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he z₀ hz₀ (Submodule.zero_mem _)
    let H2 : ℝ → EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N' + 1)) :=
      fun s z => Fin.cons ((1 - s) • F' z 0 + s • e) (Fin.tail (F' z))
    have hH2c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => H2 p.1 p.2) := by
      refine Continuous.finCons ?_ ?_
      · exact ((continuous_const.sub continuous_fst).smul
          ((continuous_apply 0).comp (hF'c.comp continuous_snd))).add
          (continuous_fst.smul continuous_const)
      · exact continuous_pi fun i => (continuous_apply i.succ).comp (hF'c.comp continuous_snd)
    have hH2ind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearIndependent ℝ (H2 s z) := by
      intro s hs z hz
      have hlin := hF'lin z hz
      rw [← Fin.cons_self_tail (F' z), linearIndependent_finCons] at hlin
      obtain ⟨htail, ha⟩ := hlin
      refine linearIndependent_finCons.mpr ⟨htail, ?_⟩
      intro hmem
      by_cases hs0 : s = 0
      · subst hs0
        apply ha
        simpa using hmem
      · apply he z hz
        have hsub : Submodule.span ℝ (Set.range (Fin.tail (F' z))) ≤
            Submodule.span ℝ (Set.range (F' z)) :=
          Submodule.span_mono (Set.range_comp_subset_range Fin.succ (F' z))
        have ha' : F' z 0 ∈ Submodule.span ℝ (Set.range (F' z)) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hw := hsub hmem
        have hkey : e = s⁻¹ • (((1 - s) • F' z 0 + s • e) - (1 - s) • F' z 0) := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0, one_smul]
        rw [hkey]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ ha'))
    have hext1 : frameExtends (H2 1) := by
      refine frameExtends_cons (fun G hG hGi => ih hk' G hG hGi) he0 (H2 1) ?_ ?_ ?_
      · exact (hH2c.comp (Continuous.prodMk_right (1 : ℝ))).continuousOn
      · exact hH2ind 1 ⟨zero_le_one, le_refl _⟩
      · intro z _
        simp [H2]
    have hextF' : frameExtends F' := by
      refine frameExtends_of_homotopy (fun t z => H2 (1 - t) z) ?_ ?_ ?_ F' ?_
      · exact ((hH2c.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))).continuousOn
      · intro t ht z hz
        exact hH2ind (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ z hz
      · simpa using hext1
      · intro z _
        simp [H2]
    have hextF : frameExtends F := by
      refine frameExtends_of_homotopy (fun t z => (1 - t) • F' z + t • F z) ?_ hF'ind ?_ F ?_
      · refine ContinuousOn.add ?_ ?_
        · exact ((continuous_const.sub continuous_fst).smul (hF'c.comp continuous_snd)).continuousOn
        · exact continuous_fst.continuousOn.smul
            (hF.comp continuous_snd.continuousOn (fun p hp => hp.2))
      · simpa using hextF'
      · intro z _
        simp
    exact hextF

def whitneyHalf : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1}

def whitneyBdry : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 1 = 0 ∨ y 0 ^ 2 + y 1 ^ 2 = 1}

def whitneyBand (r : ℝ) : Set (Fin 2 → ℝ) :=
  {y | y ∈ whitneyHalf ∧ (y 1 ≤ r ∨ (1 - r) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2)}

def blockMat {m ℓ : ℕ} (A : Fin ℓ → Fin m → ℝ) (B : Fin (m - ℓ) → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if h : (j : ℕ) < ℓ then A ⟨j, h⟩ i
    else B ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ i

structure IsWhitneyFrame {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 2 ≤ m)
    (T : (Fin 2 → ℝ) → Fin 2 → (Fin m → ℝ)) (SL : (Fin 2 → ℝ) → Fin ℓ → (Fin m → ℝ))
    (SR : (Fin 2 → ℝ) → Fin (m - ℓ) → (Fin m → ℝ)) : Prop where
  contT : ContinuousOn T whitneyHalf
  indT : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (T y)
  contL : ContinuousOn SL (whitneyHalf ∩ {y | y 1 = 0})
  contR : ContinuousOn SR (whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1})
  indL : ∀ y ∈ whitneyHalf, y 1 = 0 → LinearIndependent ℝ (Fin.cons (T y 1) (SL y))
  headL : ∀ y ∈ whitneyHalf, y 1 = 0 → SL y ⟨0, by omega⟩ = T y 0
  indR : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 →
    LinearIndependent ℝ (Fin.cons (y 0 • T y 0 + y 1 • T y 1) (SR y))
  headR : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 →
    SR y ⟨0, by omega⟩ = (-(y 1)) • T y 0 + y 0 • T y 1
  sign : SignType.sign (blockMat (SL ![-1, 0]) (SR ![-1, 0])).det =
    -SignType.sign (blockMat (SL ![1, 0]) (SR ![1, 0])).det
  det_ne : (blockMat (SL ![-1, 0]) (SR ![-1, 0])).det ≠ 0

theorem exists_normalFrame_boundary {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 2 ≤ m)
    {T : (Fin 2 → ℝ) → Fin 2 → (Fin m → ℝ)} {SL : (Fin 2 → ℝ) → Fin ℓ → (Fin m → ℝ)}
    {SR : (Fin 2 → ℝ) → Fin (m - ℓ) → (Fin m → ℝ)} (hW : IsWhitneyFrame hℓ hℓm T SL SR) :
    ∃ Fb : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ), ContinuousOn Fb whitneyBdry ∧
      (∀ y ∈ whitneyBdry, LinearIndependent ℝ (Fin.append (T y) (Fb y))) ∧
      (∀ y ∈ whitneyHalf, y 1 = 0 → ∀ (j : Fin (m - 2)) (hj : (j : ℕ) + 1 < ℓ),
        Fb y j = SL y ⟨(j : ℕ) + 1, hj⟩) ∧
      ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (m - 2), ℓ ≤ (j : ℕ) + 1 →
        Fb y j = SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩ := by
  classical
  obtain ⟨contT, indT, contL, contR, indL, headL, indR, headR, hsign, hdetne⟩ := hW
  set K1 : Set (Fin 1 → ℝ) := Icc (fun _ => -1) (fun _ => 1) with hK1def
  have hK1 : IsCompact K1 := isCompact_Icc
  have hK1c : Convex ℝ K1 := convex_Icc _ _
  have hpath : ∀ (S : Set (Fin m)) (Q : (Fin 1 → ℝ) → Fin m → Fin m → ℝ), ContinuousOn Q K1 →
      (∀ y ∈ K1, LinearIndependent ℝ (fun j : {j // j ∉ S} => Q y j)) →
      ∀ Q₀ Q₁ : Fin m → Fin m → ℝ, (∀ j, j ∉ S → Q₀ j = Q (fun _ => -1) j) →
      (∀ j, j ∉ S → Q₁ j = Q (fun _ => 1) j) →
      0 < (Matrix.of Q₀).det * (Matrix.of Q₁).det →
      ∃ N : (Fin 1 → ℝ) → Fin m → Fin m → ℝ, ContinuousOn N K1 ∧ N (fun _ => -1) = Q₀ ∧
        N (fun _ => 1) = Q₁ ∧ (∀ y ∈ K1, ∀ j, j ∉ S → N y j = Q y j) ∧
        ∀ y ∈ K1, LinearIndependent ℝ (N y) := by
    intro S Q hQc hQi Q₀ Q₁ hQ₀ hQ₁ hdet
    let Bm : (Fin 1 → ℝ) → Matrix {j // j ∉ S} (Fin m) ℝ := fun y => Matrix.of fun i => Q y i
    let G : (Fin 1 → ℝ) → Matrix {j // j ∉ S} {j // j ∉ S} ℝ := fun y => Bm y * (Bm y).transpose
    let Gi : (Fin 1 → ℝ) → Matrix {j // j ∉ S} {j // j ∉ S} ℝ :=
      fun y => (G y).det⁻¹ • (G y).adjugate
    let Pm : (Fin 1 → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => 1 - (Bm y).transpose * (Gi y * Bm y)
    have hBsum : ∀ y (g : {j // j ∉ S} → ℝ), Matrix.mulVec (Bm y).transpose g = ∑ i, g i • Q y i := by
      intro y g
      funext k
      simp [Bm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hGdet : ∀ y ∈ K1, (G y).det ≠ 0 := by
      intro y hy h0
      obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : Matrix.mulVec (Bm y).transpose g = 0 := by
        have h2 : (Matrix.mulVec (Bm y).transpose g) ⬝ᵥ (Matrix.mulVec (Bm y).transpose g) = 0 := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
          have : Matrix.mulVec (G y) g = 0 := hg
          simp only [G] at this
          rw [this, zero_dotProduct]
        exact dotProduct_self_eq_zero.1 h2
      rw [hBsum] at h1
      exact hg0 (funext (Fintype.linearIndependent_iff.1 (hQi y hy) g h1))
    have hGGi : ∀ y ∈ K1, G y * Gi y = 1 := by
      intro y hy
      simp only [Gi, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hGdet y hy),
        one_smul]
    have hGiG : ∀ y ∈ K1, Gi y * G y = 1 := by
      intro y hy
      simp only [Gi, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hGdet y hy),
        one_smul]
    have hBP : ∀ y ∈ K1, Bm y * Pm y = 0 := by
      intro y hy
      simp only [Pm, Matrix.mul_sub, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      change Bm y - G y * Gi y * Bm y = 0
      rw [hGGi y hy, Matrix.one_mul, sub_self]
    have hPB : ∀ y ∈ K1, Pm y * (Bm y).transpose = 0 := by
      intro y hy
      simp only [Pm, Matrix.sub_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      change (Bm y).transpose - (Bm y).transpose * (Gi y * G y) = 0
      rw [hGiG y hy, Matrix.mul_one, sub_self]
    have hPP : ∀ y ∈ K1, Pm y * Pm y = Pm y := by
      intro y hy
      conv_lhs => rw [show Pm y * Pm y = Pm y - (Bm y).transpose * (Gi y * (Bm y * Pm y)) by
        simp only [Pm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]]
      rw [hBP y hy, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    have hQr : Continuous (fun y : K1 => Q y) := hQc.domRestrict
    have hBc : Continuous (fun y : K1 => Bm y) :=
      continuous_pi fun i => continuous_pi fun k =>
        (continuous_apply k).comp ((continuous_apply (i : Fin m)).comp hQr)
    have hGc : Continuous (fun y : K1 => G y) := hBc.matrix_mul hBc.matrix_transpose
    have hGic : Continuous (fun y : K1 => Gi y) :=
      (hGc.matrix_det.inv₀ (fun y => hGdet y y.2)).smul hGc.matrix_adjugate
    have hPmc : Continuous (fun y : K1 => Pm y) :=
      continuous_const.sub (hBc.matrix_transpose.matrix_mul (hGic.matrix_mul hBc))
    let P : (Fin 1 → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun y =>
      LinearMap.toContinuousLinearMap (Matrix.toLin' (Pm y))
    have hPapp : ∀ y v, P y v = Matrix.mulVec (Pm y) v := fun y v => rfl
    have hPc : ContinuousOn P K1 := by
      rw [continuousOn_clm_apply]
      intro v
      simp only [hPapp]
      exact continuousOn_iff_continuous_domRestrict.2 (hPmc.matrix_mulVec continuous_const)
    have hPidem : ∀ y ∈ K1, (P y).comp (P y) = P y := by
      intro y hy
      ext1 v
      rw [ContinuousLinearMap.comp_apply, hPapp, hPapp, Matrix.mulVec_mulVec, hPP y hy]
    have hcard : Fintype.card {j // j ∉ S} + Fintype.card {j // j ∈ S} = m := by
      have h1 := Fintype.card_subtype_compl (fun j : Fin m => j ∈ S)
      have h2 := Fintype.card_subtype_le (fun j : Fin m => j ∈ S)
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hPrank : ∀ y ∈ K1, Module.finrank ℝ
        (LinearMap.range (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) = Fintype.card {j // j ∈ S} := by
      intro y hy
      have hcoe : (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = Matrix.toLin' (Pm y) := rfl
      have hker : LinearMap.ker (Matrix.toLin' (Pm y)) =
          LinearMap.range (Matrix.toLin' (Bm y).transpose) := by
        ext v
        rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.toLin'_apply]
        constructor
        · intro hv
          refine ⟨Matrix.mulVec (Gi y) (Matrix.mulVec (Bm y) v), ?_⟩
          rw [Matrix.toLin'_apply]
          have h : Matrix.mulVec (Pm y) v = v - Matrix.mulVec
              ((Bm y).transpose) (Matrix.mulVec (Gi y) (Matrix.mulVec (Bm y) v)) := by
            simp only [Pm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          rw [hv] at h
          exact (sub_eq_zero.1 h.symm).symm
        · rintro ⟨c, rfl⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hPB y hy, Matrix.zero_mulVec]
      have hinj : Function.Injective (Matrix.toLin' (Bm y).transpose) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        rw [Matrix.toLin'_apply] at hc
        have h1 : Matrix.mulVec (G y) c = 0 := by
          simp only [G]
          rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
        have h2 := congrArg (Matrix.mulVec (Gi y)) h1
        rwa [Matrix.mulVec_mulVec, hGiG y hy, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Pm y))
      rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fin_fun] at h
      rw [hcoe]
      omega
    obtain ⟨E, hEc, hE⟩ := exists_frame_of_projections hK1 hK1c P hPc hPidem hPrank
    have hK1mem : ∀ y : Fin 1 → ℝ, y ∈ K1 ↔ y 0 ∈ Icc (-1 : ℝ) 1 := by
      intro y
      simp only [hK1def, mem_Icc, Pi.le_def, Fin.forall_fin_one]
    have hy₀ : (fun _ : Fin 1 => (-1 : ℝ)) ∈ K1 := (hK1mem _).2 ⟨le_rfl, by norm_num⟩
    have hy₁ : (fun _ : Fin 1 => (1 : ℝ)) ∈ K1 := (hK1mem _).2 ⟨by norm_num, le_rfl⟩
    set eS := Fintype.equivFin {j // j ∈ S} with heS
    let Eh : (Fin 1 → ℝ) → Fin m → Fin m → ℝ := fun y j =>
      if h : j ∈ S then E y (eS ⟨j, h⟩) else Q y j
    have hEperp : ∀ y ∈ K1, ∀ k, Matrix.mulVec (Bm y) (E y k) = 0 := by
      intro y hy k
      obtain ⟨v, hv⟩ := LinearMap.mem_range.1 ((hE y hy).2 k)
      rw [← hv]
      change Matrix.mulVec (Bm y) (Matrix.mulVec (Pm y) v) = 0
      rw [Matrix.mulVec_mulVec, hBP y hy, Matrix.zero_mulVec]
    have hEhi : ∀ y ∈ K1, LinearIndependent ℝ (Eh y) := by
      intro y hy
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S)] at hc
      have h1 : ∑ i : {j // j ∈ S}, c i • Eh y i = ∑ i : {j // j ∈ S}, c i • E y (eS i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Eh, i.2, ↓reduceDIte]
      have h2 : ∑ i : {j // j ∉ S}, c i • Eh y i = ∑ i : {j // j ∉ S}, c i • Q y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Eh, i.2, ↓reduceDIte]
      rw [h1, h2] at hc
      set u := ∑ i : {j // j ∉ S}, c i • Q y i with hu
      set w := ∑ i : {j // j ∈ S}, c i • E y (eS i) with hw
      have hBw : Matrix.mulVec (Bm y) w = 0 := by
        simp only [hw, Matrix.mulVec_sum, Matrix.mulVec_smul, hEperp y hy, smul_zero,
          Finset.sum_const_zero]
      have hu0 : u = 0 := by
        have huw : u = -w := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hc
        have hBu : Matrix.mulVec (Bm y) u = 0 := by
          rw [huw, Matrix.mulVec_neg, hBw, neg_zero]
        have hu' : u = Matrix.mulVec (Bm y).transpose (fun i => c i) := by rw [hBsum]
        have h3 : u ⬝ᵥ u = 0 := by
          rw [show u ⬝ᵥ u = Matrix.mulVec (Bm y).transpose (fun i => c i) ⬝ᵥ u from by rw [← hu'],
            dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBu,
            zero_dotProduct]
        exact dotProduct_self_eq_zero.1 h3
      have hcfix : ∀ i : {j // j ∉ S}, c i = 0 :=
        Fintype.linearIndependent_iff.1 (hQi y hy) (fun i => c i) hu0
      have hw0 : w = 0 := by rw [hu0, add_zero] at hc; exact hc
      have hcfree : ∀ i : {j // j ∈ S}, c i = 0 :=
        Fintype.linearIndependent_iff.1 ((hE y hy).1.comp eS eS.injective) (fun i => c i) hw0
      intro j
      by_cases hj : j ∈ S
      · exact hcfree ⟨j, hj⟩
      · exact hcfix ⟨j, hj⟩
    have hEhc : ContinuousOn Eh K1 := by
      refine continuousOn_pi.2 fun j => ?_
      by_cases hj : j ∈ S
      · simp only [Eh, hj, ↓reduceDIte]
        exact continuousOn_pi.1 hEc _
      · simp only [Eh, hj, ↓reduceDIte]
        exact continuousOn_pi.1 hQc j
    let dE : (Fin 1 → ℝ) → ℝ := fun y => (Matrix.of (Eh y)).det
    have hdEc : ContinuousOn dE K1 :=
      continuousOn_iff_continuous_domRestrict.2
        (Continuous.matrix_det (A := fun y : K1 => Matrix.of (Eh y)) hEhc.domRestrict)
    have hdE0 : ∀ y ∈ K1, dE y ≠ 0 := by
      intro y hy
      have hu : IsUnit (Matrix.of (Eh y)) := Matrix.linearIndependent_row_iff_isUnit.1 (hEhi y hy)
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hdEpos : 0 < dE (fun _ => -1) * dE (fun _ => 1) := by
      let f : ℝ → ℝ := fun s => dE (fun _ => s)
      have hmap : ∀ s ∈ Icc (-1 : ℝ) 1, (fun _ : Fin 1 => s) ∈ K1 := fun s hs => (hK1mem _).2 hs
      have hf : ContinuousOn f (Icc (-1) 1) :=
        hdEc.comp (continuous_pi fun _ => continuous_id).continuousOn hmap
      have hf0 : ∀ s ∈ Icc (-1 : ℝ) 1, f s ≠ 0 := fun s hs => hdE0 _ (hmap s hs)
      rcases lt_or_gt_of_ne (hf0 (-1) ⟨le_rfl, by norm_num⟩) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hf0 1 ⟨by norm_num, le_rfl⟩) with h2 | h2
      · exact mul_pos_of_neg_of_neg h1 h2
      · exfalso
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by norm_num) hf ⟨h1.le, h2.le⟩
        exact hf0 s hs hs0
      · exfalso
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (by norm_num) hf ⟨h2.le, h1.le⟩
        exact hf0 s hs hs0
      · exact mul_pos h1 h2
    set E₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of (Eh (fun _ => -1)) with hE₀def
    set E₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of (Eh (fun _ => 1)) with hE₁def
    have hE₀u : IsUnit E₀.det := isUnit_iff_ne_zero.2 (hdE0 _ hy₀)
    have hE₁u : IsUnit E₁.det := isUnit_iff_ne_zero.2 (hdE0 _ hy₁)
    set W₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of Q₀ * E₀⁻¹ with hW₀def
    set W₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of Q₁ * E₁⁻¹ with hW₁def
    have hW₀E : W₀ * E₀ = Matrix.of Q₀ := by
      rw [hW₀def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE₀u, Matrix.mul_one]
    have hW₁E : W₁ * E₁ = Matrix.of Q₁ := by
      rw [hW₁def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE₁u, Matrix.mul_one]
    have hW₀fix : ∀ i, i ∉ S → ∀ j, W₀ i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      intro i hi j
      have hrow : ∀ k, Matrix.of Q₀ i k = E₀ i k := by
        intro k
        simp [hE₀def, Eh, hi, hQ₀ i hi]
      have h : W₀ i j = (E₀ * E₀⁻¹) i j := by
        simp only [hW₀def, Matrix.mul_apply, hrow]
      rw [h, Matrix.mul_nonsing_inv _ hE₀u]
    have hW₁fix : ∀ i, i ∉ S → ∀ j, W₁ i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      intro i hi j
      have hrow : ∀ k, Matrix.of Q₁ i k = E₁ i k := by
        intro k
        simp [hE₁def, Eh, hi, hQ₁ i hi]
      have h : W₁ i j = (E₁ * E₁⁻¹) i j := by
        simp only [hW₁def, Matrix.mul_apply, hrow]
      rw [h, Matrix.mul_nonsing_inv _ hE₁u]
    have hdetW : ∀ W : Matrix (Fin m) (Fin m) ℝ,
        (∀ i, i ∉ S → ∀ j, W i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j) →
        W.det = (W.toSquareBlockProp (fun j => j ∈ S)).det := by
      intro W hW
      rw [Matrix.twoBlockTriangular_det W (fun j => j ∈ S)]
      · have h1 : W.toSquareBlockProp (fun j => ¬ j ∈ S) = 1 := by
          ext i j
          rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hW i i.2, Matrix.one_apply,
            Matrix.one_apply]
          simp [Subtype.ext_iff]
        rw [h1, Matrix.det_one, mul_one]
      · intro i hi j hj
        rw [hW i hi, Matrix.one_apply_ne]
        rintro rfl
        exact hi hj
    set Y₀ := W₀.toSquareBlockProp (fun j => j ∈ S) with hY₀def
    set Y₁ := W₁.toSquareBlockProp (fun j => j ∈ S) with hY₁def
    have hY : 0 < Y₀.det * Y₁.det := by
      rw [← hdetW W₀ hW₀fix, ← hdetW W₁ hW₁fix]
      have h : W₀.det * W₁.det =
          ((Matrix.of Q₀).det * (Matrix.of Q₁).det) * (dE (fun _ => -1) * dE (fun _ => 1))⁻¹ := by
        simp only [hW₀def, hW₁def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          dE, hE₀def, hE₁def, mul_inv]
        ring
      rw [h]
      exact mul_pos hdet (inv_pos.2 hdEpos)
    have hjoinpos : ∀ Y₀ Y₁ : Matrix {j // j ∈ S} {j // j ∈ S} ℝ, 0 < Y₀.det → 0 < Y₁.det →
        ∃ Z : ℝ → Matrix {j // j ∈ S} {j // j ∈ S} ℝ, Continuous Z ∧ Z 0 = Y₀ ∧ Z 1 = Y₁ ∧
          ∀ t, 0 < (Z t).det := by
      intro Y₀ Y₁ h₀ h₁
      have hJ := Matrix.joinedIn_det_pos (A := Y₀.submatrix eS.symm eS.symm)
        (B := Y₁.submatrix eS.symm eS.symm) (by rwa [Matrix.det_submatrix_equiv_self])
        (by rwa [Matrix.det_submatrix_equiv_self])
      refine ⟨fun t => (hJ.somePath.extend t).submatrix eS eS,
        hJ.somePath.continuous_extend.matrix_submatrix _ _, ?_, ?_, fun t => ?_⟩
      · simp only [Path.extend_zero, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
          Matrix.submatrix_id_id]
      · simp only [Path.extend_one, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
          Matrix.submatrix_id_id]
      · rw [Matrix.det_submatrix_equiv_self]
        exact hJ.somePath_mem _
    have hjoin : ∀ Y₀ Y₁ : Matrix {j // j ∈ S} {j // j ∈ S} ℝ, 0 < Y₀.det * Y₁.det →
        ∃ Z : ℝ → Matrix {j // j ∈ S} {j // j ∈ S} ℝ, Continuous Z ∧ Z 0 = Y₀ ∧ Z 1 = Y₁ ∧
          ∀ t, (Z t).det ≠ 0 := by
      intro Y₀ Y₁ h
      have hne : Y₀.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
      rcases lt_or_gt_of_ne hne with h0 | h0
      · have h1 : Y₁.det < 0 := by
          by_contra hc
          have hc' := not_lt.1 hc
          nlinarith
        obtain ⟨i₀⟩ : Nonempty {j // j ∈ S} := by
          by_contra hn
          rw [not_nonempty_iff] at hn
          rw [Matrix.det_isEmpty] at h0
          norm_num at h0
        let D : Matrix {j // j ∈ S} {j // j ∈ S} ℝ :=
          Matrix.diagonal fun i => if i = i₀ then -1 else 1
        have hDD : D * D = 1 := by
          simp only [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext i
          split_ifs <;> norm_num
        have hDdet : D.det = -1 := by
          simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
        obtain ⟨Z, hZc, hZ0, hZ1, hZd⟩ := hjoinpos (D * Y₀) (D * Y₁)
          (by rw [Matrix.det_mul, hDdet]; linarith) (by rw [Matrix.det_mul, hDdet]; linarith)
        refine ⟨fun t => D * Z t, continuous_const.matrix_mul hZc, ?_, ?_, fun t => ?_⟩
        · simp only [hZ0, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
        · simp only [hZ1, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
        · rw [Matrix.det_mul, hDdet]
          have := hZd t
          intro h'
          linarith
      · have h1 : 0 < Y₁.det := by
          by_contra hc
          have hc' := not_lt.1 hc
          nlinarith
        obtain ⟨Z, hZc, hZ0, hZ1, hZd⟩ := hjoinpos Y₀ Y₁ h0 h1
        exact ⟨Z, hZc, hZ0, hZ1, fun t => (hZd t).ne'⟩
    obtain ⟨Z, hZc, hZ0, hZ1, hZd⟩ := hjoin Y₀ Y₁ hY
    let W : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t => Matrix.of fun i j =>
      if hi : i ∈ S then (if hj : j ∈ S then Z t ⟨i, hi⟩ ⟨j, hj⟩ else (1 - t) * W₀ i j + t * W₁ i j)
      else (1 : Matrix (Fin m) (Fin m) ℝ) i j
    have hWfix : ∀ t, ∀ i, i ∉ S → ∀ j, W t i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      intro t i hi j
      simp [W, hi]
    have hWblock : ∀ t, (W t).toSquareBlockProp (fun j => j ∈ S) = Z t := by
      intro t
      ext i j
      simp [W, Matrix.toSquareBlockProp_def]
    have hWdet : ∀ t, (W t).det ≠ 0 := fun t => by
      rw [hdetW _ (hWfix t), hWblock]
      exact hZd t
    have hW0 : W 0 = W₀ := by
      ext i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [W, hi, hj, hZ0, hY₀def, Matrix.toSquareBlockProp_def]
        · simp [W, hi, hj]
      · simp [W, hi, hW₀fix i hi j]
    have hW1 : W 1 = W₁ := by
      ext i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [W, hi, hj, hZ1, hY₁def, Matrix.toSquareBlockProp_def]
        · simp [W, hi, hj]
      · simp [W, hi, hW₁fix i hi j]
    have hWc : Continuous W := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp only [W, Matrix.of_apply, hi, hj, ↓reduceDIte]
          exact (continuous_apply _).comp ((continuous_apply _).comp hZc)
        · simp only [W, Matrix.of_apply, hi, hj, ↓reduceDIte]
          fun_prop
      · simp only [W, Matrix.of_apply, hi, ↓reduceDIte]
        exact continuous_const
    let tp : (Fin 1 → ℝ) → ℝ := fun y => (y 0 + 1) / 2
    have htp : Continuous tp := by fun_prop
    refine ⟨fun y i j => (W (tp y) * Matrix.of (Eh y)) i j, ?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_
      · exact (((continuous_apply k).comp ((continuous_apply i).comp hWc)).comp htp).continuousOn
      · exact continuousOn_pi.1 (continuousOn_pi.1 hEhc k) j
    · funext i j
      have h : tp (fun _ => -1) = 0 := by simp [tp]
      simp only [h, hW0]
      rw [← hE₀def, hW₀E]
      rfl
    · funext i j
      have h : tp (fun _ => 1) = 1 := by norm_num [tp]
      simp only [h, hW1]
      rw [← hE₁def, hW₁E]
      rfl
    · intro y hy j hj
      funext k
      change (W (tp y) * Matrix.of (Eh y)) j k = Q y j k
      have h : (W (tp y) * Matrix.of (Eh y)) j k = ((1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.of (Eh y)) j k := by
        simp only [Matrix.mul_apply, hWfix _ j hj]
      rw [h, Matrix.one_mul]
      simp [Eh, hj]
    · intro y hy
      have hd : (W (tp y) * Matrix.of (Eh y)).det ≠ 0 := by
        rw [Matrix.det_mul]
        exact mul_ne_zero (hWdet _) (hdE0 y hy)
      exact Matrix.linearIndependent_row_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  have hK1mem : ∀ y : Fin 1 → ℝ, y ∈ K1 ↔ y 0 ∈ Icc (-1 : ℝ) 1 := by
    intro y
    simp only [hK1def, mem_Icc, Pi.le_def, Fin.forall_fin_one]
  obtain ⟨cm, hcm⟩ : ∃ c : Fin 2 → ℝ, c = ![-1, 0] := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ c : Fin 2 → ℝ, c = ![1, 0] := ⟨_, rfl⟩
  rw [← hcm, ← hcp] at hsign
  rw [← hcm] at hdetne
  have hcm0 : cm 0 = -1 := by simp [hcm]
  have hcm1 : cm 1 = 0 := by simp [hcm]
  have hcp0 : cp 0 = 1 := by simp [hcp]
  have hcp1 : cp 1 = 0 := by simp [hcp]
  let pD : (Fin 1 → ℝ) → Fin 2 → ℝ := fun y => ![y 0, 0]
  let pC : (Fin 1 → ℝ) → Fin 2 → ℝ := fun y => ![y 0, Real.sqrt (1 - y 0 ^ 2)]
  have hpDc : Continuous pD := by fun_prop
  have hpCc : Continuous pC := by fun_prop
  have hsq : ∀ y ∈ K1, y 0 ^ 2 ≤ 1 := by
    intro y hy
    rw [hK1mem] at hy
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact hy
  have hpDK : ∀ y ∈ K1, pD y ∈ whitneyHalf ∧ pD y 1 = 0 := by
    intro y hy
    have := hsq y hy
    have e0 : pD y 0 = y 0 := by simp [pD]
    have e1 : pD y 1 = 0 := by simp [pD]
    refine ⟨⟨?_, ?_⟩, e1⟩
    · rw [e0, e1]; linarith
    · rw [e1]
  have hpCK : ∀ y ∈ K1, pC y ∈ whitneyHalf ∧ pC y 0 ^ 2 + pC y 1 ^ 2 = 1 := by
    intro y hy
    have h1 := hsq y hy
    have h2 : pC y 1 ^ 2 = 1 - y 0 ^ 2 := by
      simp only [pC, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Real.sq_sqrt (by linarith)
    have h3 : pC y 0 = y 0 := by simp [pC]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h2, h3]; linarith
    · simp only [pC, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Real.sqrt_nonneg _
    · rw [h2, h3]; ring
  have hpDm : pD (fun _ => -1) = cm := by
    funext i; fin_cases i <;> simp [pD, hcm]
  have hpDp : pD (fun _ => 1) = cp := by
    funext i; fin_cases i <;> simp [pD, hcp]
  have hpCm : pC (fun _ => -1) = cm := by
    funext i; fin_cases i <;> simp [pC, hcm]
  have hpCp : pC (fun _ => 1) = cp := by
    funext i; fin_cases i <;> simp [pC, hcp]
  let R : (Fin 2 → ℝ) → Fin m → Fin m → ℝ := fun c j =>
    if h : (j : ℕ) < ℓ then SL c ⟨j, h⟩ else SR c ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩
  have hR : ∀ c, (Matrix.of (R c)).det = (blockMat (SL c) (SR c)).det := by
    intro c
    rw [← Matrix.det_transpose (blockMat (SL c) (SR c))]
    congr 1
    ext i j
    by_cases h : (i : ℕ) < ℓ <;> simp [R, blockMat, Matrix.transpose_apply, h]
  have hdetrow : ∀ (R₀ R' : Fin m → Fin m → ℝ) (i₀ : Fin m) (a : ℝ),
      (∀ i, i ≠ i₀ → R' i = R₀ i) → R' i₀ = a • R₀ i₀ →
      (Matrix.of R').det = a * (Matrix.of R₀).det := by
    intro R₀ R' i₀ a h1 h2
    have h : Matrix.of R' = (Matrix.of R₀).updateRow i₀ (a • (Matrix.of R₀) i₀) := by
      ext i k
      rw [Matrix.updateRow_apply]
      by_cases h : i = i₀
      · subst h
        simp [h2]
      · simp [h, h1 i h]
    rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hprod : 0 < -(blockMat (SL cm) (SR cm)).det * (blockMat (SL cp) (SR cp)).det := by
    set a := (blockMat (SL cm) (SR cm)).det
    set b := (blockMat (SL cp) (SR cp)).det
    rcases lt_or_gt_of_ne hdetne with ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [sign_neg ha, sign_neg hb] at hsign; exact absurd hsign (by decide)
    · rw [sign_neg ha, hb, sign_zero] at hsign; exact absurd hsign (by decide)
    · nlinarith
    · nlinarith
    · rw [sign_pos ha, hb, sign_zero] at hsign; exact absurd hsign (by decide)
    · rw [sign_pos ha, sign_pos hb] at hsign; exact absurd hsign (by decide)
  have hcmH : cm ∈ whitneyHalf := by
    refine ⟨?_, ?_⟩ <;> simp [hcm0, hcm1]
  have hcpH : cp ∈ whitneyHalf := by
    refine ⟨?_, ?_⟩ <;> simp [hcp0, hcp1]
  let SD : Set (Fin m) := {j | ℓ < (j : ℕ)}
  let QD : (Fin 1 → ℝ) → Fin m → Fin m → ℝ := fun y j =>
    if h : (j : ℕ) < ℓ then SL (pD y) ⟨j, h⟩ else if (j : ℕ) = ℓ then T (pD y) 1 else 0
  let QDe : (Fin 2 → ℝ) → Fin m → Fin m → ℝ := fun c j =>
    if h : (j : ℕ) < ℓ then SL c ⟨j, h⟩ else if (j : ℕ) = ℓ then T c 1
      else SR c ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩
  have hQDc : ContinuousOn QD K1 := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases h : (j : ℕ) < ℓ
    · simp only [QD, h, ↓reduceDIte]
      exact continuousOn_pi.1 (contL.comp hpDc.continuousOn
        (fun y hy => ⟨(hpDK y hy).1, (hpDK y hy).2⟩)) ⟨j, h⟩
    · by_cases h' : (j : ℕ) = ℓ
      · simp only [QD, h, ↓reduceDIte]
        simp only [h', ↓reduceIte]
        exact continuousOn_pi.1 (contT.comp hpDc.continuousOn (fun y hy => (hpDK y hy).1)) 1
      · simp only [QD, h, ↓reduceDIte]
        simp only [h', ↓reduceIte]
        exact continuousOn_const
  have hQDi : ∀ y ∈ K1, LinearIndependent ℝ (fun j : {j // j ∉ SD} => QD y j) := by
    intro y hy
    have hp := hpDK y hy
    have hind := indL (pD y) hp.1 hp.2
    let φ : {j // j ∉ SD} → Fin (ℓ + 1) := fun j =>
      if h : ((j : Fin m) : ℕ) < ℓ then Fin.succ ⟨j, h⟩ else 0
    have hφ : Function.Injective φ := by
      intro a b hab
      have ha : ¬ ℓ < ((a : Fin m) : ℕ) := a.2
      have hb : ¬ ℓ < ((b : Fin m) : ℕ) := b.2
      simp only [φ] at hab
      apply Subtype.ext
      apply Fin.ext
      split_ifs at hab with h1 h2 h2
      · have := congrArg Fin.val hab
        simp at this
        omega
      · exact absurd hab (Fin.succ_ne_zero _)
      · exact absurd hab.symm (Fin.succ_ne_zero _)
      · omega
    have heq : (fun j : {j // j ∉ SD} => QD y j) =
        (Fin.cons (T (pD y) 1) (SL (pD y)) : Fin (ℓ + 1) → Fin m → ℝ) ∘ φ := by
      funext j
      have hj : ¬ ℓ < ((j : Fin m) : ℕ) := j.2
      by_cases h : ((j : Fin m) : ℕ) < ℓ
      · simp only [QD, φ, h, ↓reduceDIte, Function.comp_apply, Fin.cons_succ]
      · have h' : ((j : Fin m) : ℕ) = ℓ := by omega
        simp only [QD, φ, h, ↓reduceDIte, Function.comp_apply, Fin.cons_zero]
        simp only [h', ↓reduceIte]
    rw [heq]
    exact hind.comp φ hφ
  have hQD0 : ∀ j, j ∉ SD → QDe cm j = QD (fun _ => -1) j := by
    intro j hj
    have hj' : ¬ ℓ < (j : ℕ) := hj
    by_cases h : (j : ℕ) < ℓ
    · simp [QDe, QD, h, hpDm]
    · have h' : (j : ℕ) = ℓ := by omega
      simp [QDe, QD, h', hpDm]
  have hQD1 : ∀ j, j ∉ SD → QDe cp j = QD (fun _ => 1) j := by
    intro j hj
    have hj' : ¬ ℓ < (j : ℕ) := hj
    by_cases h : (j : ℕ) < ℓ
    · simp [QDe, QD, h, hpDp]
    · have h' : (j : ℕ) = ℓ := by omega
      simp [QDe, QD, h', hpDp]
  have hQDedet : ∀ c : Fin 2 → ℝ, c ∈ whitneyHalf → c 1 = 0 → c 0 ^ 2 = 1 →
      (Matrix.of (QDe c)).det = c 0 * (blockMat (SL c) (SR c)).det := by
    intro c hc hc1 hc0
    rw [← hR]
    refine hdetrow (R c) (QDe c) ⟨ℓ, by omega⟩ (c 0) (fun i hi => ?_) ?_
    · have hi' : (i : ℕ) ≠ ℓ := fun h => hi (Fin.ext h)
      by_cases h : (i : ℕ) < ℓ
      · simp [QDe, R, h]
      · simp [QDe, R, h, hi']
    · have hh := headR c hc (by rw [hc1]; linarith)
      have hl : ¬ ℓ < ℓ := lt_irrefl ℓ
      simp only [QDe, R, hl, ↓reduceDIte, ↓reduceIte, Nat.sub_self]
      rw [hh, hc1]
      funext k
      simp only [neg_zero, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← sq, hc0, one_mul]
  have hDdet : 0 < (Matrix.of (QDe cm)).det * (Matrix.of (QDe cp)).det := by
    rw [hQDedet cm hcmH hcm1 (by rw [hcm0]; norm_num),
      hQDedet cp hcpH hcp1 (by rw [hcp0]; norm_num), hcm0, hcp0]
    linarith
  obtain ⟨ND, hNDc, hND0, hND1, hNDfix, hNDi⟩ :=
    hpath SD QD hQDc hQDi (QDe cm) (QDe cp) hQD0 hQD1 hDdet
  let SC : Set (Fin m) := {j | 0 < (j : ℕ) ∧ (j : ℕ) < ℓ}
  let ρ : (Fin 2 → ℝ) → Fin m → ℝ := fun c => c 0 • T c 0 + c 1 • T c 1
  let QC : (Fin 1 → ℝ) → Fin m → Fin m → ℝ := fun y j =>
    if (j : ℕ) = 0 then ρ (pC y)
      else if h : ℓ ≤ (j : ℕ) then SR (pC y) ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ else 0
  let QCe : (Fin 2 → ℝ) → Fin m → Fin m → ℝ := fun c j =>
    if (j : ℕ) = 0 then ρ c
      else if h : ℓ ≤ (j : ℕ) then SR c ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩
        else SL c ⟨j, by omega⟩
  have hTC : ContinuousOn (fun y => T (pC y)) K1 :=
    contT.comp hpCc.continuousOn (fun y hy => (hpCK y hy).1)
  have hQCc : ContinuousOn QC K1 := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases h : (j : ℕ) = 0
    · simp only [QC, h, ↓reduceIte, ρ]
      exact ((((continuous_apply 0).comp hpCc).continuousOn).smul (continuousOn_pi.1 hTC 0)).add
        ((((continuous_apply 1).comp hpCc).continuousOn).smul (continuousOn_pi.1 hTC 1))
    · by_cases h' : ℓ ≤ (j : ℕ)
      · simp only [QC, h, h', ↓reduceDIte, ↓reduceIte]
        exact continuousOn_pi.1 (contR.comp hpCc.continuousOn
          (fun y hy => ⟨(hpCK y hy).1, (hpCK y hy).2⟩)) _
      · simp only [QC, h, h', ↓reduceDIte, ↓reduceIte]
        exact continuousOn_const
  have hQCi : ∀ y ∈ K1, LinearIndependent ℝ (fun j : {j // j ∉ SC} => QC y j) := by
    intro y hy
    have hp := hpCK y hy
    have hind := indR (pC y) hp.1 hp.2
    let φ : {j // j ∉ SC} → Fin (m - ℓ + 1) := fun j =>
      if ((j : Fin m) : ℕ) = 0 then 0
        else Fin.succ ⟨((j : Fin m) : ℕ) - ℓ, by have := (j : Fin m).isLt; omega⟩
    have hφ : Function.Injective φ := by
      intro a b hab
      have ha : ¬ (0 < ((a : Fin m) : ℕ) ∧ ((a : Fin m) : ℕ) < ℓ) := a.2
      have hb : ¬ (0 < ((b : Fin m) : ℕ) ∧ ((b : Fin m) : ℕ) < ℓ) := b.2
      simp only [φ] at hab
      apply Subtype.ext
      apply Fin.ext
      split_ifs at hab with h1 h2 h2
      · omega
      · exact absurd hab.symm (Fin.succ_ne_zero _)
      · exact absurd hab (Fin.succ_ne_zero _)
      · have := congrArg Fin.val hab
        simp at this
        omega
    have heq : (fun j : {j // j ∉ SC} => QC y j) =
        (Fin.cons (pC y 0 • T (pC y) 0 + pC y 1 • T (pC y) 1) (SR (pC y)) :
          Fin (m - ℓ + 1) → Fin m → ℝ) ∘ φ := by
      funext j
      have hj : ¬ (0 < ((j : Fin m) : ℕ) ∧ ((j : Fin m) : ℕ) < ℓ) := j.2
      by_cases h : ((j : Fin m) : ℕ) = 0
      · simp only [QC, φ, h, ↓reduceIte, ρ, Function.comp_apply, Fin.cons_zero]
      · have h' : ℓ ≤ ((j : Fin m) : ℕ) := by omega
        simp only [QC, φ, h, h', ↓reduceIte, ↓reduceDIte, Function.comp_apply, Fin.cons_succ]
    rw [heq]
    exact hind.comp φ hφ
  have hQC0 : ∀ j, j ∉ SC → QCe cm j = QC (fun _ => -1) j := by
    intro j hj
    have hj' : ¬ (0 < (j : ℕ) ∧ (j : ℕ) < ℓ) := hj
    by_cases h : (j : ℕ) = 0
    · simp [QCe, QC, h, hpCm]
    · have h' : ℓ ≤ (j : ℕ) := by omega
      simp [QCe, QC, h, h', hpCm]
  have hQC1 : ∀ j, j ∉ SC → QCe cp j = QC (fun _ => 1) j := by
    intro j hj
    have hj' : ¬ (0 < (j : ℕ) ∧ (j : ℕ) < ℓ) := hj
    by_cases h : (j : ℕ) = 0
    · simp [QCe, QC, h, hpCp]
    · have h' : ℓ ≤ (j : ℕ) := by omega
      simp [QCe, QC, h, h', hpCp]
  have hQCedet : ∀ c : Fin 2 → ℝ, c ∈ whitneyHalf → c 1 = 0 →
      (Matrix.of (QCe c)).det = c 0 * (blockMat (SL c) (SR c)).det := by
    intro c hc hc1
    rw [← hR]
    refine hdetrow (R c) (QCe c) ⟨0, by omega⟩ (c 0) (fun i hi => ?_) ?_
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      by_cases h : ℓ ≤ (i : ℕ)
      · have h2 : ¬ (i : ℕ) < ℓ := by omega
        simp [QCe, R, h, hi', h2]
      · have h2 : (i : ℕ) < ℓ := by omega
        simp [QCe, R, h, hi', h2]
    · have hh := headL c hc hc1
      have hl : (0 : ℕ) < ℓ := by omega
      simp only [QCe, R, hl, ↓reduceDIte, ↓reduceIte, ρ]
      rw [hh, hc1, zero_smul, add_zero]
  have hCdet : 0 < (Matrix.of (QCe cm)).det * (Matrix.of (QCe cp)).det := by
    rw [hQCedet cm hcmH hcm1, hQCedet cp hcpH hcp1, hcm0, hcp0]
    linarith
  obtain ⟨NC, hNCc, hNC0, hNC1, hNCfix, hNCi⟩ :=
    hpath SC QC hQCc hQCi (QCe cm) (QCe cp) hQC0 hQC1 hCdet
  let yt : (Fin 2 → ℝ) → Fin 1 → ℝ := fun y _ => y 0
  have hyt : Continuous yt := by fun_prop
  have hytK : ∀ y ∈ whitneyHalf, yt y ∈ K1 := by
    intro y hy
    rw [hK1mem]
    have h1 : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1)]
    rw [sq_le_one_iff_abs_le_one, abs_le] at h1
    exact h1
  have hcorner : ∀ y ∈ whitneyHalf, y 1 = 0 → y 0 ^ 2 + y 1 ^ 2 = 1 →
      (y = cm ∧ yt y = fun _ => -1) ∨ (y = cp ∧ yt y = fun _ => 1) := by
    intro y hy hy1 hyc
    rw [hy1] at hyc
    have h : (y 0 - 1) * (y 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h | h
    · right
      have h0 : y 0 = 1 := by linarith
      refine ⟨?_, funext fun _ => h0⟩
      funext i; fin_cases i
      · simp [hcp, h0]
      · simp [hcp, hy1]
    · left
      have h0 : y 0 = -1 := by linarith
      refine ⟨?_, funext fun _ => h0⟩
      funext i; fin_cases i
      · simp [hcm, h0]
      · simp [hcm, hy1]
  have hcornerL : ∀ y ∈ whitneyHalf, y 1 = 0 → y 0 ^ 2 + y 1 ^ 2 = 1 →
      ∀ (j : Fin (m - 2)) (h : (j : ℕ) + 1 < ℓ),
        SL y ⟨(j : ℕ) + 1, h⟩ = NC (yt y) ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ := by
    intro y hy hy1 hyc j h
    have h1 : ¬ ((j : ℕ) + 1 = 0) := by omega
    have h2 : ¬ (ℓ ≤ (j : ℕ) + 1) := by omega
    rcases hcorner y hy hy1 hyc with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩
    · rw [hy', hNC0]
      simp [QCe, h2]
    · rw [hy', hNC1]
      simp [QCe, h2]
  have hcornerR : ∀ y ∈ whitneyHalf, y 1 = 0 → y 0 ^ 2 + y 1 ^ 2 = 1 →
      ∀ (j : Fin (m - 2)), ℓ ≤ (j : ℕ) + 1 →
        ND (yt y) ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩ =
          SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩ := by
    intro y hy hy1 hyc j h
    have h1 : ¬ ((j : ℕ) + 2 < ℓ) := by omega
    have h2 : ¬ ((j : ℕ) + 2 = ℓ) := by omega
    rcases hcorner y hy hy1 hyc with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩
    · rw [hy', hND0]
      simp [QDe, h1, h2]
    · rw [hy', hND1]
      simp [QDe, h1, h2]
  set Fb : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ) := fun y j =>
    if y 1 = 0 then
      (if h : (j : ℕ) + 1 < ℓ then SL y ⟨(j : ℕ) + 1, h⟩
        else ND (yt y) ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩)
    else (if h : (j : ℕ) + 1 < ℓ then NC (yt y) ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩
        else SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩) with hFb
  have hHc : IsClosed whitneyHalf := by
    have e : whitneyHalf = {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1} := rfl
    rw [e]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  refine ⟨Fb, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    have hbd : whitneyBdry = (whitneyHalf ∩ {y | y 1 = 0}) ∪
        (whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}) := by
      ext y
      constructor
      · rintro ⟨hH, h | h⟩
        exacts [Or.inl ⟨hH, h⟩, Or.inr ⟨hH, h⟩]
      · rintro (⟨hH, h⟩ | ⟨hH, h⟩)
        exacts [⟨hH, Or.inl h⟩, ⟨hH, Or.inr h⟩]
    rw [hbd]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hHc.inter (isClosed_eq (continuous_apply 1) continuous_const))
      (hHc.inter (isClosed_eq (by fun_prop) continuous_const))
    · have hEq : EqOn (fun y => Fb y j) (fun y => if h : (j : ℕ) + 1 < ℓ then SL y ⟨(j : ℕ) + 1, h⟩
          else ND (yt y) ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩)
          (whitneyHalf ∩ {y | y 1 = 0}) := by
        intro y hy
        have hy1 : y 1 = 0 := hy.2
        simp only [hFb, hy1, ↓reduceIte]
      refine ContinuousOn.congr ?_ hEq
      by_cases h : (j : ℕ) + 1 < ℓ
      · simp only [h, ↓reduceDIte]
        exact continuousOn_pi.1 contL _
      · simp only [h, ↓reduceDIte]
        exact (continuousOn_pi.1 hNDc _).comp hyt.continuousOn (fun y hy => hytK y hy.1)
    · have hEq : EqOn (fun y => Fb y j) (fun y => if h : (j : ℕ) + 1 < ℓ then
          NC (yt y) ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩
          else SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩)
          (whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}) := by
        intro y hy
        have hyc : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
        by_cases hy1 : y 1 = 0
        · by_cases h : (j : ℕ) + 1 < ℓ
          · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]
            exact hcornerL y hy.1 hy1 hyc j h
          · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]
            exact hcornerR y hy.1 hy1 hyc j (by omega)
        · simp only [hFb, hy1, ↓reduceIte]
      refine ContinuousOn.congr ?_ hEq
      by_cases h : (j : ℕ) + 1 < ℓ
      · simp only [h, ↓reduceDIte]
        exact (continuousOn_pi.1 hNCc _).comp hyt.continuousOn (fun y hy => hytK y hy.1)
      · simp only [h, ↓reduceDIte]
        exact continuousOn_pi.1 contR _
  · intro y hy
    have hyH : y ∈ whitneyHalf := hy.1
    set V := Submodule.span ℝ (Set.range (Fin.append (T y) (Fb y))) with hV
    have hT0 : T y 0 ∈ V := Submodule.subset_span ⟨Fin.castAdd (m - 2) 0, by simp⟩
    have hT1 : T y 1 ∈ V := Submodule.subset_span ⟨Fin.castAdd (m - 2) 1, by simp⟩
    have hF : ∀ j, Fb y j ∈ V := fun j => Submodule.subset_span ⟨Fin.natAdd 2 j, by simp⟩
    have key : ∀ N : Fin m → Fin m → ℝ, LinearIndependent ℝ N → (∀ i, N i ∈ V) → ⊤ ≤ V := by
      intro N hN hNV
      rw [← hN.span_eq_top_of_card_eq_finrank' (by simp)]
      exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hNV i)
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · by_cases hy1 : y 1 = 0
      · have hyD : pD (yt y) = y := by
          funext i; fin_cases i
          · simp [pD, yt]
          · simp [pD, hy1]
        refine key (ND (yt y)) (hNDi _ (hytK y hyH)) fun i => ?_
        by_cases hi : (i : ℕ) ≤ ℓ
        · rw [hNDfix _ (hytK y hyH) i (by simp [SD]; omega)]
          by_cases h : (i : ℕ) < ℓ
          · simp only [QD, h, ↓reduceDIte, hyD]
            by_cases h0 : (i : ℕ) = 0
            · have e : (⟨i, h⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext h0
              rw [e, headL y hyH hy1]
              exact hT0
            · have hF' := hF ⟨(i : ℕ) - 1, by omega⟩
              have e : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin ℓ) = ⟨i, h⟩ := Fin.ext (by simp; omega)
              have h' : ((i : ℕ) - 1) + 1 < ℓ := by omega
              simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
              rw [e] at hF'
              exact hF'
          · have h' : (i : ℕ) = ℓ := by omega
            simp only [QD, h, ↓reduceDIte]
            simp only [h', ↓reduceIte, hyD]
            exact hT1
        · have hF' := hF ⟨(i : ℕ) - 2, by omega⟩
          have h' : ¬ ((i : ℕ) - 2 + 1 < ℓ) := by omega
          have e : (⟨(i : ℕ) - 2 + 2, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
          simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
          rw [e] at hF'
          exact hF'
      · have hyc : y 0 ^ 2 + y 1 ^ 2 = 1 := by
          rcases hy.2 with h | h
          · exact absurd h hy1
          · exact h
        have hyC : pC (yt y) = y := by
          funext i; fin_cases i
          · simp [pC, yt]
          · simp only [pC, yt, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [show 1 - y 0 ^ 2 = y 1 ^ 2 by linarith]
            exact Real.sqrt_sq hyH.2
        refine key (NC (yt y)) (hNCi _ (hytK y hyH)) fun i => ?_
        by_cases h0 : (i : ℕ) = 0
        · rw [hNCfix _ (hytK y hyH) i (by simp [SC]; omega)]
          simp only [QC, h0, ↓reduceIte, ρ, hyC]
          exact V.add_mem (V.smul_mem _ hT0) (V.smul_mem _ hT1)
        · by_cases hl : (i : ℕ) < ℓ
          · have hF' := hF ⟨(i : ℕ) - 1, by omega⟩
            have h' : ((i : ℕ) - 1) + 1 < ℓ := by omega
            have e : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
            simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
            rw [e] at hF'
            exact hF'
          · rw [hNCfix _ (hytK y hyH) i (by simp [SC]; omega)]
            have hl' : ℓ ≤ (i : ℕ) := by omega
            simp only [QC, h0, hl', ↓reduceIte, ↓reduceDIte, hyC]
            by_cases hle : (i : ℕ) = ℓ
            · have e : (⟨(i : ℕ) - ℓ, by omega⟩ : Fin (m - ℓ)) = ⟨0, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [e, headR y hyH hyc]
              exact V.add_mem (V.smul_mem _ hT0) (V.smul_mem _ hT1)
            · have hF' := hF ⟨(i : ℕ) - 2, by omega⟩
              have h' : ¬ ((i : ℕ) - 2 + 1 < ℓ) := by omega
              have e : (⟨(i : ℕ) - 2 + 2 - ℓ, by omega⟩ : Fin (m - ℓ)) =
                  ⟨(i : ℕ) - ℓ, by omega⟩ := Fin.ext (by simp; omega)
              simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
              rw [e] at hF'
              exact hF'
    · simp only [Fintype.card_fin, Module.finrank_fin_fun]
      omega
  · intro y hy hy1 j hj
    simp only [hFb, hy1, hj, ↓reduceIte, ↓reduceDIte]
  · intro y hy hyc j hj
    have h : ¬ ((j : ℕ) + 1 < ℓ) := by omega
    by_cases hy1 : y 1 = 0
    · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]
      exact hcornerR y hy hy1 hyc j hj
    · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]

theorem exists_normalFrame_euclid {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 2 ≤ m)
    (hext : ℓ + 3 ≤ m ∨ 3 ≤ ℓ) {T : (Fin 2 → ℝ) → Fin 2 → (Fin m → ℝ)}
    (hT : ContinuousOn T whitneyHalf) (hTi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (T y))
    (Fb : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ)) (hFb : ContinuousOn Fb whitneyBdry)
    (hFbi : ∀ y ∈ whitneyBdry, LinearIndependent ℝ (Fin.append (T y) (Fb y))) :
    ∃ Fr : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ), ContinuousOn Fr whitneyHalf ∧
      (∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (T y) (Fr y))) ∧
      (∀ y ∈ whitneyHalf, y 1 = 0 → ∀ j : Fin (m - 2), (j : ℕ) + 1 < ℓ → Fr y j = Fb y j) ∧
      ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (m - 2), ℓ ≤ (j : ℕ) + 1 →
        Fr y j = Fb y j := by
  classical
  have hBH : whitneyBdry ⊆ whitneyHalf := fun y hy => hy.1
  have hHcl : IsClosed whitneyHalf := by
    have : whitneyHalf = {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1} := rfl
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 1))
  have hBcl : IsClosed whitneyBdry := by
    have : whitneyBdry = whitneyHalf ∩ ({y : Fin 2 → ℝ | y 1 = 0} ∪
        {y | y 0 ^ 2 + y 1 ^ 2 = 1}) := rfl
    rw [this]
    exact hHcl.inter ((isClosed_eq (continuous_apply 1) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const))
  have hHcpt : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded hHcl ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have := hy.1
    fin_cases i
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (y 1)]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg (y 0)]
  have hHconv : Convex ℝ whitneyHalf := by
    intro a ha b hb s t hs ht hst
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht' : t = 1 - s := by linarith
      subst ht'
      nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 0 - b 0)),
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 1 - b 1))]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  have triv : ∀ (s : ℕ) (S : (Fin 2 → ℝ) → Fin s → (Fin m → ℝ)), ContinuousOn S whitneyHalf →
      (∀ y ∈ whitneyHalf, LinearIndependent ℝ (S y)) →
      ∃ E : (Fin 2 → ℝ) → Fin (m - s) → (Fin m → ℝ), ContinuousOn E whitneyHalf ∧
        ∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (S y) (E y)) := by
    intro s S hSc hSi
    let Sm : (Fin 2 → ℝ) → Matrix (Fin m) (Fin s) ℝ := fun y => Matrix.of fun i j => S y j i
    let G : (Fin 2 → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun y => (Sm y).transpose * Sm y
    let Rm : (Fin 2 → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun y => (G y).det⁻¹ • (G y).adjugate
    let Q : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => Sm y * Rm y * (Sm y).transpose
    let P : (Fin 2 → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun y =>
      LinearMap.toContinuousLinearMap (Matrix.toLin' (1 - Q y))
    have hPapp : ∀ y v, P y v = Matrix.mulVec (1 - Q y) v := fun y v => rfl
    have hSmv : ∀ y (c : Fin s → ℝ), Matrix.mulVec (Sm y) c = ∑ j, c j • S y j := by
      intro y c
      ext i
      simp [Sm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hdet : ∀ y ∈ whitneyHalf, (G y).det ≠ 0 := by
      intro y hy h0
      obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : Matrix.mulVec (Sm y) g ⬝ᵥ Matrix.mulVec (Sm y) g = 0 := by
        have : g ⬝ᵥ Matrix.mulVec (G y) g = 0 := by rw [hg, dotProduct_zero]
        rw [← this]
        simp only [G, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [dotProduct_self_eq_zero, hSmv] at h1
      exact hg0 (funext (Fintype.linearIndependent_iff.1 (hSi y hy) g h1))
    have hRG : ∀ y ∈ whitneyHalf, Rm y * G y = 1 := by
      intro y hy
      simp only [Rm, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdet y hy),
        one_smul]
    have hGR : ∀ y ∈ whitneyHalf, G y * Rm y = 1 := by
      intro y hy
      simp only [Rm, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet y hy),
        one_smul]
    have hQQ : ∀ y ∈ whitneyHalf, Q y * Q y = Q y := by
      intro y hy
      have : Q y * Q y = Sm y * (Rm y * G y) * Rm y * (Sm y).transpose := by
        simp only [Q, G, Matrix.mul_assoc]
      rw [this, hRG y hy, Matrix.mul_one]
    have hSQ : ∀ y ∈ whitneyHalf, (Sm y).transpose * (1 - Q y) = 0 := by
      intro y hy
      have : (Sm y).transpose * Q y = (G y * Rm y) * (Sm y).transpose := by
        simp only [Q, G, Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.mul_one, this, hGR y hy, Matrix.one_mul, sub_self]
    have hQS : ∀ y ∈ whitneyHalf, Q y * Sm y = Sm y := by
      intro y hy
      have : Q y * Sm y = Sm y * (Rm y * G y) := by simp only [Q, G, Matrix.mul_assoc]
      rw [this, hRG y hy, Matrix.mul_one]
    have hPc : ContinuousOn P whitneyHalf := by
      rw [continuousOn_clm_apply]
      intro v
      simp only [hPapp]
      rw [continuousOn_iff_continuous_domRestrict] at hSc ⊢
      have hSmc : Continuous fun y : whitneyHalf => Sm y :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp ((continuous_apply j).comp hSc)
      have hGc : Continuous fun y : whitneyHalf => G y :=
        hSmc.matrix_transpose.matrix_mul hSmc
      have hRc : Continuous fun y : whitneyHalf => Rm y :=
        (hGc.matrix_det.inv₀ fun y => hdet y y.2).smul hGc.matrix_adjugate
      have hQc : Continuous fun y : whitneyHalf => Q y :=
        (hSmc.matrix_mul hRc).matrix_mul hSmc.matrix_transpose
      exact (continuous_const.sub hQc).matrix_mulVec continuous_const
    have hPidem : ∀ y ∈ whitneyHalf, (P y).comp (P y) = P y := by
      intro y hy
      ext1 v
      rw [ContinuousLinearMap.comp_apply, hPapp, hPapp, Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ y hy, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    have hSinj : ∀ y ∈ whitneyHalf, Function.Injective (Matrix.toLin' (Sm y)) := by
      intro y hy
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      rw [Matrix.toLin'_apply, hSmv] at hc
      exact funext (Fintype.linearIndependent_iff.1 (hSi y hy) c hc)
    have hPrank : ∀ y ∈ whitneyHalf,
        Module.finrank ℝ (LinearMap.range (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) = m - s := by
      intro y hy
      have hker : LinearMap.ker (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =
          LinearMap.range (Matrix.toLin' (Sm y)) := by
        ext v
        rw [LinearMap.mem_ker, LinearMap.mem_range]
        change P y v = 0 ↔ _
        rw [hPapp]
        constructor
        · intro hv
          refine ⟨Matrix.mulVec (Rm y * (Sm y).transpose) v, ?_⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
          exact hv.symm
        · rintro ⟨c, rfl⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
            hQS y hy, sub_self, Matrix.zero_mulVec]
      have h := LinearMap.finrank_range_add_finrank_ker
        (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
      rw [hker, LinearMap.finrank_range_of_inj (hSinj y hy), Module.finrank_fin_fun,
        Module.finrank_fin_fun] at h
      omega
    obtain ⟨F, hFc, hF⟩ := exists_frame_of_projections hHcpt hHconv P hPc hPidem hPrank
    have hFo : ∀ y ∈ whitneyHalf, ∀ j, Matrix.mulVec (Sm y).transpose (F y j) = 0 := by
      intro y hy j
      obtain ⟨u, hu⟩ := LinearMap.mem_range.1 ((hF y hy).2 j)
      rw [← hu]
      change Matrix.mulVec (Sm y).transpose (P y u) = 0
      rw [hPapp, Matrix.mulVec_mulVec, hSQ y hy, Matrix.zero_mulVec]
    refine ⟨F, hFc, fun y hy => ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hsum : Matrix.mulVec (Sm y) (fun i => g (Fin.castAdd (m - s) i)) +
        ∑ j, g (Fin.natAdd s j) • F y j = 0 := by
      rw [hSmv]; exact hg
    have h1 := congrArg (fun w => Matrix.mulVec (Sm y).transpose w) hsum
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero] at h1
    have h2 : Matrix.mulVec (Sm y).transpose (∑ j, g (Fin.natAdd s j) • F y j) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mulVec_smul, hFo y hy j, smul_zero]
    rw [h2, add_zero, Matrix.mulVec_mulVec] at h1
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet y hy) h1
    rw [ha0, Matrix.mulVec_zero, zero_add] at hsum
    have hb0 := Fintype.linearIndependent_iff.1 (hF y hy).1 _ hsum
    intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · exact congrFun ha0 i
    · exact hb0 j
  have coeff : ∀ (r : ℕ) (s : Set (Fin 2 → ℝ)) (Bs : (Fin 2 → ℝ) → Fin r → (Fin m → ℝ)),
      ContinuousOn Bs s → (∀ y ∈ s, LinearIndependent ℝ (Bs y)) → r = m →
      ∀ v : (Fin 2 → ℝ) → (Fin m → ℝ), ContinuousOn v s →
      ∃ c : (Fin 2 → ℝ) → Fin r → ℝ, ContinuousOn c s ∧ ∀ y ∈ s, ∑ a, c y a • Bs y a = v y := by
    intro r s Bs hBc hBi hr v hv
    have hTB : ∀ w : (Fin 2 → ℝ) → (Fin m → ℝ), ContinuousOn w s →
        ContinuousOn (fun y => (⟨(0 : Fin m → ℝ), w y⟩ :
          TangentBundle 𝓘(ℝ, Fin m → ℝ) (Fin m → ℝ))) s := by
      intro w hw
      have h2 : ContinuousOn (fun y => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin m → ℝ)).symm
          ((0 : Fin m → ℝ), w y)) s :=
        (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp_continuousOn
          (continuousOn_const.prodMk hw)
      exact h2.congr fun y _ => rfl
    obtain ⟨c, hc, hcs⟩ := exists_continuousOn_frameCoeff (I := 𝓘(ℝ, Fin m → ℝ))
      (ψ := fun _ => (0 : Fin m → ℝ)) continuousOn_const
      (fun k => hTB _ ((continuousOn_pi.1 hBc) k)) hBi (hTB v hv)
      (fun y hy => by
        rw [(hBi y hy).span_eq_top_of_card_eq_finrank' (by simp [hr])]
        trivial)
    exact ⟨c, hc, hcs⟩
  let hmap : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun y => WithLp.toLp 2 ![y 0, 2 * y 1 - Real.sqrt (1 - y 0 ^ 2)]
  let gmap : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
    fun z => ![z 0, (z 1 + Real.sqrt (1 - z 0 ^ 2)) / 2]
  have hhc : Continuous hmap := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using continuous_apply 0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (continuous_const.mul (continuous_apply 1)).sub
        (continuous_const.sub ((continuous_apply 0).pow 2)).sqrt
  have hgc : Continuous gmap := by
    have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa [gmap] using h0
    · simp only [gmap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (h1.add (continuous_const.sub (h0.pow 2)).sqrt).div_const 2
  have hgh : ∀ y, gmap (hmap y) = y := by
    intro y
    funext i
    fin_cases i
    · simp [gmap, hmap]
    · simp [gmap, hmap]
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
    intro z
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hhball : ∀ y ∈ whitneyHalf, hmap y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y 0 ^ 2 by nlinarith [sq_nonneg (y 1)])
    have hle : y 1 ≤ Real.sqrt (1 - y 0 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hs0 := Real.sqrt_nonneg (1 - y 0 ^ 2)
    rw [mem_closedBall_zero_iff, hnorm, Real.sqrt_le_one]
    simp only [hmap, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hhsph : ∀ y ∈ whitneyBdry, hmap y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y 0 ^ 2 by nlinarith [sq_nonneg (y 1)])
    rw [mem_sphere_zero_iff_norm, hnorm, Real.sqrt_eq_one]
    simp only [hmap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h3 with h3 | h3
    · have h3' : y 1 = 0 := h3
      rw [h3']; nlinarith
    · have h3' : y 0 ^ 2 + y 1 ^ 2 = 1 := h3
      have he : Real.sqrt (1 - y 0 ^ 2) = y 1 := by
        rw [show 1 - y 0 ^ 2 = y 1 ^ 2 by linarith, Real.sqrt_sq h2]
      rw [he]; nlinarith
  have hgB : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, gmap z ∈ whitneyBdry := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, hnorm, Real.sqrt_eq_one] at hz
    have he : Real.sqrt (1 - z 0 ^ 2) = |z 1| := by
      rw [show 1 - z 0 ^ 2 = z 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    simp only [whitneyBdry, whitneyHalf, gmap, mem_inter_iff, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, he]
    rcases le_total 0 (z 1) with h | h
    · rw [abs_of_nonneg h]
      refine ⟨⟨by nlinarith, by linarith⟩, Or.inr (by nlinarith)⟩
    · rw [abs_of_nonpos h]
      refine ⟨⟨by nlinarith, by linarith⟩, Or.inl (by ring)⟩
  obtain ⟨E1, hE1c, hE1i⟩ := triv 2 T hT hTi
  have main : ∀ (k : ℕ) (ι : Fin k → Fin (m - 2)), Function.Injective ι → k + 2 ≤ m - 2 →
      ∀ (R : Set (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ)), R ⊆ whitneyBdry →
      ContinuousOn ρ whitneyHalf → MapsTo ρ whitneyHalf R → (∀ y ∈ R, ρ y = y) →
      ∃ Fr : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ), ContinuousOn Fr whitneyHalf ∧
        (∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (T y) (Fr y))) ∧
        (∀ y ∈ whitneyBdry, ∀ i, Fr y (ι i) = Fb y (ι i)) ∧ ∀ y ∈ R, Fr y = Fb y := by
    intro k ι hι hk R ρ hRB hρc hρm hρid
    have stepA : ∃ Fr1 : (Fin 2 → ℝ) → Fin k → (Fin m → ℝ), ContinuousOn Fr1 whitneyHalf ∧
        (∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (T y) (Fr1 y))) ∧
        ∀ y ∈ whitneyBdry, ∀ i, Fr1 y i = Fb y (ι i) := by
      let B1 : (Fin 2 → ℝ) → Fin (2 + (m - 2)) → (Fin m → ℝ) := fun y => Fin.append (T y) (E1 y)
      have hB1c : ContinuousOn B1 whitneyHalf := by
        refine continuousOn_pi.2 fun x => ?_
        refine Fin.addCases (fun a => ?_) (fun i => ?_) x
        · simp only [B1, Fin.append_left]
          exact continuousOn_pi.1 hT a
        · simp only [B1, Fin.append_right]
          exact continuousOn_pi.1 hE1c i
      have hc : ∀ i : Fin k, ∃ c : (Fin 2 → ℝ) → Fin (2 + (m - 2)) → ℝ,
          ContinuousOn c whitneyBdry ∧ ∀ y ∈ whitneyBdry, ∑ a, c y a • B1 y a = Fb y (ι i) :=
        fun i => coeff _ whitneyBdry B1 (hB1c.mono hBH) (fun y hy => hE1i y (hBH hy)) (by omega)
          (fun y => Fb y (ι i)) (continuousOn_pi.1 hFb (ι i))
      choose c hcc hce using hc
      let Φ1 : (Fin 2 → ℝ) → (Fin (2 + (m - 2)) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        fun y => Fintype.linearCombination ℝ (B1 y)
      have hΦ1e : ∀ w a, Φ1 w (Pi.single a 1) = B1 w a := by
        intro w a
        simp [Φ1]
      have hΦ1ker : ∀ w ∈ whitneyHalf, LinearMap.ker (Φ1 w) = ⊥ := fun w hw =>
        LinearMap.ker_eq_bot.2
          (linearIndependent_iff_injective_fintypeLinearCombination.1 (hE1i w hw))
      have hsingle : ∀ (a : Fin 2) (b : Fin (m - 2)),
          (Pi.single (Fin.castAdd (m - 2) a) (1 : ℝ) : Fin (2 + (m - 2)) → ℝ)
            (Fin.natAdd 2 b) = 0 := by
        intro a b
        refine Pi.single_eq_of_ne ?_ _
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      let nrm : Fin k → (Fin 2 → ℝ) → Fin (m - 2) → ℝ := fun i y b => c i y (Fin.natAdd 2 b)
      have hnrmc : ∀ i, ContinuousOn (nrm i) whitneyBdry := fun i =>
        continuousOn_pi.2 fun b => continuousOn_pi.1 (hcc i) (Fin.natAdd 2 b)
      have hnrmi : ∀ y ∈ whitneyBdry, LinearIndependent ℝ (fun i => nrm i y) := by
        intro y hy
        let e : Fin (2 + k) → Fin (2 + (m - 2)) :=
          Fin.append (Fin.castAdd (m - 2)) (fun i => Fin.natAdd 2 (ι i))
        have he : Function.Injective e := by
          intro x x' hxx
          induction x using Fin.addCases with
          | left a =>
            induction x' using Fin.addCases with
            | left a' =>
              simp only [e, Fin.append_left] at hxx
              rw [Fin.castAdd_injective _ _ hxx]
            | right i' =>
              simp only [e, Fin.append_left, Fin.append_right] at hxx
              have := congrArg Fin.val hxx
              simp at this
              omega
          | right i =>
            induction x' using Fin.addCases with
            | left a' =>
              simp only [e, Fin.append_left, Fin.append_right] at hxx
              have := congrArg Fin.val hxx
              simp at this
              omega
            | right i' =>
              simp only [e, Fin.append_right] at hxx
              rw [hι (Fin.natAdd_injective _ _ hxx)]
        have hind2 : LinearIndependent ℝ (Fin.append (T y) (Fb y) ∘ e) := (hFbi y hy).comp e he
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hw : ∀ b, ∑ i, g i * c i y (Fin.natAdd 2 b) = 0 := by
          intro b
          have := congrFun hg b
          simpa [nrm, Finset.sum_apply] using this
        have hΦw : ∑ a, (∑ i, g i * c i y a) • B1 y a = ∑ i, g i • Fb y (ι i) := by
          simp_rw [Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.smul_sum, hce i y hy]
        have hΦw2 : ∑ a, (∑ i, g i * c i y a) • B1 y a =
            ∑ a : Fin 2, (∑ i, g i * c i y (Fin.castAdd (m - 2) a)) • T y a := by
          rw [Fin.sum_univ_add]
          simp only [hw, zero_smul, Finset.sum_const_zero, add_zero, B1, Fin.append_left]
        have h0 := Fintype.linearIndependent_iff.1 hind2
          (Fin.append (fun a => -(∑ i, g i * c i y (Fin.castAdd (m - 2) a))) g) (by
            rw [Fin.sum_univ_add]
            simp only [Function.comp_apply, e, Fin.append_left, Fin.append_right, neg_smul,
              Finset.sum_neg_distrib]
            rw [← hΦw2, hΦw]
            abel)
        intro i
        simpa using h0 (Fin.natAdd 2 i)
      let Fl : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin (m - 2)) :=
        fun z i => WithLp.toLp 2 (nrm i (gmap z))
      have hFlc : ContinuousOn Fl (Metric.sphere 0 1) := by
        refine continuousOn_pi.2 fun i => ?_
        exact (PiLp.continuous_toLp 2 _).comp_continuousOn
          ((hnrmc i).comp hgc.continuousOn hgB)
      have hFli : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          LinearIndependent ℝ (Fl z) := by
        intro z hz
        exact (hnrmi (gmap z) (hgB z hz)).map'
          (WithLp.linearEquiv 2 ℝ (Fin (m - 2) → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
      obtain ⟨Gx, hGxc, hGxi, hGxe⟩ := exists_frame_extension hk Fl hFlc hFli
      let W1 : (Fin 2 → ℝ) → Fin k → Fin (m - 2) → ℝ := fun y i => WithLp.ofLp (Gx (hmap y) i)
      have hW1c : ∀ i b, ContinuousOn (fun y => W1 y i b) whitneyHalf := by
        intro i b
        exact ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
          ((continuousOn_pi.1 hGxc i).comp hhc.continuousOn hhball)
      have hW1i : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (W1 y) := by
        intro y hy
        exact (hGxi (hmap y) (hhball y hy)).map'
          (WithLp.linearEquiv 2 ℝ (Fin (m - 2) → ℝ)).toLinearMap (LinearEquiv.ker _)
      have hW1B : ∀ y ∈ whitneyBdry, ∀ i, W1 y i = nrm i y := by
        intro y hy i
        simp only [W1]
        rw [hGxe _ (hhsph y hy)]
        simp only [Fl, hgh]
      let τ0 : (Fin 2 → ℝ) → Fin k → Fin 2 → ℝ := fun y i a => c i y (Fin.castAdd (m - 2) a)
      have hτ0c : ContinuousOn τ0 whitneyBdry :=
        continuousOn_pi.2 fun i => continuousOn_pi.2 fun a =>
          continuousOn_pi.1 (hcc i) (Fin.castAdd (m - 2) a)
      obtain ⟨τg, hτg⟩ := ContinuousMap.exists_restrict_eq hBcl
        ⟨whitneyBdry.domRestrict τ0, hτ0c.domRestrict⟩
      have hτe : ∀ y ∈ whitneyBdry, τg y = τ0 y := by
        intro y hy
        have := congrArg (fun f => f ⟨y, hy⟩) hτg
        exact this
      refine ⟨fun y i => Φ1 y (Fin.append (τg y i) (W1 y i)), ?_, ?_, ?_⟩
      · refine continuousOn_pi.2 fun i => ?_
        simp only [Φ1, Fintype.linearCombination_apply]
        refine continuousOn_finsetSum _ fun x _ => ?_
        have hx : ContinuousOn (fun y => Fin.append (τg y i) (W1 y i) x) whitneyHalf := by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · simp only [Fin.append_left]
            exact ((continuous_apply a).comp ((continuous_apply i).comp τg.continuous)).continuousOn
          · simp only [Fin.append_right]
            exact hW1c i b
        exact hx.smul (continuousOn_pi.1 hB1c x)
      · intro y hy
        let γ : Fin (2 + k) → (Fin (2 + (m - 2)) → ℝ) :=
          Fin.append (fun a => Pi.single (Fin.castAdd (m - 2) a) 1)
            (fun i => Fin.append (τg y i) (W1 y i))
        have hγ : LinearIndependent ℝ γ := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hev : ∀ p, ∑ x, g x * γ x p = 0 := by
            intro p
            have := congrFun hg p
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
            exact this
          have hnat : ∀ i, g (Fin.natAdd 2 i) = 0 := by
            have hW : ∑ i, g (Fin.natAdd 2 i) • W1 y i = 0 := by
              funext b
              have := hev (Fin.natAdd 2 b)
              rw [Fin.sum_univ_add] at this
              simp only [γ, Fin.append_left, Fin.append_right, hsingle, mul_zero,
                Finset.sum_const_zero, zero_add] at this
              simpa [Finset.sum_apply] using this
            exact Fintype.linearIndependent_iff.1 (hW1i y hy) _ hW
          have hcast : ∀ a, g (Fin.castAdd k a) = 0 := by
            intro a
            have := hev (Fin.castAdd (m - 2) a)
            rw [Fin.sum_univ_add] at this
            simp only [γ, Fin.append_left, Fin.append_right, hnat, zero_mul,
              Finset.sum_const_zero, add_zero] at this
            rw [Finset.sum_eq_single a] at this
            · simpa using this
            · intro b _ hb
              rw [Pi.single_eq_of_ne, mul_zero]
              intro h
              exact hb (Fin.castAdd_injective _ _ h).symm
            · simp
          intro x
          exact Fin.addCases (fun a => hcast a) (fun i => hnat i) x
        have hy_eq : Fin.append (T y) (fun i => Φ1 y (Fin.append (τg y i) (W1 y i))) =
            Φ1 y ∘ γ := by
          funext x
          refine Fin.addCases (fun a => ?_) (fun i => ?_) x
          · simp only [Function.comp_apply, γ, Fin.append_left, hΦ1e, B1]
          · simp only [Function.comp_apply, γ, Fin.append_right]
        rw [hy_eq]
        exact hγ.map' _ (hΦ1ker y hy)
      · intro y hy i
        change Φ1 y (Fin.append (τg y i) (W1 y i)) = Fb y (ι i)
        rw [hτe y hy, hW1B y hy i]
        have : Fin.append (τ0 y i) (nrm i y) = c i y := Fin.append_castAdd_natAdd
        rw [this]
        simp only [Φ1, Fintype.linearCombination_apply]
        exact hce i y hy
    obtain ⟨Fr1, hFr1c, hFr1i, hFr1B⟩ := stepA
    let S2 : (Fin 2 → ℝ) → Fin (2 + k) → (Fin m → ℝ) := fun y => Fin.append (T y) (Fr1 y)
    have hS2c : ContinuousOn S2 whitneyHalf := by
      refine continuousOn_pi.2 fun x => ?_
      refine Fin.addCases (fun a => ?_) (fun i => ?_) x
      · simp only [S2, Fin.append_left]
        exact continuousOn_pi.1 hT a
      · simp only [S2, Fin.append_right]
        exact continuousOn_pi.1 hFr1c i
    obtain ⟨E2, hE2c, hE2i⟩ := triv (2 + k) S2 hS2c hFr1i
    let B2 : (Fin 2 → ℝ) → Fin ((2 + k) + (m - (2 + k))) → (Fin m → ℝ) :=
      fun y => Fin.append (S2 y) (E2 y)
    have hB2c : ContinuousOn B2 whitneyHalf := by
      refine continuousOn_pi.2 fun x => ?_
      refine Fin.addCases (fun a => ?_) (fun i => ?_) x
      · simp only [B2, Fin.append_left]
        exact continuousOn_pi.1 hS2c a
      · simp only [B2, Fin.append_right]
        exact continuousOn_pi.1 hE2c i
    have hα : ∀ j : Fin (m - 2), ∃ c : (Fin 2 → ℝ) → Fin ((2 + k) + (m - (2 + k))) → ℝ,
        ContinuousOn c R ∧ ∀ y ∈ R, ∑ a, c y a • B2 y a = Fb y j := fun j =>
      coeff _ R B2 (hB2c.mono (hRB.trans hBH)) (fun y hy => hE2i y (hBH (hRB hy))) (by omega)
        (fun y => Fb y j) ((continuousOn_pi.1 hFb j).mono hRB)
    choose α hαc hαe using hα
    let β : (Fin 2 → ℝ) → Fin (m - 2) → Fin ((2 + k) + (m - (2 + k))) → ℝ := fun y j =>
      if h : ∃ i, ι i = j then Pi.single (Fin.castAdd (m - (2 + k)) (Fin.natAdd 2 h.choose)) 1
      else α j (ρ y)
    let Φ : (Fin 2 → ℝ) → (Fin ((2 + k) + (m - (2 + k))) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      fun y => Fintype.linearCombination ℝ (B2 y)
    have hΦe : ∀ w a, Φ w (Pi.single a 1) = B2 w a := by
      intro w a
      simp [Φ]
    have hΦker : ∀ w ∈ whitneyHalf, LinearMap.ker (Φ w) = ⊥ := fun w hw =>
      LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 (hE2i w hw))
    have hβblock : ∀ y i, β y (ι i) = Pi.single (Fin.castAdd (m - (2 + k)) (Fin.natAdd 2 i)) 1 := by
      intro y i
      have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
      simp only [β, h, ↓reduceDIte]
      rw [hι h.choose_spec]
    have hΦblock : ∀ y ∈ whitneyBdry, ∀ i, Φ y (β y (ι i)) = Fb y (ι i) := by
      intro y hy i
      rw [hβblock, hΦe]
      simp only [B2, S2, Fin.append_left, Fin.append_right]
      exact hFr1B y hy i
    have hΦrest : ∀ y ∈ R, ∀ w, ∀ j, (¬ ∃ i, ι i = j) → ρ w = y → Φ y (β w j) = Fb y j := by
      intro y hy w j h hw
      simp only [β, h, ↓reduceDIte, hw]
      simp only [Φ, Fintype.linearCombination_apply]
      exact hαe j y hy
    have hβc : ∀ j a, ContinuousOn (fun y => β y j a) whitneyHalf := by
      intro j a
      by_cases h : ∃ i, ι i = j
      · simp only [β, h, ↓reduceDIte]
        exact continuousOn_const
      · simp only [β, h, ↓reduceDIte]
        exact (continuousOn_pi.1 (hαc j) a).comp hρc hρm
    refine ⟨fun y j => Φ y (β y j), ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun j => ?_
      simp only [Φ, Fintype.linearCombination_apply]
      exact continuousOn_finsetSum _ fun a _ => (hβc j a).smul (continuousOn_pi.1 hB2c a)
    · intro y hy
      have hz : ρ y ∈ R := hρm hy
      have hzB : ρ y ∈ whitneyBdry := hRB hz
      let γ : Fin (2 + (m - 2)) → (Fin ((2 + k) + (m - (2 + k))) → ℝ) :=
        Fin.append (fun a => Pi.single (Fin.castAdd (m - (2 + k)) (Fin.castAdd k a)) 1) (β y)
      have hz_eq : Φ (ρ y) ∘ γ = Fin.append (T (ρ y)) (Fb (ρ y)) := by
        funext x
        refine Fin.addCases (fun a => ?_) (fun j => ?_) x
        · simp only [Function.comp_apply, γ, Fin.append_left, hΦe, B2, S2]
        · simp only [Function.comp_apply, γ, Fin.append_right]
          by_cases h : ∃ i, ι i = j
          · obtain ⟨i, rfl⟩ := h
            rw [hβblock, ← hβblock (ρ y) i]
            exact hΦblock _ hzB i
          · exact hΦrest _ hz y j h rfl
      have hγ : LinearIndependent ℝ γ :=
        LinearIndependent.of_comp (Φ (ρ y)) (by rw [hz_eq]; exact hFbi _ hzB)
      have hy_eq : Fin.append (T y) (fun j => Φ y (β y j)) = Φ y ∘ γ := by
        funext x
        refine Fin.addCases (fun a => ?_) (fun j => ?_) x
        · simp only [Function.comp_apply, γ, Fin.append_left, hΦe, B2, S2]
        · simp only [Function.comp_apply, γ, Fin.append_right]
      rw [hy_eq]
      exact hγ.map' _ (hΦker y hy)
    · intro y hy i
      exact hΦblock y hy i
    · intro y hy
      funext j
      by_cases h : ∃ i, ι i = j
      · obtain ⟨i, rfl⟩ := h
        exact hΦblock y (hRB hy) i
      · exact hΦrest y hy y j h (hρid y hy)
  rcases hext with h3 | h3
  · let ι : Fin (ℓ - 1) → Fin (m - 2) := fun i => ⟨i, by have := i.isLt; omega⟩
    have hι : Function.Injective ι := by
      intro a b hab
      exact Fin.ext (by simpa [ι] using congrArg Fin.val hab)
    let R : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
    let ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![y 0, Real.sqrt (1 - y 0 ^ 2)]
    have hRB : R ⊆ whitneyBdry := fun y hy => ⟨hy.1, Or.inr hy.2⟩
    have hρc : ContinuousOn ρ whitneyHalf := by
      refine Continuous.continuousOn ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · simpa [ρ] using continuous_apply 0
      · simp only [ρ]
        exact (continuous_const.sub ((continuous_apply 0).pow 2)).sqrt
    have hρm : MapsTo ρ whitneyHalf R := by
      intro y hy
      have h1 : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1)]
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y 0 ^ 2 by linarith)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [ρ, hs]
      · simp [ρ, Real.sqrt_nonneg]
      · simp [ρ, hs]
    have hρid : ∀ y ∈ R, ρ y = y := by
      intro y hy
      have h2 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
      have h1 : 1 - y 0 ^ 2 = y 1 ^ 2 := by linarith
      funext i
      fin_cases i
      · simp [ρ]
      · simp [ρ, h1, Real.sqrt_sq hy.1.2]
    obtain ⟨Fr, hFrc, hFri, hFrB, hFrR⟩ :=
      main (ℓ - 1) ι hι (by omega) R ρ hRB hρc hρm hρid
    refine ⟨Fr, hFrc, hFri, ?_, ?_⟩
    · intro y hy hy1 j hj
      have := hFrB y ⟨hy, Or.inl hy1⟩ ⟨j, by omega⟩
      simpa [ι] using this
    · intro y hy hy1 j _
      rw [hFrR y ⟨hy, hy1⟩]
  · let ι : Fin (m - ℓ - 1) → Fin (m - 2) := fun i => ⟨i + (ℓ - 1), by have := i.isLt; omega⟩
    have hι : Function.Injective ι := by
      intro a b hab
      exact Fin.ext (by have := congrArg Fin.val hab; simp [ι] at this; omega)
    let R : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 1 = 0}
    let ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![y 0, 0]
    have hRB : R ⊆ whitneyBdry := fun y hy => ⟨hy.1, Or.inl hy.2⟩
    have hρc : ContinuousOn ρ whitneyHalf := by
      refine Continuous.continuousOn ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · simpa [ρ] using continuous_apply 0
      · simp only [ρ]
        exact continuous_const
    have hρm : MapsTo ρ whitneyHalf R := by
      intro y hy
      have h1 : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1)]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [ρ] using h1
      · simp [ρ]
      · simp [ρ]
    have hρid : ∀ y ∈ R, ρ y = y := by
      intro y hy
      funext i
      fin_cases i
      · simp [ρ]
      · simp [ρ, show y 1 = 0 from hy.2]
    obtain ⟨Fr, hFrc, hFri, hFrB, hFrR⟩ :=
      main (m - ℓ - 1) ι hι (by omega) R ρ hRB hρc hρm hρid
    refine ⟨Fr, hFrc, hFri, ?_, ?_⟩
    · intro y hy hy1 j _
      rw [hFrR y ⟨hy, hy1⟩]
    · intro y hy hy1 j hj
      have := hFrB y ⟨hy, Or.inr hy1⟩ ⟨(j : ℕ) - (ℓ - 1), by have := j.isLt; omega⟩
      have hj' : ι ⟨(j : ℕ) - (ℓ - 1), by have := j.isLt; omega⟩ = j := by
        ext; simp [ι]; omega
      rwa [hj'] at this

def whitneyAngle (y : Fin 2 → ℝ) : ℝ :=
  Real.pi / 2 - 2 * Real.arctan (y 0 / (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1))

theorem whitneyAngle_spec :
    ContDiffOn ℝ ∞ whitneyAngle {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∧
    (∀ y : Fin 2 → ℝ, whitneyAngle ![-y 0, y 1] = Real.pi - whitneyAngle y) ∧
    (∀ y : Fin 2 → ℝ, 0 < y 0 → whitneyAngle y = Real.arctan (y 1 / y 0)) ∧
    (∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      whitneyAngle y ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2) ∧
      y 0 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.cos (whitneyAngle y) ∧
      y 1 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.sin (whitneyAngle y)) ∧
    InjOn (fun y : Fin 2 → ℝ => ![whitneyAngle y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)])
      {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∧
    ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ =>
        ![whitneyAngle y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y) ∧
      fderiv ℝ whitneyAngle y y = 0 ∧
      fderiv ℝ whitneyAngle y (Pi.single 1 1) = y 0 / (y 0 ^ 2 + y 1 ^ 2) := by
  have hΩr : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      0 < y 0 ^ 2 + y 1 ^ 2 := by
    intro y hy
    by_contra hle
    push Not at hle
    have h0 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 0 := Real.sqrt_eq_zero'.mpr hle
    have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [h0, h1] at hy
    norm_num at hy
  have hsq : ∀ y : Fin 2 → ℝ, Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y =>
    Real.sq_sqrt (by positivity)
  have hCDA : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      ContDiffAt ℝ ∞ whitneyAngle y := by
    intro y hy
    have h0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ (fun _ => ℝ) 0
    have h1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ (fun _ => ℝ) 1
    have hs : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y :=
      ((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt (hΩr y hy).ne'
    have hq : ContDiffAt ℝ ∞
        (fun y : Fin 2 → ℝ => y 0 / (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1)) y :=
      h0.contDiffAt.div (hs.add h1.contDiffAt) hy.ne'
    exact contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp y hq))
  have hpolar : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      whitneyAngle y ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2) ∧
      y 0 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.cos (whitneyAngle y) ∧
      y 1 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.sin (whitneyAngle y) := by
    intro y hy
    have hr2 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := hsq y
    have hrpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_pos.mpr (hΩr y hy)
    set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr_def
    set q := y 0 / (r + y 1) with hq_def
    have hθ : whitneyAngle y = Real.pi / 2 - 2 * Real.arctan q := rfl
    have hs1 : 0 < Real.sqrt (1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
    have hkey : (r + y 1) ^ 2 + y 0 ^ 2 = 2 * r * (r + y 1) := by nlinarith
    have h1q : 1 + q ^ 2 = 2 * r / (r + y 1) := by
      rw [hq_def, div_pow]
      field_simp
      linarith [hkey]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hθ]; linarith [Real.arctan_lt_pi_div_two q]
    · rw [hθ]; linarith [Real.neg_pi_div_two_lt_arctan q]
    · rw [hθ, Real.cos_pi_div_two_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have : 2 * (q / Real.sqrt (1 + q ^ 2)) * (1 / Real.sqrt (1 + q ^ 2)) = 2 * q / (1 + q ^ 2) := by
        field_simp
        rw [hs2]
      rw [this, h1q, hq_def]
      field_simp
    · rw [hθ, Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_arctan, div_pow, hs2, h1q]
      field_simp
      ring
  have hΩopen : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hθd : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ whitneyAngle y := fun y hy =>
    (hCDA y hy).differentiableAt (by simp)
  have hrd : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y := by
    intro y hy
    have h0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ (fun _ => ℝ) 0
    have h1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ (fun _ => ℝ) 1
    exact (((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt (hΩr y hy).ne').differentiableAt
      (by simp)
  refine ⟨fun y hy => (hCDA y hy).contDiffWithinAt, ?_, ?_, hpolar, ?_, ?_⟩
  · intro y
    simp only [whitneyAngle, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_sq, neg_div, Real.arctan_neg]
    ring
  · intro y hy0
    have hr2 := hsq y
    have hr0 : 0 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_nonneg _
    have hy : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg (sub_nonneg.2 hle) hr0]
    obtain ⟨⟨hlo, _⟩, hc, hs⟩ := hpolar y hy
    have hrpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_pos.mpr (hΩr y hy)
    have hcos : 0 < Real.cos (whitneyAngle y) := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hrpos.le (neg_nonneg.2 hle)]
    have hhi : whitneyAngle y < Real.pi / 2 := by
      by_contra hle
      push Not at hle
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hpolar y hy |>.1.2])
      linarith
    have htan : y 1 / y 0 = Real.tan (whitneyAngle y) := by
      rw [Real.tan_eq_sin_div_cos]
      set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr_def
      set θ := whitneyAngle y with hθ_def
      rw [hc, hs]
      field_simp
    rw [htan, Real.arctan_tan hlo hhi]
  · intro y hy y' hy' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨_, hc, hs⟩ := hpolar y hy
    obtain ⟨_, hc', hs'⟩ := hpolar y' hy'
    funext i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [hc, hc', h0, h1]
    · simp only [Fin.mk_one]
      rw [hs, hs', h0, h1]
  · intro y hy
    refine ⟨?_, ?_, ?_⟩
    · let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y' =>
        ![whitneyAngle y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]
      let L : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p =>
        ![p 1 * Real.cos (p 0), p 1 * Real.sin (p 0)]
      have hFd : DifferentiableAt ℝ F y := by
        rw [differentiableAt_pi]
        intro i
        fin_cases i
        · simpa [F] using hθd y hy
        · simpa [F] using hrd y hy
      have hLd : DifferentiableAt ℝ L (F y) := by
        rw [differentiableAt_pi]
        intro i
        fin_cases i
        · simp only [L, Fin.zero_eta, Matrix.cons_val_zero]
          fun_prop
        · simp only [L, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          fun_prop
      have heq : L ∘ F =ᶠ[𝓝 y] id := by
        filter_upwards [hΩopen.mem_nhds hy] with z hz
        obtain ⟨_, hc, hs⟩ := hpolar z hz
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.comp_apply, id_eq]
          exact hc.symm
        · simp only [Fin.mk_one, Fin.isValue, Function.comp_apply, id_eq]
          exact hs.symm
      have hcomp : (fderiv ℝ L (F y)).comp (fderiv ℝ F y) = ContinuousLinearMap.id ℝ _ := by
        rw [← fderiv_comp y hLd hFd, heq.fderiv_eq, fderiv_id]
      intro v w hvw
      have := congrArg (fderiv ℝ L (F y)) hvw
      have hv := congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => T v) hcomp
      have hw := congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => T w) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
      rw [← hv, ← hw]
      exact this
    · have hhom : ∀ t : ℝ, 0 < t → whitneyAngle (t • y) = whitneyAngle y := by
        intro t ht
        simp only [whitneyAngle, Pi.smul_apply, smul_eq_mul]
        have h1 : (t * y 0) ^ 2 + (t * y 1) ^ 2 = t ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by ring
        rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le,
          show t * Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + t * y 1 =
            t * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1) by ring, mul_div_mul_left _ _ ht.ne']
      have hθF : HasFDerivAt whitneyAngle (fderiv ℝ whitneyAngle y) ((fun t : ℝ => t • y) 1) := by
        simpa using (hθd y hy).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
      have h1 := hθF.comp_hasDerivAt (1 : ℝ) hline
      have h2 : HasDerivAt (whitneyAngle ∘ fun t : ℝ => t • y) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (whitneyAngle y)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds one_pos] with t ht
        exact hhom t ht
      exact h1.unique h2
    · have hr2 := hsq y
      have hrpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_pos.mpr (hΩr y hy)
      have hθF : HasFDerivAt whitneyAngle (fderiv ℝ whitneyAngle y)
          ((fun t : ℝ => y + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0) := by
        simpa using (hθd y hy).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => y + t • (Pi.single 1 1 : Fin 2 → ℝ))
          (Pi.single 1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1 : Fin 2 → ℝ)).const_add y
      have h1 := hθF.comp_hasDerivAt (0 : ℝ) hline
      have hfun : (whitneyAngle ∘ fun t : ℝ => y + t • (Pi.single 1 1 : Fin 2 → ℝ)) =
          fun t : ℝ => Real.pi / 2 - 2 * Real.arctan
            (y 0 / (Real.sqrt (y 0 ^ 2 + (y 1 + t) ^ 2) + (y 1 + t))) := by
        funext t
        simp [whitneyAngle]
      rw [hfun] at h1
      have hs : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 1)
      have hp : HasDerivAt (fun t : ℝ => y 0 ^ 2 + (y 1 + t) ^ 2) (2 * y 1) 0 := by
        simpa using (hs.pow 2).const_add (y 0 ^ 2)
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (y 0 ^ 2 + (y 1 + t) ^ 2))
          (2 * y 1 / (2 * Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) 0 := by
        simpa using hp.sqrt (by simpa using (hΩr y hy).ne')
      have hden : HasDerivAt (fun t : ℝ => Real.sqrt (y 0 ^ 2 + (y 1 + t) ^ 2) + (y 1 + t))
          (2 * y 1 / (2 * Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) + 1) 0 := hsqrt.add hs
      have hq := (hasDerivAt_const (0 : ℝ) (y 0)).div hden (by simpa using hy.ne')
      have h2 := ((hq.arctan).const_mul 2).const_sub (Real.pi / 2)
      have h3 := h1.unique h2
      rw [h3]
      simp only [Pi.div_apply, add_zero, zero_mul, zero_sub]
      set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr_def
      have hD : 0 < r + y 1 := hy
      have hkey : (r + y 1) ^ 2 + y 0 ^ 2 = 2 * r * (r + y 1) := by nlinarith
      rw [← hr2]
      field_simp
      rw [hkey]
      ring

theorem polarCorner_estimates (y : Fin 2 → ℝ) (h0 : |y 0 + 1| < 1 / 4) (h1 : |y 1| < 1 / 4) :
    |-Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - y 0| ≤ y 1 ^ 2 ∧
    |(Real.pi - whitneyAngle y) - y 1| ≤ 2 * |y 1| * (|y 0 + 1| + |y 1|) ∧
    0 ≤ (Real.pi - whitneyAngle y) * y 1 ∧ (Real.pi - whitneyAngle y = 0 ↔ y 1 = 0) ∧
    ‖fderiv ℝ (fun y' : Fin 2 → ℝ =>
        ![-Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2), Real.pi - whitneyAngle y']) y -
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 4 * (|y 0 + 1| + |y 1|) := by
  obtain ⟨-, hrefl, hpos, -⟩ := whitneyAngle_spec
  have hθ : ∀ x : Fin 2 → ℝ, x 0 < 0 →
      Real.pi - whitneyAngle x = Real.arctan (x 1 * (-x 0)⁻¹) := by
    intro x hx
    have h := hpos ![-x 0, x 1] (by simp; linarith)
    rw [hrefl x] at h
    rw [h]
    simp [div_eq_mul_inv]
  have ha : y 0 < -3 / 4 := by
    have := (abs_lt.1 h0).2; linarith
  have ha' : -5 / 4 < y 0 := by
    have := (abs_lt.1 h0).1; linarith
  have hb : |y 1| < 1 / 4 := h1
  set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr
  have hq : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
  have hr2 : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt hq
  clear_value r
  have hr_ge : -y 0 ≤ r := by
    rw [hr]; exact (Real.le_sqrt (by linarith) hq).2 (by rw [neg_sq]; linarith [sq_nonneg (y 1)])
  have hr_le : r ≤ -y 0 + |y 1| := by
    rw [hr, Real.sqrt_le_left (by linarith [abs_nonneg (y 1)])]
    have e : (-y 0 + |y 1|) ^ 2 - (y 0 ^ 2 + y 1 ^ 2) = 2 * (-y 0 * |y 1|) := by
      rw [← sq_abs (y 1)]; ring
    have := mul_nonneg (show (0 : ℝ) ≤ -y 0 by linarith) (abs_nonneg (y 1))
    linarith
  have hr34 : 3 / 4 < r := by linarith
  have hb2 : y 1 ^ 2 ≤ |y 1| / 4 := by
    rw [← sq_abs, sq]
    have := mul_le_mul_of_nonneg_left h1.le (abs_nonneg (y 1))
    linarith
  have hne0 : y 0 ≠ 0 := by linarith
  set u := y 1 * (-y 0)⁻¹ with hu
  have hθy : Real.pi - whitneyAngle y = Real.arctan u := hθ y (by linarith)
  clear_value u
  have hna : 0 < -y 0 := by linarith
  have hu_abs : |u| ≤ 4 / 3 * |y 1| := by
    rw [hu, abs_mul, abs_inv, abs_of_pos hna]
    rw [← div_eq_mul_inv, div_le_iff₀ hna]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 / 3 * -y 0 by linarith) (abs_nonneg (y 1))
    linarith
  have hat : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |Real.arctan t - t| ≤ t ^ 2 := by
    intro t ht0 ht1
    set x := Real.arctan t with hx
    have hx0 : 0 ≤ x := Real.arctan_nonneg.2 ht0
    have hxpi : x < Real.pi / 2 := Real.arctan_lt_pi_div_two t
    have htan : Real.tan x = t := Real.tan_arctan t
    have hle : x ≤ t := htan ▸ Real.le_tan hx0 hxpi
    have hcos : 0 < Real.cos x := Real.cos_arctan_pos t
    have hsin : Real.sin x = t * Real.cos x := by
      rw [← htan, Real.tan_eq_sin_div_cos]; field_simp
    have h1 : Real.sin x ≤ x := Real.sin_le hx0
    have h2 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have h3 : t * (1 - x ^ 2 / 2) ≤ x := by
      have := mul_le_mul_of_nonneg_left h2 ht0
      linarith
    rw [abs_le]
    constructor
    · have k1 := mul_le_mul hle hle hx0 ht0
      have k2 : t * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) ht1
      rw [sq] at k2 ⊢
      linarith
    · linarith [sq_nonneg t]
  have hat' : |Real.arctan u - u| ≤ u ^ 2 := by
    have hu1 : |u| ≤ 1 := by linarith
    rcases le_total 0 u with hu0 | hu0
    · exact hat u hu0 (by rw [abs_of_nonneg hu0] at hu1; exact hu1)
    · have := hat (-u) (by linarith) (by rw [abs_of_nonpos hu0] at hu1; exact hu1)
      rw [Real.arctan_neg, neg_sq] at this
      rwa [show -Real.arctan u - -u = -(Real.arctan u - u) by ring, abs_neg] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum : 0 ≤ r + y 0 := by linarith
    have hprod : (r + y 0) * (r - y 0) = y 1 ^ 2 := by linear_combination hr2
    rw [abs_of_nonpos (by linarith)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ r - y 0 by linarith) hsum
    linarith
  · rw [hθy]
    have hub : |u - y 1| ≤ 4 / 3 * |y 1| * |y 0 + 1| := by
      have : u - y 1 = y 1 * (y 0 + 1) * (-y 0)⁻¹ := by
        rw [hu]; field_simp; ring
      rw [this, abs_mul, abs_mul, abs_inv, abs_of_pos hna, ← div_eq_mul_inv,
        div_le_iff₀ hna]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 / 3 * -y 0 by linarith)
        (mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 0 + 1)))
      linarith
    have hu2 : u ^ 2 ≤ 16 / 9 * y 1 ^ 2 := by
      rw [← sq_abs u, ← sq_abs (y 1)]
      exact (pow_le_pow_left₀ (abs_nonneg u) hu_abs 2).trans_eq (by ring)
    calc |Real.arctan u - y 1| = |(Real.arctan u - u) + (u - y 1)| := by ring_nf
      _ ≤ |Real.arctan u - u| + |u - y 1| := abs_add_le _ _
      _ ≤ 2 * |y 1| * (|y 0 + 1| + |y 1|) := by
        rw [← sq_abs (y 1)] at hu2
        have := mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 0 + 1))
        have := sq_nonneg |y 1|
        linarith
  · rw [hθy]
    rcases le_total 0 (y 1) with hb0 | hb0
    · have : 0 ≤ u := by rw [hu]; exact mul_nonneg hb0 (inv_nonneg.2 hna.le)
      exact mul_nonneg (Real.arctan_nonneg.2 this) hb0
    · have : u ≤ 0 := by rw [hu]; exact mul_nonpos_of_nonpos_of_nonneg hb0 (inv_nonneg.2 hna.le)
      exact mul_nonneg_of_nonpos_of_nonpos (Real.arctan_le_zero.2 this) hb0
  · rw [hθy, Real.arctan_eq_zero_iff, hu, mul_eq_zero]
    simp [hne0]
  · have hne' : -y 0 ≠ 0 := by linarith
    have hrpos : 0 < r := by linarith
    have hq0 : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hrpos.ne'
    obtain ⟨D0, hD0, hD0v⟩ : ∃ D : (Fin 2 → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun x : Fin 2 → ℝ => -Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) D y ∧
        ∀ v, D v = -(y 0 * v 0 + y 1 * v 1) / r := by
      have e0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
        hasFDerivAt_apply (0 : Fin 2) y
      have e1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y :=
        hasFDerivAt_apply (1 : Fin 2) y
      have e2 := (e0.pow 2).add (e1.pow 2)
      have e3 := (e2.sqrt hq0).neg
      refine ⟨_, e3, fun v => ?_⟩
      simp [← hr]
      field_simp
    obtain ⟨D1, hD1, hD1v⟩ : ∃ D : (Fin 2 → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun x : Fin 2 → ℝ => Real.pi - whitneyAngle x) D y ∧
        ∀ v, D v = (y 1 * v 0 - y 0 * v 1) / r ^ 2 := by
      have e0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
        hasFDerivAt_apply (0 : Fin 2) y
      have e1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y :=
        hasFDerivAt_apply (1 : Fin 2) y
      have e2 := (hasDerivAt_inv hne').comp_hasFDerivAt y e0.neg
      have e3 := (e1.mul e2).arctan
      refine ⟨_, e3.congr_of_eventuallyEq ?_, fun v => ?_⟩
      · have hopen : IsOpen {x : Fin 2 → ℝ | x 0 < 0} :=
          isOpen_lt (continuous_apply 0) continuous_const
        filter_upwards [hopen.mem_nhds (show y 0 < 0 by linarith)] with x hx
        rw [hθ x hx]
        rfl
      · simp only [Fin.isValue, Pi.mul_apply, Function.comp_apply, Pi.neg_apply, inv_neg,
          mul_neg, even_two, Even.neg_pow, one_div, smul_neg, neg_smul, neg_neg,
          smul_add, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, neg_apply]
        rw [hr2]
        field_simp
        ring
    have hF : HasFDerivAt (fun y' : Fin 2 → ℝ =>
        ![-Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2), Real.pi - whitneyAngle y'])
        (ContinuousLinearMap.pi ![D0, D1]) y := by
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      fin_cases i
      · simpa using hD0
      · simpa using hD1
    have hFd := hF.fderiv
    rw [hFd]
    have hS : 0 ≤ |y 0 + 1| + |y 1| := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hN : 0 ≤ ‖v‖ := norm_nonneg v
    have hv0 : |v 0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 1
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simp only [sub_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Real.norm_eq_abs]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, hD0v]
      have hc : |-y 0 - r| ≤ |y 1| := by
        rw [abs_le]; constructor <;> linarith
      rw [show -(y 0 * v 0 + y 1 * v 1) / r - v 0 = ((-y 0 - r) * v 0 - y 1 * v 1) / r by
        field_simp; ring, abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
      calc |(-y 0 - r) * v 0 - y 1 * v 1| ≤ |(-y 0 - r) * v 0| + |y 1 * v 1| := abs_sub _ _
        _ = |-y 0 - r| * |v 0| + |y 1| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ |y 1| * ‖v‖ + |y 1| * ‖v‖ := by
          gcongr
        _ ≤ 4 * (|y 0 + 1| + |y 1|) * ‖v‖ * r := by
          have k1 : |y 1| * ‖v‖ ≤ (|y 0 + 1| + |y 1|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (y 0 + 1)]) hN
          have k0 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ := mul_nonneg hS hN
          have k2 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ * (r - 3 / 4) :=
            mul_nonneg (mul_nonneg hS hN) (by linarith)
          linarith
    · simp only [sub_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Real.norm_eq_abs]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hD1v]
      have hr2pos : 0 < r ^ 2 := by positivity
      have hc : |-y 0 - r ^ 2| ≤ 5 / 4 * |y 0 + 1| + |y 1| / 4 := by
        rw [hr2, show -y 0 - (y 0 ^ 2 + y 1 ^ 2) = (-y 0) * (y 0 + 1) - y 1 ^ 2 by ring]
        calc |(-y 0) * (y 0 + 1) - y 1 ^ 2| ≤ |(-y 0) * (y 0 + 1)| + |y 1 ^ 2| := abs_sub _ _
          _ = (-y 0) * |y 0 + 1| + y 1 ^ 2 := by
            rw [abs_mul, abs_of_pos hna, abs_of_nonneg (sq_nonneg (y 1))]
          _ ≤ 5 / 4 * |y 0 + 1| + |y 1| / 4 := by
            have := mul_le_mul_of_nonneg_right (show -y 0 ≤ 5 / 4 by linarith)
              (abs_nonneg (y 0 + 1))
            linarith
      rw [show (y 1 * v 0 - y 0 * v 1) / r ^ 2 - v 1 = (y 1 * v 0 + (-y 0 - r ^ 2) * v 1) / r ^ 2 by
        field_simp; ring, abs_div, abs_of_pos hr2pos, div_le_iff₀ hr2pos]
      calc |y 1 * v 0 + (-y 0 - r ^ 2) * v 1| ≤ |y 1 * v 0| + |(-y 0 - r ^ 2) * v 1| :=
            abs_add_le _ _
        _ = |y 1| * |v 0| + |-y 0 - r ^ 2| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ |y 1| * ‖v‖ + (5 / 4 * |y 0 + 1| + |y 1| / 4) * ‖v‖ := by
          gcongr
        _ ≤ 4 * (|y 0 + 1| + |y 1|) * ‖v‖ * r ^ 2 := by
          have hr2b : 9 / 16 ≤ r ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hr34.le 2
            norm_num at this ⊢; linarith
          have k1 : |y 1| * ‖v‖ ≤ (|y 0 + 1| + |y 1|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (y 0 + 1)]) hN
          have k1' : |y 0 + 1| * ‖v‖ ≤ (|y 0 + 1| + |y 1|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (y 1)]) hN
          have k0 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ := mul_nonneg hS hN
          have k2 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ * (r ^ 2 - 9 / 16) :=
            mul_nonneg (mul_nonneg hS hN) (by linarith)
          linarith

theorem exists_cornerInterp :
    ∃ r₀ ρ₀ : ℝ, 0 < r₀ ∧ 2 * r₀ < ρ₀ ∧ ρ₀ ≤ 1 / 32 ∧ ∃ g : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiffOn ℝ ∞ g {y | -1 - r₀ < y 0 ∧ y 0 < 0 ∧ |y 1| < r₀} ∧
      (∀ y : Fin 2 → ℝ, -1 + 2 * ρ₀ ≤ y 0 → g y = y) ∧
      (∀ y : Fin 2 → ℝ, y 0 < -1 + ρ₀ →
        g y = ![-Real.sqrt (y 0 ^ 2 + y 1 ^ 2), Real.pi - whitneyAngle y]) ∧
      (∀ t : ℝ, t < 0 → g ![t, 0] = ![t, 0]) ∧
      ∀ y : Fin 2 → ℝ, -1 - r₀ < y 0 → y 0 < 0 → |y 1| < r₀ →
        |g y 0 - y 0| ≤ |y 1| ∧ |g y 1| ≤ 2 * |y 1| ∧ (g y 1 = 0 ↔ y 1 = 0) ∧
        ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 1 / 2 := by
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = 1 / 64 := ⟨_, rfl⟩
  have hρpos : 0 < ρ₀ := by rw [hρ₀]; norm_num
  have hstC : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hstC.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by norm_num))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = ρ₀ / (4 * (C + 1)) := ⟨_, rfl⟩
  have hrpos : 0 < r₀ := by rw [hr₀]; positivity
  have hr_eq : r₀ * (4 * (C + 1)) = ρ₀ := by rw [hr₀]; field_simp
  have h2r : 2 * r₀ < ρ₀ := by nlinarith
  have hrρ : r₀ ≤ ρ₀ := by nlinarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ → ℝ,
      lam = fun s => Real.smoothTransition ((2 * ρ₀ - s) / ρ₀) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      P = fun y => ![-Real.sqrt (y 0 ^ 2 + y 1 ^ 2), Real.pi - whitneyAngle y] := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      g = fun y => y + lam (y 0 + 1) • (P y - y) := ⟨_, rfl⟩
  have hP0 : ∀ y, P y 0 = -Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := fun y => by simp [hP]
  have hP1 : ∀ y, P y 1 = Real.pi - whitneyAngle y := fun y => by simp [hP]
  have hg0 : ∀ y, g y 0 = y 0 + lam (y 0 + 1) * (P y 0 - y 0) := fun y => by simp [hg]
  have hg1 : ∀ y, g y 1 = y 1 + lam (y 0 + 1) * (P y 1 - y 1) := fun y => by simp [hg]
  have hlam_zero : ∀ s, 2 * ρ₀ ≤ s → lam s = 0 := by
    intro s hs
    rw [hlam]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hρpos.le)
  have hlam_one : ∀ s, s ≤ ρ₀ → lam s = 1 := by
    intro s hs
    rw [hlam]
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hρpos]
    linarith
  have hlam01 : ∀ s, 0 ≤ lam s ∧ lam s ≤ 1 := fun s => by
    rw [hlam]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlamS : ContDiff ℝ ∞ lam := by
    rw [hlam]
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  have hlamD : ∀ s, HasDerivAt lam
      (deriv Real.smoothTransition ((2 * ρ₀ - s) / ρ₀) * (-1 / ρ₀)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => (2 * ρ₀ - x) / ρ₀) (-1 / ρ₀) s :=
      ((hasDerivAt_id' s).const_sub (2 * ρ₀)).div_const ρ₀
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((2 * ρ₀ - s) / ρ₀)) ((2 * ρ₀ - s) / ρ₀) :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
    rw [hlam]
    exact h2.comp s h1
  have hΩ : ∀ y : Fin 2 → ℝ, y 0 < 0 → 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := by
    intro y hy
    have h1 : |y 1| < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [neg_abs_le (y 1)]
  have hΩopen : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hWsmooth := (whitneyAngle_spec).1
  have hOpenNeg : IsOpen {y : Fin 2 → ℝ | y 0 < 0} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have hPsmooth : ContDiffOn ℝ ∞ P {y | y 0 < 0} := by
    intro y hy
    have hy' : y 0 < 0 := hy
    apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_pi, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [show (fun x => P x 0) = fun x => -Real.sqrt (x 0 ^ 2 + x 1 ^ 2) from funext hP0]
      refine ContDiffAt.neg (ContDiffAt.sqrt (by fun_prop) ?_)
      have : 0 < y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_nonneg (y 1)]
      exact this.ne'
    · rw [show (fun x => P x 1) = fun x => Real.pi - whitneyAngle x from funext hP1]
      exact contDiffAt_const.sub (hWsmooth.contDiffAt (hΩopen.mem_nhds (hΩ y hy')))
  have hgS : ContDiffOn ℝ ∞ g {y : Fin 2 → ℝ | y 0 < 0} := by
    rw [hg]
    exact contDiffOn_id.add
      (((hlamS.comp (by fun_prop : ContDiff ℝ ∞ fun y : Fin 2 → ℝ => y 0 + 1)).contDiffOn).smul
        (hPsmooth.sub contDiffOn_id))
  have hg_id : ∀ y : Fin 2 → ℝ, -1 + 2 * ρ₀ ≤ y 0 → g y = y := by
    intro y hy
    rw [hg]
    simp only [hlam_zero (y 0 + 1) (by linarith), zero_smul, add_zero]
  refine ⟨r₀, ρ₀, hrpos, h2r, by rw [hρ₀]; norm_num, g, ?_, hg_id, ?_, ?_, ?_⟩
  · exact hgS.mono fun y hy => hy.2.1
  · intro y hy
    rw [hg, hP]
    simp only [hlam_one (y 0 + 1) (by linarith), one_smul, add_sub_cancel]
  · intro t ht
    have hPt : P ![t, 0] = ![t, 0] := by
      rw [hP]
      ext i
      fin_cases i
      · simp [Real.sqrt_sq_eq_abs, abs_of_neg ht]
      · simp only [whitneyAngle]
        simp [Real.sqrt_sq_eq_abs, abs_of_neg ht, div_neg, div_self ht.ne, Real.arctan_neg,
          Real.arctan_one]
        ring
    rw [hg]
    simp [hPt]
  · intro y hy0 hy0' hy1
    by_cases hA : y 0 + 1 < 3 * ρ₀
    · have hb0 : |y 0 + 1| < 1 / 4 := by
        rw [abs_lt]; constructor <;> [linarith; (rw [hρ₀] at hA; linarith)]
      have hρ4 : 3 * ρ₀ + r₀ ≤ 1 / 16 := by rw [hρ₀] at hrρ ⊢; linarith
      have hb1 : |y 1| < 1 / 4 := by linarith
      have hs : |y 0 + 1| + |y 1| ≤ 3 * ρ₀ + r₀ := by
        have : |y 0 + 1| < 3 * ρ₀ := by rw [abs_lt]; constructor <;> linarith
        linarith
      obtain ⟨E1, E2, -, -, E5⟩ := polarCorner_estimates y hb0 hb1
      rw [← hP0, ← hP1] at *
      rw [← hP] at E5
      have hy1le : y 1 ^ 2 ≤ |y 1| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (y 1)]
      have hE2' : |P y 1 - y 1| ≤ |y 1| / 8 := by
        refine E2.trans ?_
        nlinarith [abs_nonneg (y 1)]
      obtain ⟨hl0, hl1⟩ := hlam01 (y 0 + 1)
      have hd0 : |g y 0 - y 0| ≤ |y 1| := by
        rw [hg0, add_sub_cancel_left, abs_mul, abs_of_nonneg hl0]
        nlinarith [abs_nonneg (P y 0 - y 0)]
      have hd1 : |g y 1 - y 1| ≤ |y 1| / 8 := by
        rw [hg1, add_sub_cancel_left, abs_mul, abs_of_nonneg hl0]
        nlinarith [abs_nonneg (P y 1 - y 1)]
      refine ⟨hd0, ?_, ?_, ?_⟩
      · have := abs_sub_abs_le_abs_sub (g y 1) (y 1)
        linarith [abs_nonneg (y 1)]
      · constructor
        · intro h0
          rw [h0] at hd1
          by_contra hne
          have := abs_pos.2 hne
          rw [zero_sub, abs_neg] at hd1
          linarith
        · intro h0
          rw [h0, abs_zero, sub_zero] at hd1
          exact abs_nonpos_iff.1 (by linarith)
      · have hyneg : y 0 < 0 := hy0'
        have hPd : HasFDerivAt P (fderiv ℝ P y) y :=
          ((hPsmooth.contDiffAt (hOpenNeg.mem_nhds hyneg)).differentiableAt
            (by simp)).hasFDerivAt
        set L : ℝ := deriv Real.smoothTransition ((2 * ρ₀ - (y 0 + 1)) / ρ₀) * (-1 / ρ₀) with hL
        have hc : HasFDerivAt (fun z : Fin 2 → ℝ => lam (z 0 + 1))
            (L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
          (hlamD (y 0 + 1)).comp_hasFDerivAt y ((hasFDerivAt_apply 0 y).add_const 1)
        have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ (Fin 2 → ℝ) +
            (lam (y 0 + 1) • (fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) +
              (L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
                (P y - y))) y := by
          have := (hasFDerivAt_id y).add (hc.smul (hPd.sub (hasFDerivAt_id y)))
          convert this using 1
          · rw [hg]
            rfl
          · rfl
        rw [hgd.fderiv, add_sub_cancel_left]
        have hproj : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            simpa using norm_le_pi_norm x 0
        have harg : (2 * ρ₀ - (y 0 + 1)) / ρ₀ ∈ Icc (-1 : ℝ) 3 := by
          constructor
          · rw [le_div_iff₀ hρpos]; linarith
          · rw [div_le_iff₀ hρpos]; linarith
        have hLb : |L| ≤ C / ρ₀ := by
          rw [hL, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hρpos]
          have := hC _ harg
          rw [Real.norm_eq_abs] at this
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right this hρpos.le
        have hv : ‖P y - y‖ ≤ |y 1| := by
          rw [pi_norm_le_iff_of_nonneg (abs_nonneg _), Fin.forall_fin_two]
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          exact ⟨by linarith, by linarith [abs_nonneg (y 1)]⟩
        have hDP : ‖fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 1 / 4 := by
          rw [hρ₀] at hs hrρ
          linarith
        have hCr : C / ρ₀ * r₀ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hρpos, ← hr_eq]
          nlinarith
        calc ‖lam (y 0 + 1) • (fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) +
              (L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
                (P y - y)‖
            ≤ ‖lam (y 0 + 1) • (fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ))‖ +
              ‖(L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
                (P y - y)‖ := norm_add_le _ _
          _ = |lam (y 0 + 1)| * ‖fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ +
              |L| * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0‖ *
                ‖P y - y‖ := by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
              Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * (1 / 4) + C / ρ₀ * 1 * r₀ := by
            rw [abs_of_nonneg hl0]
            gcongr
            exact hv.trans hy1.le
          _ ≤ 1 / 2 := by linarith
    · replace hA := not_lt.1 hA
      have hgy : g y = y := hg_id y (by linarith)
      refine ⟨by rw [hgy, sub_self, abs_zero]; exact abs_nonneg _,
        by rw [hgy]; linarith [abs_nonneg (y 1)], by rw [hgy], ?_⟩
      have hev : g =ᶠ[𝓝 y] id := by
        have hopen : IsOpen {z : Fin 2 → ℝ | -1 + 2 * ρ₀ < z 0} :=
          isOpen_lt continuous_const (continuous_apply 0)
        filter_upwards [hopen.mem_nhds (show -1 + 2 * ρ₀ < y 0 by linarith)] with z hz
        exact hg_id z hz.le
      rw [hev.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num

theorem exists_diameterReparam :
    ∃ r₀ ρ₀ : ℝ, 0 < r₀ ∧ 2 * r₀ < ρ₀ ∧ ρ₀ < 1 / 2 ∧ ∃ σ τ : (Fin 2 → ℝ) → ℝ,
      ContDiffOn ℝ ∞ σ {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} ∧
      ContDiffOn ℝ ∞ τ {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ → (τ y = 0 ↔ y 1 = 0)) ∧
      (∀ t : ℝ, |t| < 1 + r₀ → σ ![t, 0] = t) ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ →
        |σ y - y 0| ≤ |y 1| ∧ |τ y| ≤ 2 * |y 1|) ∧
      InjOn (fun y => ![σ y, τ y]) {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ →
        Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ => ![σ y', τ y']) y)) ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ → y 0 < -1 + ρ₀ →
        σ y = -Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ∧ τ y = Real.pi - whitneyAngle y) ∧
      ∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ → 1 - ρ₀ < y 0 →
        σ y = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ∧ τ y = whitneyAngle y := by
  obtain ⟨r₀, ρ₀, hr₀, hrρ, hρ, g, hg, hgid, hgpol, hgaxis, hgest⟩ := exists_cornerInterp
  obtain ⟨Rl, hRl⟩ : ∃ Rl : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), ∀ y, Rl y = ![-y 0, y 1] :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun y => ![-y 0, y 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }, fun y => rfl⟩
  have hRl0 : ∀ y, Rl y 0 = -y 0 := fun y => by simp [hRl]
  have hRl1 : ∀ y, Rl y 1 = y 1 := fun y => by simp [hRl]
  have hRR : ∀ y, Rl (Rl y) = y := fun y => by ext i; fin_cases i <;> simp [hRl]
  have hRnorm : ‖Rl‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hRl0, norm_neg]
      exact norm_le_pi_norm v 0
    · simp only [Fin.mk_one, Fin.isValue, hRl1]
      exact norm_le_pi_norm v 1
  obtain ⟨Gm, hGdef⟩ : ∃ Gm : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ y, Gm y = if y 0 ≤ 0 then g y else Rl (g (Rl y)) := ⟨_, fun y => rfl⟩
  set S : Set (Fin 2 → ℝ) := {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} with hS
  set Ω : Set (Fin 2 → ℝ) := {y | -1 - r₀ < y 0 ∧ y 0 < 0 ∧ |y 1| < r₀} with hΩ
  have hΩo : IsOpen Ω := by
    refine (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt (continuous_apply 1).abs continuous_const))
  have hSo : IsOpen S :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)
  have hSc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx0 := abs_lt.1 hx.1
    have hx1 := abs_lt.1 hx.2
    have hy0 := abs_lt.1 hy.1
    have hy1 := abs_lt.1 hy.2
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
  have hgAt : ∀ y ∈ Ω, ContDiffAt ℝ ∞ g y := fun y hy => hg.contDiffAt (hΩo.mem_nhds hy)
  have hGneg : ∀ y, y 0 ≤ 0 → Gm y = g y := fun y hy => by simp [hGdef, hy]
  have hGpos : ∀ y, 0 < y 0 → Gm y = Rl (g (Rl y)) := fun y hy => by simp [hGdef, not_le.2 hy]
  have hGid : ∀ z : Fin 2 → ℝ, |z 0| ≤ 1 - 2 * ρ₀ → Gm z = z := by
    intro z hz
    by_cases h : z 0 ≤ 0
    · rw [hGneg z h]
      exact hgid z (by linarith [neg_abs_le (z 0)])
    · rw [hGpos z (not_le.1 h), hgid (Rl z) (by rw [hRl0]; linarith [le_abs_self (z 0)]), hRR]
  have hmemΩ : ∀ y ∈ S, y 0 < 0 → y ∈ Ω := fun y hy h =>
    ⟨by linarith [neg_abs_le (y 0), hy.1], h, hy.2⟩
  have hmemΩ' : ∀ y ∈ S, 0 < y 0 → Rl y ∈ Ω := fun y hy h =>
    ⟨by rw [hRl0]; linarith [le_abs_self (y 0), hy.1], by rw [hRl0]; linarith,
      by rw [hRl1]; exact hy.2⟩
  have hloc : ∀ y ∈ S, ContDiffAt ℝ ∞ Gm y ∧
      ‖fderiv ℝ Gm y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 1 / 2 := by
    intro y hy
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · have hyΩ : y ∈ Ω := hmemΩ y hy h
      have hev : Gm =ᶠ[𝓝 y] g := by
        filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds h] with z hz
        exact hGneg z (le_of_lt hz)
      refine ⟨(hgAt y hyΩ).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      exact (hgest y hyΩ.1 hyΩ.2.1 hyΩ.2.2).2.2.2
    · have hev : Gm =ᶠ[𝓝 y] id := by
        filter_upwards [(isOpen_lt (continuous_apply 0).abs continuous_const).mem_nhds
          (show |y 0| < 1 - 2 * ρ₀ by rw [h, abs_zero]; linarith)] with z hz
        exact hGid z (le_of_lt hz)
      refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num
    · have hyΩ : Rl y ∈ Ω := hmemΩ' y hy h
      have hev : Gm =ᶠ[𝓝 y] fun z => Rl (g (Rl z)) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h] with z hz
        exact hGpos z hz
      have hcd : ContDiffAt ℝ ∞ (fun z => Rl (g (Rl z))) y :=
        Rl.contDiff.contDiffAt.comp y ((hgAt _ hyΩ).comp y Rl.contDiff.contDiffAt)
      refine ⟨hcd.congr_of_eventuallyEq hev, ?_⟩
      have hgd : DifferentiableAt ℝ g (Rl y) := (hgAt _ hyΩ).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun z => Rl (g (Rl z)))
          (Rl.comp ((fderiv ℝ g (Rl y)).comp Rl)) y :=
        Rl.hasFDerivAt.comp y (hgd.hasFDerivAt.comp y Rl.hasFDerivAt)
      rw [hev.fderiv_eq, hfd.fderiv]
      have hb := (hgest (Rl y) hyΩ.1 hyΩ.2.1 hyΩ.2.2).2.2.2
      set A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        fderiv ℝ g (Rl y) - ContinuousLinearMap.id ℝ (Fin 2 → ℝ) with hA
      have heq : Rl.comp ((fderiv ℝ g (Rl y)).comp Rl) - ContinuousLinearMap.id ℝ (Fin 2 → ℝ) =
          Rl.comp (A.comp Rl) := by
        ext1 v
        rw [hA]
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_sub, hRR]
      rw [heq]
      have h1 := ContinuousLinearMap.opNorm_comp_le Rl (A.comp Rl)
      have h2 := ContinuousLinearMap.opNorm_comp_le A Rl
      have hA0 := norm_nonneg A
      have hR0 := norm_nonneg Rl
      have h3 : ‖A‖ * ‖Rl‖ ≤ 1 / 2 := by nlinarith
      have h4 : ‖Rl‖ * (‖A‖ * ‖Rl‖) ≤ 1 / 2 := by nlinarith [mul_nonneg hA0 hR0]
      have h5 := mul_le_mul_of_nonneg_left h2 hR0
      linarith
  have hbd : ∀ y ∈ S, |Gm y 0 - y 0| ≤ |y 1| ∧ |Gm y 1| ≤ 2 * |y 1| ∧
      (Gm y 1 = 0 ↔ y 1 = 0) := by
    intro y hy
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · have hyΩ : y ∈ Ω := hmemΩ y hy h
      rw [hGneg y h.le]
      exact (hgest y hyΩ.1 hyΩ.2.1 hyΩ.2.2).imp id (fun h' => h'.imp id (fun h'' => h''.1))
    · rw [hGid y (by rw [h, abs_zero]; linarith)]
      refine ⟨by simp, by linarith [abs_nonneg (y 1)], Iff.rfl⟩
    · have hyΩ : Rl y ∈ Ω := hmemΩ' y hy h
      obtain ⟨e1, e2, e3, -⟩ := hgest (Rl y) hyΩ.1 hyΩ.2.1 hyΩ.2.2
      rw [hGpos y h, hRl0, hRl1]
      rw [hRl0, hRl1] at e1
      rw [hRl1] at e2 e3
      refine ⟨?_, e2, e3⟩
      rw [show -g (Rl y) 0 - y 0 = -(g (Rl y) 0 - -y 0) by ring, abs_neg]
      exact e1
  have hGm : ContDiffOn ℝ ∞ Gm S := fun y hy => (hloc y hy).1.contDiffWithinAt
  have hfun : (fun y' : Fin 2 → ℝ => ![Gm y' 0, Gm y' 1]) = Gm := by
    funext y'
    ext i
    fin_cases i <;> rfl
  refine ⟨r₀, ρ₀, hr₀, hrρ, by linarith, fun y => Gm y 0, fun y => Gm y 1,
    contDiffOn_pi.1 hGm 0, contDiffOn_pi.1 hGm 1,
    fun y h0 h1 => (hbd y ⟨h0, h1⟩).2.2, ?_, fun y h0 h1 => ⟨(hbd y ⟨h0, h1⟩).1,
      (hbd y ⟨h0, h1⟩).2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_trichotomy t 0 with h | h | h
    · change Gm ![t, 0] 0 = t
      rw [hGneg _ (by simp only [Fin.isValue, Matrix.cons_val_zero]; exact h.le), hgaxis t h]
      simp
    · change Gm ![t, 0] 0 = t
      rw [hGid _ (by simp [h]; linarith)]
      simp
    · change Gm ![t, 0] 0 = t
      have hR : Rl ![t, 0] = ![-t, 0] := by simp [hRl]
      rw [hGpos _ (by simp only [Fin.isValue, Matrix.cons_val_zero]; exact h), hR, hgaxis (-t) (by linarith)]
      simp [hRl]
  · intro x hx y hy hxy
    have hxy' : Gm x = Gm y := by
      have := hxy
      simp only at this
      rw [← congrFun hfun x, ← congrFun hfun y]
      exact this
    have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun w => Gm w - w) z := fun z hz =>
      ((hloc z hz).1.differentiableAt (by simp)).sub differentiableAt_fun_id
    have hbound : ∀ z ∈ S, ‖fderiv ℝ (fun w => Gm w - w) z‖ ≤ 1 / 2 := by
      intro z hz
      rw [fderiv_fun_sub ((hloc z hz).1.differentiableAt (by simp)) differentiableAt_fun_id,
        fderiv_fun_id]
      exact (hloc z hz).2
    have key := hSc.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hx hy
    rw [hxy', show Gm y - y - (Gm y - x) = x - y by abel] at key
    have hn : ‖x - y‖ = 0 := by
      have := norm_nonneg (x - y)
      rw [norm_sub_rev y x] at key
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 hn)
  · intro y h0 h1
    have hy : y ∈ S := ⟨h0, h1⟩
    rw [hfun]
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h2 := (hloc y hy).2
    have h3 : ‖(fderiv ℝ Gm y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v‖ ≤ 1 / 2 * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    rw [sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h3
    have : ‖v‖ = 0 := by linarith [norm_nonneg v]
    exact norm_eq_zero.1 this
  · intro y h0 h1 hc
    have hneg : y 0 ≤ 0 := by linarith
    change Gm y 0 = _ ∧ Gm y 1 = _
    rw [hGneg y hneg, hgpol y hc]
    simp
  · intro y h0 h1 hc
    have hpos : 0 < y 0 := by linarith
    change Gm y 0 = _ ∧ Gm y 1 = _
    have hc' : Rl y 0 < -1 + ρ₀ := by rw [hRl0]; linarith
    rw [hGpos y hpos, hgpol (Rl y) hc', hRl0, hRl1]
    have hw : whitneyAngle (Rl y) = Real.pi - whitneyAngle y := by
      rw [hRl]
      exact whitneyAngle_spec.2.1 y
    rw [hw]
    simp [hRl]

end

end DifferentialGeometry.Topology
