/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Boundary arcs of a Whitney disc

Submersion charts describe the two spheres at their transverse intersections.
Smooth arcs in the spheres join the two corners, avoid the other intersections
and have prescribed linear expressions in the corner charts.
-/

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine negPart_recombine posPart_recombine)

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff _root_.Topology

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_sphere_arc {N : ℕ} (hN : 3 ≤ N) (S : Finset (EuclideanSpace ℝ (Fin N)))
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (hne : z₁ ≠ z₂)
    (h₁S : z₁ ∉ S) (h₂S : z₂ ∉ S) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧ γ (-1) = z₁ ∧
      γ 1 = z₂ ∧ InjOn γ (Icc (-2) 2) ∧ (∀ t, deriv γ t ≠ 0) ∧ ∀ t ∈ Icc (-2 : ℝ) 2, γ t ∉ S := by
  classical
  have hperp : ∀ x y : EuclideanSpace ℝ (Fin N), ∃ u : EuclideanSpace ℝ (Fin N), u ≠ 0 ∧
      inner ℝ x u = 0 ∧ inner ℝ y u = 0 := by
    intro x y
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ {x, y}
    have hK1 : Module.finrank ℝ K ≤ 2 := by
      have h := finrank_span_le_card (R := ℝ) ({x, y} : Set (EuclideanSpace ℝ (Fin N)))
      refine h.trans ?_
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    have hK2 := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hK2
    have hK3 : Kᗮ ≠ ⊥ := by
      intro h
      rw [← Submodule.finrank_eq_zero] at h
      omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK3
    rw [Submodule.mem_orthogonal] at hu
    exact ⟨u, hu0, hu x (Submodule.subset_span (by simp)),
      hu y (Submodule.subset_span (by simp))⟩
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin N), d = (1 / 2 : ℝ) • (z₂ - z₁) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : EuclideanSpace ℝ (Fin N), m = (1 / 2 : ℝ) • (z₁ + z₂) := ⟨_, rfl⟩
  have hdm : inner ℝ d m = 0 := by
    rw [hd, hm, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h₁, h₂,
      real_inner_comm z₁ z₂]
    ring
  have hd0 : d ≠ 0 := by
    rw [hd]
    intro h
    rw [smul_eq_zero] at h
    rcases h with h | h
    · norm_num at h
    · exact hne (sub_eq_zero.mp h).symm
  obtain ⟨u, hu0, hdu, hmu⟩ := hperp d m
  obtain ⟨w, ρ, hw0, hρ, hmρ, hdw, hwu⟩ : ∃ w : EuclideanSpace ℝ (Fin N), ∃ ρ : ℝ, w ≠ 0 ∧
      0 ≤ ρ ∧ m = ρ • w ∧ inner ℝ d w = 0 ∧ inner ℝ w u = 0 := by
    by_cases hm0 : m = 0
    · obtain ⟨v, hv0, hdv, huv⟩ := hperp d u
      exact ⟨v, 0, hv0, le_rfl, by simp [hm0], hdv, by rw [real_inner_comm]; exact huv⟩
    · exact ⟨m, 1, hm0, zero_le_one, by simp, hdm, hmu⟩
  have hwd : inner ℝ w d = 0 := by rw [real_inner_comm]; exact hdw
  have hud : inner ℝ u d = 0 := by rw [real_inner_comm]; exact hdu
  have huw : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hwu
  have hD : 0 < ‖d‖ ^ 2 := by positivity
  have hW : 0 < ‖w‖ ^ 2 := by positivity
  have hU : 0 < ‖u‖ ^ 2 := by positivity
  let a : ℝ → ℝ → EuclideanSpace ℝ (Fin N) := fun θ t =>
    t • d + (ρ + 1 - t ^ 2) • w + ((1 - t ^ 2) * θ) • u
  have hid : ∀ θ t, inner ℝ (a θ t) d = t * ‖d‖ ^ 2 := by
    intro θ t
    simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwd, hud]
    ring
  have hiw : ∀ θ t, inner ℝ (a θ t) w = (ρ + 1 - t ^ 2) * ‖w‖ ^ 2 := by
    intro θ t
    simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hdw, huw]
    ring
  have hiu : ∀ θ t, inner ℝ (a θ t) u = ((1 - t ^ 2) * θ) * ‖u‖ ^ 2 := by
    intro θ t
    simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hdu, hwu]
    ring
  have ha0 : ∀ θ t, a θ t ≠ 0 := by
    intro θ t h
    have e1 := hid θ t
    have e2 := hiw θ t
    rw [h, inner_zero_left] at e1 e2
    have ht : t = 0 := by
      rcases mul_eq_zero.mp e1.symm with h' | h'
      · exact h'
      · exact absurd h' hD.ne'
    subst ht
    nlinarith
  have hkey : ∀ θ θ' t t' μ : ℝ, 0 < μ → a θ t = μ • a θ' t' →
      μ = 1 ∧ t = t' ∧ (1 - t ^ 2) * θ = (1 - t ^ 2) * θ' := by
    intro θ θ' t t' μ hμ h
    have e1 := congrArg (fun x => inner ℝ x d) h
    have e2 := congrArg (fun x => inner ℝ x w) h
    have e3 := congrArg (fun x => inner ℝ x u) h
    simp only [real_inner_smul_left, hid, hiw, hiu] at e1 e2 e3
    have f1 : t = μ * t' := by
      have : (t - μ * t') * ‖d‖ ^ 2 = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hD.ne'
    have f2 : ρ + 1 - t ^ 2 = μ * (ρ + 1 - t' ^ 2) := by
      have : (ρ + 1 - t ^ 2 - μ * (ρ + 1 - t' ^ 2)) * ‖w‖ ^ 2 = 0 := by linear_combination e2
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hW.ne'
    have f3 : (1 - μ) * (ρ + 1 + μ * t' ^ 2) = 0 := by
      rw [f1] at f2
      linear_combination f2
    have hμ1 : μ = 1 := by
      rcases mul_eq_zero.mp f3 with h' | h'
      · linarith
      · nlinarith [sq_nonneg t']
    subst hμ1
    have htt : t = t' := by linarith
    subst htt
    refine ⟨rfl, rfl, ?_⟩
    have : ((1 - t ^ 2) * θ - (1 - t ^ 2) * θ') * ‖u‖ ^ 2 = 0 := by linear_combination e3
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hU.ne'
  have haend : ∀ θ, a θ (-1) = z₁ ∧ a θ 1 = z₂ := by
    intro θ
    have e1 : ρ + 1 - (-1 : ℝ) ^ 2 = ρ := by ring
    have e2 : (1 - (-1 : ℝ) ^ 2) * θ = 0 := by ring
    have e3 : ρ + 1 - (1 : ℝ) ^ 2 = ρ := by ring
    have e4 : (1 - (1 : ℝ) ^ 2) * θ = 0 := by ring
    simp only [a, e1, e2, e3, e4, zero_smul, add_zero, ← hmρ]
    rw [hd, hm]
    constructor <;> module
  have hacd : ∀ θ, ContDiff ℝ ∞ (a θ) := by
    intro θ
    simp only [a]
    fun_prop
  let γ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) := fun θ t => ‖a θ t‖⁻¹ • a θ t
  have hnorm0 : ∀ θ t, ‖a θ t‖ ≠ 0 := fun θ t => norm_ne_zero_iff.mpr (ha0 θ t)
  have hγcd : ∀ θ, ContDiff ℝ ∞ (γ θ) := by
    intro θ
    exact ((ContDiff.norm ℝ (hacd θ) (ha0 θ)).inv (hnorm0 θ)).smul (hacd θ)
  have hγn : ∀ θ t, ‖γ θ t‖ = 1 := by
    intro θ t
    simp only [γ, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hnorm0 θ t)
  have hγend : ∀ θ, γ θ (-1) = z₁ ∧ γ θ 1 = z₂ := by
    intro θ
    refine ⟨?_, ?_⟩
    · simp only [γ, (haend θ).1, h₁, inv_one, one_smul]
    · simp only [γ, (haend θ).2, h₂, inv_one, one_smul]
  have hγeq : ∀ θ θ' t t', γ θ t = γ θ' t' →
      a θ t = (‖a θ t‖ * ‖a θ' t'‖⁻¹) • a θ' t' := by
    intro θ θ' t t' h
    have h' : ‖a θ t‖⁻¹ • a θ t = ‖a θ' t'‖⁻¹ • a θ' t' := h
    rw [mul_smul, ← h', smul_smul, mul_inv_cancel₀ (hnorm0 θ t), one_smul]
  have hμpos : ∀ θ θ' t t', 0 < ‖a θ t‖ * ‖a θ' t'‖⁻¹ := by
    intro θ θ' t t'
    have := norm_pos_iff.mpr (ha0 θ t)
    have := norm_pos_iff.mpr (ha0 θ' t')
    positivity
  have hsub : ∀ s ∈ (S : Set (EuclideanSpace ℝ (Fin N))),
      {θ : ℝ | ∃ t, γ θ t = s}.Subsingleton := by
    intro s hs θ₁ hθ₁ θ₂ hθ₂
    obtain ⟨t₁, ht₁⟩ := hθ₁
    obtain ⟨t₂, ht₂⟩ := hθ₂
    obtain ⟨-, -, hθθ⟩ := hkey θ₁ θ₂ t₁ t₂ _ (hμpos θ₁ θ₂ t₁ t₂)
      (hγeq θ₁ θ₂ t₁ t₂ (ht₁.trans ht₂.symm))
    by_cases h1 : 1 - t₁ ^ 2 = 0
    · exfalso
      have hs' : s ∈ S := Finset.mem_coe.mp hs
      have : t₁ = -1 ∨ t₁ = 1 := by
        have : (t₁ + 1) * (t₁ - 1) = 0 := by linear_combination -h1
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases this with h | h
      · rw [h, (hγend θ₁).1] at ht₁
        exact h₁S (ht₁ ▸ hs')
      · rw [h, (hγend θ₁).2] at ht₁
        exact h₂S (ht₁ ▸ hs')
    · exact mul_left_cancel₀ h1 hθθ
  have hfin : (⋃ s ∈ (S : Set (EuclideanSpace ℝ (Fin N))), {θ : ℝ | ∃ t, γ θ t = s}).Finite :=
    S.finite_toSet.biUnion fun s hs => (hsub s hs).finite
  obtain ⟨θ, hθ⟩ := hfin.exists_notMem
  refine ⟨γ θ, hγcd θ, hγn θ, (hγend θ).1, (hγend θ).2, ?_, ?_, ?_⟩
  · intro s _ t _ h
    exact (hkey θ θ s t _ (hμpos θ θ s t) (hγeq θ θ s t h)).2.1
  · intro t h0
    have hA : HasDerivAt (a θ) ((1 : ℝ) • d + (-(2 * t)) • w + (-(2 * t) * θ) • u) t := by
      have h1 := (hasDerivAt_id t).smul_const d
      have h2 := ((hasDerivAt_pow 2 t).const_sub (ρ + 1)).smul_const w
      have h3 := (((hasDerivAt_pow 2 t).const_sub 1).mul_const θ).smul_const u
      convert (h1.add h2).add h3 using 1
      · funext y
        simp only [a, Pi.add_apply, id]
      · norm_num
    have hr : DifferentiableAt ℝ (fun t => ‖a θ t‖) t :=
      ((ContDiff.norm ℝ (hacd θ) (ha0 θ)).differentiable (by simp)) t
    have hg : DifferentiableAt ℝ (γ θ) t := ((hγcd θ).differentiable (by simp)) t
    have hB := hr.hasDerivAt.smul hg.hasDerivAt
    have hfun : (fun t => ‖a θ t‖) • γ θ = a θ := by
      funext x
      simp only [Pi.smul_apply', γ, smul_smul, mul_inv_cancel₀ (hnorm0 θ x), one_smul]
    rw [hfun, h0, smul_zero, zero_add] at hB
    have hAB := hA.unique hB
    have hAk : (1 : ℝ) • d + (-(2 * t)) • w + (-(2 * t) * θ) • u =
        (deriv (fun t => ‖a θ t‖) t * ‖a θ t‖⁻¹) • a θ t := by
      rw [hAB, mul_smul]
    have e1 := congrArg (fun x => inner ℝ x d) hAk
    have e2 := congrArg (fun x => inner ℝ x w) hAk
    simp only [real_inner_smul_left, hid, hiw, inner_add_left, real_inner_self_eq_norm_sq, hwd,
      hud, huw, hdw] at e1 e2
    set k := deriv (fun t => ‖a θ t‖) t * ‖a θ t‖⁻¹
    have f1 : 1 = k * t := by
      have : (1 - k * t) * ‖d‖ ^ 2 = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hD.ne'
    have f2 : -(2 * t) = k * (ρ + 1 - t ^ 2) := by
      have : (-(2 * t) - k * (ρ + 1 - t ^ 2)) * ‖w‖ ^ 2 = 0 := by linear_combination e2
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hW.ne'
    have : ρ + 1 + t ^ 2 = 0 := by linear_combination (ρ + 1 - t ^ 2) * f1 - t * f2
    nlinarith [sq_nonneg t]
  · intro t _ ht
    apply hθ
    simp only [mem_iUnion]
    exact ⟨γ θ t, ht, t, rfl⟩

namespace GradientLikeStrip

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem leftCoord_submersion (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {q : M} (hq : q ∈ crit) {ε c : ℝ} (hε : 0 < ε) (hrm : 2 * ε < D.rm q hq ^ 2) (hac : a ≤ c)
    (hc : c ≤ f q - ε) (hU : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx) :
    ∃ O : Set M, IsOpen O ∧ D.leftSphere q hq ε c ⊆ O ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) ∞
        (D.leftCoord q hq ε) O ∧
      ∀ z ∈ D.leftSphere q hq ε c, mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0 ∧
        ∀ w : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)), ∃ v : TangentSpace I z,
          mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z v =
            w := by
  classical
  set d := D.chart q hq with hd
  set c₀ : ℝ := f q - ε with hc₀
  have hRpos : 0 < d.R := d.R_pos
  have hrmR : D.rm q hq ≤ d.R := (D.hrm q hq).2
  have hrmpos : 0 < D.rm q hq := D.rm_pos q hq
  have hεR : 2 * ε ≤ d.R ^ 2 := by nlinarith
  have hq0 : q ∈ d.χ '' Metric.ball 0 d.R' := ⟨0, d.zero_mem_ball, d.hχ0⟩
  have hfq : f q ∈ Ioo a b := D.inStrip q hq hq0
  have hc₀b : c₀ ≤ b := by rw [hc₀]; linarith [hfq.2]
  have hcab : c ∈ Icc a b := ⟨hac, by linarith⟩
  have htrans := (flow_level_transport (D := D) hf (c' := c) (c := c₀) hac hc hc₀b hU).1
  have hlevel : ∀ z ∈ D.leftSphere q hq ε c, f z = c := by
    intro z hz
    have h := D.leftSphere_subset_level hf q hq hεR hcab (by
      rw [uIcc_of_ge hc]
      exact hU) hz
    simpa using h
  set O : Set M := D.π c₀ ⁻¹' (d.χ '' Metric.ball 0 d.R') with hO
  have hOopen : IsOpen O := d.isOpen_image_ball.preimage (D.continuous_π hf c₀)
  have hSO : D.leftSphere q hq ε c ⊆ O := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := (D.mem_leftSphere_iff q hq ε c).1 hz
    change D.flow (f z - c₀) z ∈ d.χ '' Metric.ball 0 d.R'
    rw [hlevel z hz]
    exact ⟨y, d.mem_ball_of_le (d.morseNorm_le_R_of_mem_leftModelSphere hεR hy), hyz⟩
  have hsmooth : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k))) ∞
      (D.leftCoord q hq ε) O := by
    have h1 : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ (fun z => d.χ.symm (D.π c₀ z)) O :=
      d.hχsymm.comp (D.contMDiff_π hf c₀).contMDiffOn (fun z hz => hz)
    exact ((ModelField.posPartL d.hk).contMDiff.comp_contMDiffOn h1 :)
  refine ⟨O, hOopen, hSO, hsmooth, fun z hz => ⟨?_, fun w => ?_⟩⟩
  · have hfz := hlevel z hz
    have hunit := D.unit z (by rw [mem_preimage, hfz]; exact hcab)
      (fun p hp => hU z (by rw [hfz]; exact ⟨le_rfl, hc⟩) p hp)
    intro h0
    rw [h0] at hunit
    simp at hunit
  · obtain ⟨ŷ, hŷ, hŷz⟩ := (D.mem_leftSphere_iff q hq ε c).1 hz
    set u : EuclideanSpace ℝ (Fin d.k) := negPart d.hk ŷ with hu
    have hu2 : ‖u‖ ^ 2 = 2 * ε := hŷ.2
    have hŷpos : posPart d.hk ŷ = 0 := hŷ.1
    set lam : ℝ → ℝ := fun s => Real.sqrt (1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε)) with hlam
    have hlam_arg : ∀ s : ℝ, 0 < 1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε) := fun s => by positivity
    set σ : ℝ → (Fin n → ℝ) := fun s => ModelField.recombineL d.hk (lam s • u, s • w) with hσ
    have hσrec : ∀ s, σ s = recombine d.hk (lam s • u) (s • w) := fun s =>
      ModelField.recombineL_apply d.hk _ _
    have hσ0 : σ 0 = ŷ := by
      rw [hσrec]
      have hl0 : lam 0 = 1 := by simp [hlam]
      rw [hl0, one_smul, zero_smul, ← hŷpos, hu]
      exact DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose d.hk ŷ
    have hσc : Continuous σ := by
      have hl : Continuous lam := by
        rw [hlam]; fun_prop
      exact (ModelField.recombineL d.hk).continuous.comp ((hl.smul continuous_const).prodMk
        (continuous_id.smul continuous_const))
    have hσd : DifferentiableAt ℝ σ 0 := by
      have hl : DifferentiableAt ℝ lam 0 :=
        (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => 1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε)) 0).sqrt
          (hlam_arg 0).ne'
      exact (ModelField.recombineL d.hk).differentiableAt.comp 0 ((hl.smul_const u).prodMk
        (differentiableAt_id.smul_const w))
    have hŷR : morseNorm n ŷ < d.R := by
      refine lt_of_pow_lt_pow_left₀ 2 hRpos.le ?_
      rw [d.morseNorm_sq_of_mem_leftModelSphere hŷ]
      nlinarith
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), morseNorm n (σ s) < d.R :=
      hσc.continuousAt.preimage_mem_nhds ((isOpen_morseNorm_lt _).mem_nhds (by
        change morseNorm n (σ 0) < d.R
        rw [hσ0]; exact hŷR))
    have hlevσ : ∀ s, morseNorm n (σ s) < d.R → f (d.χ (σ s)) = c₀ := by
      intro s hs
      rw [d.hnorm _ hs.le,
        DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split, hσrec, posPart_recombine,
        negPart_recombine, norm_smul, norm_smul, mul_pow, mul_pow, hu2]
      have hl2 : ‖lam s‖ ^ 2 = 1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε) := by
        rw [Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (hlam_arg s).le
      have hs2 : ‖s‖ ^ 2 = s ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hl2, hs2, hc₀]
      field_simp
      ring
    set β : ℝ → M := fun s => D.flow (c₀ - c) (d.χ (σ s)) with hβ
    have hβ0 : β 0 = z := by
      change D.flow (c₀ - c) (d.χ (σ 0)) = z
      rw [hσ0, hŷz, flow_flow, show c - (f q - ε) + (c₀ - c) = 0 by rw [hc₀]; ring, flow_zero]
    have hfβ : ∀ᶠ s in 𝓝 (0 : ℝ), f (β s) = c := by
      filter_upwards [hev] with s hs
      exact (htrans _ (hlevσ s hs)).1
    have hLβ : ∀ᶠ s in 𝓝 (0 : ℝ), D.leftCoord q hq ε (β s) = s • w := by
      filter_upwards [hev] with s hs
      have h1 : f (β s) = c := (htrans _ (hlevσ s hs)).1
      change posPart d.hk (d.χ.symm (D.flow (f (β s) - (f q - ε)) (β s))) = s • w
      rw [h1]
      change posPart d.hk (d.χ.symm (D.flow (c - (f q - ε)) (D.flow (c₀ - c) (d.χ (σ s))))) = s • w
      rw [flow_flow, show c₀ - c + (c - (f q - ε)) = 0 by rw [hc₀]; ring, flow_zero,
        d.χ.left_inv (d.hsrc _ hs.le), hσrec, posPart_recombine]
    have hŷball : ŷ ∈ Metric.ball (0 : Fin n → ℝ) d.R' := d.mem_ball_of_le hŷR.le
    have hβd : MDifferentiableAt 𝓘(ℝ, ℝ) I β 0 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) σ 0 :=
        mdifferentiableAt_iff_differentiableAt.2 hσd
      have h2 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I d.χ (σ 0) := by
        rw [hσ0]
        exact (d.hχ.contMDiffAt (Metric.isOpen_ball.mem_nhds hŷball)).mdifferentiableAt
          (by simp)
      have h3 : MDifferentiableAt I I (D.flow (c₀ - c)) (d.χ (σ 0)) :=
        (D.contMDiff_flow _ _).mdifferentiableAt (by simp)
      exact h3.comp 0 (h2.comp 0 h1)
    have hLd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
        (D.leftCoord q hq ε) (β 0) := by
      rw [hβ0]
      exact (hsmooth.contMDiffAt (hOopen.mem_nhds (hSO hz))).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (β 0) := (hf _).mdifferentiableAt (by simp)
    have hA : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ β) 0
        ((mfderiv I 𝓘(ℝ, ℝ) f (β 0)).comp (mfderiv 𝓘(ℝ, ℝ) I β 0)) :=
      hfd.hasMFDerivAt.comp 0 hβd.hasMFDerivAt
    have hA' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ β) 0 0 := by
      have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => c) 0 0 :=
        hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_const c 0)
      exact h0.congr_of_eventuallyEq hfβ
    have hB : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
        (D.leftCoord q hq ε ∘ β) 0
        ((mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k))) (D.leftCoord q hq ε) (β 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) I β 0)) :=
      hLd.hasMFDerivAt.comp 0 hβd.hasMFDerivAt
    have hB' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
        (D.leftCoord q hq ε ∘ β) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
      have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
          (fun s : ℝ => s • w) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).smul_const w)
      exact h0.congr_of_eventuallyEq hLβ
    have eA := hA.mfderiv.symm.trans hA'.mfderiv
    have eB := hB.mfderiv.symm.trans hB'.mfderiv
    have key : mfderiv I 𝓘(ℝ, ℝ) f (β 0) (mfderiv 𝓘(ℝ, ℝ) I β 0 1) = 0 ∧
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k))) (D.leftCoord q hq ε) (β 0)
          (mfderiv 𝓘(ℝ, ℝ) I β 0 1) = w := by
      constructor
      · have := congrArg (fun L => L 1) eA
        simpa using this
      · have := congrArg (fun L => L 1) eB
        simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at this
        rw [this]
        exact one_smul ℝ w
    rw [hβ0] at key
    exact ⟨_, key⟩

theorem rightCoord_submersion (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p : M} (hp : p ∈ crit) {ε c : ℝ} (hε : 0 < ε) (hrm : 2 * ε < D.rm p hp ^ 2)
    (hc : f p + ε ≤ c) (hcb : c ≤ b)
    (hU : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx) :
    ∃ O : Set M, IsOpen O ∧ D.rightSphere p hp ε c ⊆ O ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) ∞ (D.rightCoord p hp ε) O ∧
      ∀ z ∈ D.rightSphere p hp ε c, mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0 ∧
        ∀ w : EuclideanSpace ℝ (Fin (D.chart p hp).k), ∃ v : TangentSpace I z,
          mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z v = w := by
  have hpstrip : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hrmR : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hrm0 : 0 < D.rm p hp := D.rm_pos p hp
  have htr := D.flow_level_transport hf (c' := f p + ε) (c := c) (by linarith [hpstrip.1]) hc hcb hU
  set Φ : M → M := fun z => D.flow (f z - (f p + ε)) z with hΦ
  have hΦs : ContMDiff I I ∞ Φ :=
    D.contMDiff_flow_joint.comp ((hf.sub contMDiff_const).prodMk contMDiff_id)
  set B : Set M := (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' with hB
  have hBo : IsOpen B := (D.chart p hp).isOpen_image_ball
  have hsph : ∀ z ∈ D.rightSphere p hp ε c, ∃ w₀ ∈ (D.chart p hp).rightModelSphere ε,
      morseNorm n w₀ < D.rm p hp ∧ f z = c ∧ Φ z = (D.chart p hp).χ w₀ ∧
      D.flow (f p + ε - c) ((D.chart p hp).χ w₀) = z := by
    rintro z ⟨x, ⟨w₀, hw₀, rfl⟩, rfl⟩
    have hlt : morseNorm n w₀ < D.rm p hp := by
      apply lt_of_pow_lt_pow_left₀ 2 hrm0.le
      rw [(D.chart p hp).morseNorm_sq_of_mem_rightModelSphere hw₀]
      exact hrm
    have hfw : f ((D.chart p hp).χ w₀) = f p + ε := by
      rw [(D.chart p hp).hnorm w₀ (hlt.le.trans hrmR)]
      exact (D.chart p hp).nf_of_mem_rightModelSphere hw₀
    have hfz := (htr.2 _ hfw).1
    refine ⟨w₀, hw₀, hlt, hfz, ?_, rfl⟩
    simp only [hΦ]
    rw [hfz, flow_flow, show f p + ε - c + (c - (f p + ε)) = 0 by ring, flow_zero]
  have hGsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) ∞
      (D.rightCoord p hp ε) (Φ ⁻¹' B) := by
    have h1 : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ((D.chart p hp).χ.symm ∘ Φ) (Φ ⁻¹' B) :=
      (D.chart p hp).hχsymm.comp hΦs.contMDiffOn (fun z hz => hz)
    exact (ModelField.negPartL (D.chart p hp).hk).contMDiff.comp_contMDiffOn h1
  have hSO : D.rightSphere p hp ε c ⊆ Φ ⁻¹' B := by
    intro z hz
    obtain ⟨w₀, -, hlt, -, hΦz, -⟩ := hsph z hz
    change Φ z ∈ B
    rw [hΦz]
    exact ⟨w₀, mem_ball_of_morseNorm_lt (hlt.trans (D.rm_lt_R' p hp)), rfl⟩
  refine ⟨Φ ⁻¹' B, hBo.preimage hΦs.continuous, hSO, hGsm, ?_⟩
  intro z hz
  obtain ⟨w₀, hw₀, hlt, hfz, hΦz, hxz⟩ := hsph z hz
  constructor
  · have hunit : dfV I f D.V z = -1 := D.dfV_eq_neg_one_of_mem_unitRegion
      ⟨by rw [hfz]; exact ⟨by linarith [hpstrip.1], hcb⟩,
        fun x hx => hU z (by rw [hfz]; exact ⟨hc, le_rfl⟩) x hx⟩
    intro h0
    rw [dfV, h0] at hunit
    simp at hunit
  intro w
  set v₀ := posPart (D.chart p hp).hk w₀ with hv₀
  have hv₀n : ‖v₀‖ ^ 2 = 2 * ε := hw₀.2
  set α : ℝ := ‖w‖ ^ 2 / (2 * ε) with hα
  have hα0 : 0 ≤ α := by positivity
  have hα2 : α * (2 * ε) = ‖w‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hpos : ∀ s : ℝ, 0 < 1 + α * s ^ 2 := fun s => by
    have := mul_nonneg hα0 (sq_nonneg s)
    linarith
  set σ : ℝ → (Fin n → ℝ) := fun s =>
    ModelField.recombineL (D.chart p hp).hk (s • w, Real.sqrt (1 + α * s ^ 2) • v₀) with hσ
  have hσ0 : σ 0 = w₀ := by
    simp only [hσ, ModelField.recombineL_apply, zero_smul]
    norm_num
    rw [← hw₀.1]
    exact DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose _ w₀
  have hσd : ∀ s, DifferentiableAt ℝ σ s := by
    intro s
    have hq : DifferentiableAt ℝ (fun s : ℝ => 1 + α * s ^ 2) s := by fun_prop
    have hsq : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (1 + α * s ^ 2) • v₀) s :=
      (hq.sqrt (hpos s).ne').smul_const v₀
    have hl : DifferentiableAt ℝ (fun s : ℝ => s • w) s := by fun_prop
    exact (ModelField.recombineL (D.chart p hp).hk).differentiableAt.comp s (hl.prodMk hsq)
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), morseNorm n (σ s) < D.rm p hp := by
    have hcont : Continuous (fun s => morseNorm n (σ s)) :=
      continuous_morseNorm.comp (continuous_iff_continuousAt.2 fun s => (hσd s).continuousAt)
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa [hσ0] using hlt)
  have hlevel : ∀ s, morseNorm n (σ s) < D.rm p hp →
      f ((D.chart p hp).χ (σ s)) = f p + ε := by
    intro s hs
    rw [(D.chart p hp).hnorm _ (hs.le.trans hrmR), DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split]
    simp only [hσ, ModelField.recombineL_apply, negPart_recombine,
      posPart_recombine, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (hpos s).le, hv₀n]
    linear_combination (1 / 2 * s ^ 2) * hα2
  set γ : ℝ → M := fun s => D.flow (f p + ε - c) ((D.chart p hp).χ (σ s)) with hγ
  have hγ0 : γ 0 = z := by simp only [hγ, hσ0]; exact hxz
  have hfγ : ∀ s, morseNorm n (σ s) < D.rm p hp → f (γ s) = c := fun s hs =>
    (htr.2 _ (hlevel s hs)).1
  have hGγ : ∀ s, morseNorm n (σ s) < D.rm p hp → D.rightCoord p hp ε (γ s) = s • w := by
    intro s hs
    have h1 := hfγ s hs
    unfold rightCoord
    rw [h1]
    simp only [hγ]
    rw [flow_flow, show f p + ε - c + (c - (f p + ε)) = 0 by ring, flow_zero,
      (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc _ (hs.le.trans hrmR))]
    simp only [hσ, ModelField.recombineL_apply, negPart_recombine]
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := by
    have hχd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I (D.chart p hp).χ (σ 0) := by
      rw [hσ0]
      exact (D.chart p hp).mdifferentiableAt_chart
        (mem_ball_of_morseNorm_lt (hlt.trans (D.rm_lt_R' p hp)))
    exact ((D.contMDiff_flow _).mdifferentiableAt (by simp)).comp 0
      (hχd.comp 0 (hσd 0).mdifferentiableAt)
  have hzO : γ 0 ∈ Φ ⁻¹' B := by rw [hγ0]; exact hSO hz
  rw [← hγ0]
  refine ⟨mfderiv 𝓘(ℝ, ℝ) I γ 0 1, ?_, ?_⟩
  · have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ 0) := (hf (γ 0)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp 0 hfd hγd
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) 0 = 0 := by
      have heq : (f ∘ γ) =ᶠ[𝓝 0] fun _ => c := hev.mono fun s hs => hfγ s hs
      rw [heq.mfderiv_eq, mfderiv_const]
      simp
    have h3 := congrArg (fun L => L 1) (h1.symm.trans h2)
    simpa using h3
  · have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (γ 0) :=
      (hGsm.contMDiffAt ((hBo.preimage hΦs.continuous).mem_nhds hzO)).mdifferentiableAt
        (by simp)
    have h1 := mfderiv_comp 0 hGd hγd
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε ∘ γ) 0 1 = w := by
      have heq : (D.rightCoord p hp ε ∘ γ) =ᶠ[𝓝 0] fun s => s • w :=
        hev.mono fun s hs => hGγ s hs
      have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
          (fun s : ℝ => s • w) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight w) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0:ℝ)).smul_const w)
      rw [(hd.congr_of_eventuallyEq heq).mfderiv]
      exact one_smul ℝ w
    have h3 := DFunLike.congr_fun h1 1
    rw [ContinuousLinearMap.comp_apply] at h3
    exact h3.symm.trans h2

theorem isThin_leftSphere (D : GradientLikeStrip I f a b crit) (q : M) (hq : q ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hR : 2 * ε < (D.chart q hq).R ^ 2) (c : ℝ) :
    IndexOnePartner.isThin I ((D.chart q hq).k - 1) (D.leftSphere q hq ε c) := by
  classical
  set d := D.chart q hq with hd
  have hεR : 2 * ε ≤ d.R ^ 2 := hR.le
  by_cases hk0 : d.k = 0
  · refine ⟨Empty, inferInstance, fun _ => ∅, fun _ _ => q, fun _ => isOpen_empty,
      fun i => i.elim, ?_⟩
    rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exfalso
    have hz : negPart d.hk y = 0 := by
      ext i
      have := i.isLt
      simp only [hk0] at this
      omega
    have h2 := hy.2
    rw [hz, norm_zero] at h2
    nlinarith
  · let emb : Fin d.k → Bool → (Fin (d.k - 1) → ℝ) → (Fin d.k → ℝ) := fun i s t j =>
      if h : j.val < i.val then t ⟨j.val, by omega⟩
      else if h' : j.val = i.val then (if s then 1 else -1)
      else t ⟨j.val - 1, by omega⟩
    have hemb_ne : ∀ i s t, emb i s t ≠ 0 := by
      intro i s t h
      have := congrFun h i
      cases s <;> simp [emb] at this
    have hemb_smooth : ∀ i s, ContDiff ℝ ∞ (emb i s) := by
      intro i s
      refine contDiff_pi.2 fun j => ?_
      by_cases h1 : j.val < i.val
      · simp only [emb, h1, ↓reduceDIte]
        exact contDiff_apply ℝ (fun _ => ℝ) _
      · by_cases h2 : j.val = i.val
        · simp only [emb, h2, lt_self_iff_false, ↓reduceDIte]
          exact contDiff_const
        · simp only [emb, h1, h2, ↓reduceDIte]
          exact contDiff_apply ℝ (fun _ => ℝ) _
    refine ⟨Fin d.k × Bool, inferInstance, fun _ => univ,
      fun p t => D.flow (f q - ε - c) (d.χ (d.sphereParam ε (emb p.1 p.2 t))),
      fun _ => isOpen_univ, ?_, ?_⟩
    · intro p
      have hsm : ContMDiff 𝓘(ℝ, Fin (d.k - 1) → ℝ) I ∞
          (fun t => D.flow (f q - ε - c) (d.χ (d.sphereParam ε (emb p.1 p.2 t)))) := by
        intro t
        have hw := hemb_ne p.1 p.2 t
        have hball : d.sphereParam ε (emb p.1 p.2 t) ∈ Metric.ball (0 : Fin n → ℝ) d.R' :=
          d.mem_ball_of_le (d.morseNorm_sphereParam_le hε.le hεR hw)
        have h1 : ContMDiffAt 𝓘(ℝ, Fin (d.k - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun t => d.sphereParam ε (emb p.1 p.2 t)) t :=
          ((d.contDiffAt_sphereParam ε hw).comp t (hemb_smooth p.1 p.2).contDiffAt).contMDiffAt
        exact (D.contMDiff_flow _).contMDiffAt.comp t ((d.contMDiffAt_chart hball).comp t h1)
      exact (hsm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffOn
    · rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨hw0, hwy⟩ := d.sphereParam_of_mem hε hy
      set w := (EuclideanSpace.equiv (Fin d.k) ℝ) (negPart d.hk y) with hw
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have hi' : w i ≠ 0 := hi
      set a := |w i| with ha
      have ha0 : 0 < a := abs_pos.2 hi'
      let s : Bool := decide (0 < w i)
      let t : Fin (d.k - 1) → ℝ := fun j =>
        if j.val < i.val then w ⟨j.val, by omega⟩ / a else w ⟨j.val + 1, by omega⟩ / a
      have hemb : emb i s t = a⁻¹ • w := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases h1 : j.val < i.val
        · simp only [emb, t, h1, ↓reduceDIte, ↓reduceIte]
          rw [div_eq_inv_mul]
        · by_cases h2 : j.val = i.val
          · have hji : j = i := Fin.ext h2
            subst hji
            simp only [emb, h1, ↓reduceDIte, s]
            by_cases hp : 0 < w j
            · rw [ha, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
              simp [hp]
            · have hn : w j < 0 := lt_of_le_of_ne (not_lt.1 hp) hi'
              rw [ha, abs_of_neg hn]
              simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
              field_simp
          · have h3 : ¬ (j.val - 1 < i.val) := by omega
            have hj : (⟨j.val - 1 + 1, by omega⟩ : Fin d.k) = j := Fin.ext (by simp; omega)
            simp only [emb, t, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hj]
            rw [div_eq_inv_mul]
      have hscale : d.sphereParam ε (a⁻¹ • w) = d.sphereParam ε w := by
        unfold MorseNormalChart.sphereParam
        congr 1
        have hE : d.toE (a⁻¹ • w) = a⁻¹ • d.toE w := by
          unfold MorseNormalChart.toE
          exact map_smul _ _ _
        have hv : ‖d.toE w‖ ≠ 0 := norm_ne_zero_iff.2 (d.toE_ne_zero hw0)
        rw [hE, norm_smul, smul_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha0]
        congr 1
        field_simp
      refine mem_iUnion.2 ⟨(i, s), t, mem_univ _, ?_⟩
      change D.flow (f q - ε - c) (d.χ (d.sphereParam ε (emb i s t))) = _
      rw [hemb, hscale, hwy]

theorem isThin_rightSphere (D : GradientLikeStrip I f a b crit) (p : M) (hp : p ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hR : 2 * ε < (D.chart p hp).R ^ 2) (c : ℝ) :
    IndexOnePartner.isThin I (n - (D.chart p hp).k - 1) (D.rightSphere p hp ε c) := by
  classical
  set d := D.chart p hp with hd
  have hcard : ∀ i : Fin (n - d.k), Fintype.card {j : Fin (n - d.k) // j ≠ i} = n - d.k - 1 := by
    intro i
    simp [Fintype.card_subtype_compl]
  let σ : ∀ i : Fin (n - d.k), {j : Fin (n - d.k) // j ≠ i} ≃ Fin (n - d.k - 1) := fun i =>
    Fintype.equivFinOfCardEq (hcard i)
  let V : Fin (n - d.k) × Bool → (Fin (n - d.k - 1) → ℝ) → Fin (n - d.k) → ℝ := fun ib w j =>
    if h : j = ib.1 then (if ib.2 then (1 : ℝ) else -1) * Real.sqrt (2 * ε - ∑ l, w l ^ 2)
    else w (σ ib.1 ⟨j, h⟩)
  let Y : Fin (n - d.k) × Bool → (Fin (n - d.k - 1) → ℝ) → Fin n → ℝ := fun ib w t =>
    if h : d.k ≤ t.val then V ib w ⟨t.val - d.k, by omega⟩ else 0
  let S : Set (Fin (n - d.k - 1) → ℝ) := {w | ∑ l, w l ^ 2 < 2 * ε}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hV : ∀ ib j, ContDiffOn ℝ ∞ (fun w => V ib w j) S := by
    intro ib j
    by_cases h : j = ib.1
    · simp only [V, h, ↓reduceDIte]
      refine contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun w hw => ?_)
      have : ∑ l, w l ^ 2 < 2 * ε := hw
      linarith
    · simp only [V, h, ↓reduceDIte]
      exact (contDiff_apply ℝ (fun _ => ℝ) _).contDiffOn
  have hYsm : ∀ ib, ContDiffOn ℝ ∞ (Y ib) S := by
    intro ib
    refine contDiffOn_pi.2 fun t => ?_
    by_cases h : d.k ≤ t.val
    · simp only [Y, h, ↓reduceDIte]
      exact hV ib _
    · simp only [Y, h, ↓reduceDIte]
      exact contDiffOn_const
  refine ⟨Fin (n - d.k) × Bool, inferInstance, fun ib => S ∩ Y ib ⁻¹' Metric.ball 0 d.R',
    fun ib w => D.flow (f p + ε - c) (d.χ (Y ib w)), ?_, ?_, ?_⟩
  · intro ib
    exact (hYsm ib).continuousOn.isOpen_inter_preimage hS Metric.isOpen_ball
  · intro ib
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n - d.k - 1) → ℝ) I ∞ (fun w => d.χ (Y ib w))
        (S ∩ Y ib ⁻¹' Metric.ball 0 d.R') :=
      d.hχ.comp ((hYsm ib).contMDiffOn.mono inter_subset_left) fun w hw => hw.2
    exact ((D.contMDiff_flow _).comp_contMDiffOn h1).of_le (by simp)
  · rintro x ⟨x', ⟨y, hy, rfl⟩, rfl⟩
    have hv : posPart d.hk y ≠ 0 := by
      intro h
      have h2 := hy.2
      rw [h, norm_zero] at h2
      linarith
    obtain ⟨i, hi⟩ : ∃ i, posPart d.hk y i ≠ 0 := by
      by_contra hcon
      exact hv (by ext j; by_contra hj; exact hcon ⟨j, by simpa using hj⟩)
    let b : Bool := decide (0 < posPart d.hk y i)
    let w : Fin (n - d.k - 1) → ℝ := fun l => posPart d.hk y ((σ i).symm l).1
    have hsum : ∑ l, w l ^ 2 = 2 * ε - posPart d.hk y i ^ 2 := by
      have h1 : ∑ l, w l ^ 2 = ∑ j : {j : Fin (n - d.k) // j ≠ i}, posPart d.hk y j.1 ^ 2 :=
        Equiv.sum_comp (σ i).symm (fun j => posPart d.hk y j.1 ^ 2)
      have h2 : ‖posPart d.hk y‖ ^ 2 = ∑ j, posPart d.hk y j ^ 2 :=
        EuclideanSpace.real_norm_sq_eq _
      have h3 := Fintype.sum_eq_add_sum_subtype_ne (fun j => posPart d.hk y j ^ 2) i
      have h4 := hy.2
      rw [h1]
      linarith
    have hYw : Y (i, b) w = y := by
      funext t
      by_cases ht : d.k ≤ t.val
      · simp only [Y, ht, ↓reduceDIte]
        have hyt : y t = posPart d.hk y ⟨t.val - d.k, by omega⟩ := by
          rw [ModelField.posPart_apply]
          congr 1
          ext
          simp [DifferentialGeometry.Topology.Morse.CellAttachment.posIdx]
          omega
        rw [hyt]
        by_cases hj : (⟨t.val - d.k, by omega⟩ : Fin (n - d.k)) = i
        · simp only [V, hj, ↓reduceDIte]
          rw [hsum, sub_sub_cancel, Real.sqrt_sq_eq_abs]
          by_cases hpos : 0 < posPart d.hk y i
          · simp [b, hpos, abs_of_pos hpos]
          · have hneg : posPart d.hk y i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hi
            simp [b, hpos, abs_of_neg hneg]
        · simp only [V, hj, ↓reduceDIte, w]
          rw [Equiv.symm_apply_apply]
      · simp only [Y, ht, ↓reduceDIte]
        have ht' : t.val < d.k := by omega
        have h0 : negPart d.hk y ⟨t.val, ht'⟩ = 0 := by rw [hy.1]; rfl
        rw [ModelField.negPart_apply] at h0
        rw [← h0]
        congr 1
    refine mem_iUnion.2 ⟨(i, b), w, ⟨?_, ?_⟩, ?_⟩
    · change ∑ l, w l ^ 2 < 2 * ε
      rw [hsum]
      have := pow_pos (abs_pos.2 hi) 2
      rw [sq_abs] at this
      linarith
    · change Y (i, b) w ∈ Metric.ball 0 d.R'
      rw [hYw]
      exact d.mem_ball_of_le (d.morseNorm_le_R_of_mem_rightModelSphere hR.le hy)
    · simp only [hYw, hd]

structure IsCornerChart (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (ℓ : ℕ) (x : M) (U : Set (Fin (n - 1) → ℝ))
    (φ : (Fin (n - 1) → ℝ) → M) : Prop where
  isOpen_U : IsOpen U
  zero_mem : (0 : Fin (n - 1) → ℝ) ∈ U
  smooth : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ φ U
  immersion : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y)
  inj : InjOn φ U
  level : ∀ y ∈ U, f (φ y) = c
  center : φ 0 = x
  coordR : ∀ y ∈ U, ∀ i : Fin (D.chart p hp).k, D.rightCoord p hp ε (φ y) i = coordN y i
  coordL : ∀ y ∈ U, ∀ i : Fin (n - (D.chart q hq).k), D.leftCoord q hq ε (φ y) i = coordN y (ℓ + i)
  memL : ∀ y ∈ U, φ y ∈ D.leftSphere q hq ε c ↔ ∀ j, ℓ ≤ j → coordN y j = 0
  memR : ∀ y ∈ U, φ y ∈ D.rightSphere p hp ε c ↔ ∀ j, j < ℓ → coordN y j = 0
  open_image : ∀ V ⊆ U, IsOpen V → ∃ G : Set M, IsOpen G ∧ φ '' V = G ∩ f ⁻¹' {c}

structure IsWhitneyArcs (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (ℓ : ℕ) (φ₁ φ₂ : (Fin (n - 1) → ℝ) → M) (U₁ U₂ : Set (Fin (n - 1) → ℝ))
    (γA γB : ℝ → M) (a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ) (δ : ℝ) : Prop where
  hδ : 0 < δ
  smoothA : ContMDiff 𝓘(ℝ, ℝ) I ∞ γA
  smoothB : ContMDiff 𝓘(ℝ, ℝ) I ∞ γB
  immA : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γA t 1 ≠ 0
  immB : ∀ t ∈ Icc (0 : ℝ) Real.pi, mfderiv 𝓘(ℝ, ℝ) I γB t 1 ≠ 0
  injA : InjOn γA (Icc (-1) 1)
  injB : InjOn γB (Icc 0 Real.pi)
  memA : ∀ t ∈ Icc (-1 : ℝ) 1, γA t ∈ D.leftSphere q hq ε c ∧
    (γA t ∈ D.rightSphere p hp ε c ↔ t = -1 ∨ t = 1)
  memB : ∀ t ∈ Icc (0 : ℝ) Real.pi, γB t ∈ D.rightSphere p hp ε c ∧
    (γB t ∈ D.leftSphere q hq ε c ↔ t = 0 ∨ t = Real.pi)
  dirA : a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ (∀ j, ℓ ≤ j → coordN a₁ j = 0) ∧ ∀ j, ℓ ≤ j → coordN a₂ j = 0
  dirB : b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ (∀ j, j < ℓ → coordN b₁ j = 0) ∧ ∀ j, j < ℓ → coordN b₂ j = 0
  endA₁ : ∀ t, |t + 1| < δ → (t + 1) • a₁ ∈ U₁ ∧ γA t = φ₁ ((t + 1) • a₁)
  endA₂ : ∀ t, |t - 1| < δ → (1 - t) • a₂ ∈ U₂ ∧ γA t = φ₂ ((1 - t) • a₂)
  endB₂ : ∀ t, |t| < δ → t • b₂ ∈ U₂ ∧ γB t = φ₂ (t • b₂)
  endB₁ : ∀ t, |t - Real.pi| < δ → (Real.pi - t) • b₁ ∈ U₁ ∧ γB t = φ₁ ((Real.pi - t) • b₁)

theorem exists_cornerChart (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w : Fin (D.chart q hq).k → ℝ}
    (hw : w ∈ D.sardZeros p hq ε c hp) (htr : D.isSardTransverse p hq ε c hp) :
    ∃ U φ, D.IsCornerChart c hp hq ε ℓ
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))) U φ := by
  classical
  have _ : 2 ≤ ℓ := hℓ
  obtain ⟨hε, -, -, hrmp, hrmq, hpq, hU⟩ := hv
  obtain ⟨⟨hw0, hland⟩, -, hSw⟩ := hw
  have hw0' : w ≠ 0 := hw0
  have hpab : f p ∈ Ioo a b := D.f_mem_Ioo p hp
  have hqab : f q ∈ Ioo a b := D.f_mem_Ioo q hq
  have hrmp0 := D.rm_pos p hp
  have hrmq0 := D.rm_pos q hq
  have hrmpR : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hrmqR : D.rm q hq ≤ (D.chart q hq).R := (D.hrm q hq).2
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by nlinarith
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by nlinarith
  have hUL : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨by linarith [hy.1], hy.2⟩
  have hUR : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨hy.1, by linarith [hy.2]⟩
  have hac : a ≤ c := by linarith [hpab.1]
  have hcb : c ≤ b := by linarith [hqab.2]
  have hfP : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      f (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u))) = c := by
    intro u hu
    have hfx₁ : f ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) = f q - ε :=
      (D.chart q hq).f_chart_of_mem_leftModelSphere hRq
        ((D.chart q hq).sphereParam_mem_leftModelSphere hε.le hu)
    have := f_flow_eq_sub_of_levels hf (D := D)
      (x := (D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) (T := f q - ε - c)
      (by rw [hfx₁]; exact ⟨by linarith [hpab.1], by linarith [hqab.2]⟩)
      (by rw [hfx₁, sub_sub_cancel]; exact ⟨hac, hcb⟩) (by
        intro y hy
        rw [hfx₁, sub_sub_cancel, uIcc_of_ge hc₂.le] at hy
        exact hU y ⟨by linarith [hy.1], hy.2⟩) _ right_mem_uIcc
    rw [this, hfx₁]; ring
  have hPL : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) ∈
        D.leftSphere q hq ε c := fun u hu =>
    ⟨_, ⟨_, (D.chart q hq).sphereParam_mem_leftModelSphere hε.le hu, rfl⟩, rfl⟩
  have hLP : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      D.leftCoord q hq ε (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))
        = 0 := fun u hu =>
    ((mem_leftSphere_iff_coord hf D hq hε (by linarith) hac hc₂.le hUL (hfP u hu)).1
      (hPL u hu)).1
  have hRP : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      D.rightCoord p hp ε (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))
        = negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u)) := by
    intro u hu
    unfold rightCoord landing
    rw [hfP u hu]
  set x := D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)) with hx
  have hfx : f x = c := hfP w hw0'
  have hxL : x ∈ D.leftSphere q hq ε c := hPL w hw0'
  have hfland : f (D.landing p hq ε c ε w) = f p + ε :=
    f_landing hp hf hε hε hRq hc₁.le hc₂.le hU hw0'
  obtain ⟨Y, hYR, hYland⟩ := hland
  have hYR' : morseNorm n Y ≤ (D.chart p hp).R := le_of_lt hYR
  have hYsymm : (D.chart p hp).χ.symm (D.landing p hq ε c ε w) = Y := by
    rw [← hYland, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc Y hYR')]
  have hYnf : morseNormalForm (D.chart p hp).hk (f p) Y = f p + ε := by
    rw [← (D.chart p hp).hnorm Y hYR', hYland, hfland]
  have hYv : posPart (D.chart p hp).hk Y ≠ 0 :=
    ModelField.posPart_ne_zero_of_lt_nf (D.chart p hp).hk (c := f p) (by rw [hYnf]; linarith)
  have hYu : negPart (D.chart p hp).hk Y = 0 := by
    have h0 : ModelField.scaledNegativePart (D.chart p hp).hk Y = 0 := by
      have : D.sardMap p hq ε c ε hp w = 0 := hSw
      unfold sardMap at this
      rwa [hYsymm] at this
    exact (ModelField.scaledNegativePart_eq_zero_iff (D.chart p hp).hk hYv).1 h0
  have hYsph : Y ∈ (D.chart p hp).rightModelSphere ε := by
    refine ⟨hYu, ?_⟩
    have := hYnf
    rw [DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split, hYu,
      norm_zero] at this
    linarith
  have hxR : x ∈ D.rightSphere p hp ε c := by
    rw [D.mem_rightSphere_iff p hp ε c]
    exact ⟨Y, hYsph, hYland⟩
  have hxL' := (mem_leftSphere_iff_coord hf D hq hε (by linarith) hac hc₂.le hUL hfx).1 hxL
  have hxR' := (mem_rightSphere_iff_coord hf D hp hε (by linarith) hc₁.le hcb hUR hfx).1 hxR
  obtain ⟨OL, hOL, hSL, hLsm, hLd⟩ :=
    D.leftCoord_submersion hf hq hε (by linarith) hac hc₂.le hUL
  obtain ⟨OR, hOR, hSR, hRsm, hRd⟩ :=
    D.rightCoord_submersion hf hp hε (by linarith) hc₁.le hcb hUR
  have hxO : x ∈ OL ∩ OR := ⟨hSL hxL, hSR hxR⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : M → (Fin n → ℝ), ∀ z j, Ψ z j =
      if h : (j : ℕ) < (D.chart p hp).k then D.rightCoord p hp ε z ⟨j, h⟩
      else if h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k then
        D.leftCoord q hq ε z ⟨(j : ℕ) - (D.chart p hp).k, h'⟩
      else f z - c :=
    ⟨fun z j => if h : (j : ℕ) < (D.chart p hp).k then D.rightCoord p hp ε z ⟨j, h⟩
      else if h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k then
        D.leftCoord q hq ε z ⟨(j : ℕ) - (D.chart p hp).k, h'⟩
      else f z - c, fun _ _ => rfl⟩
  have hΨsm : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Ψ (OL ∩ OR) := by
    refine contMDiffOn_pi_module_iff.2 fun j => ?_
    simp_rw [hΨ]
    by_cases h : (j : ℕ) < (D.chart p hp).k
    · simp only [h, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨j, h⟩ : Fin (D.chart p hp).k)).contDiff.contMDiff.comp_contMDiffOn
        (hRsm.mono inter_subset_right)
    · simp only [h, ↓reduceDIte]
      by_cases h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k
      · simp only [h', ↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ)
          (⟨(j : ℕ) - (D.chart p hp).k, h'⟩ : Fin (n - (D.chart q hq).k))).contDiff.contMDiff.comp_contMDiffOn
          (hLsm.mono inter_subset_left)
      · simp only [h', ↓reduceDIte]
        exact hf.contMDiffOn.sub contMDiffOn_const
  have hS0 : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hOL.inter hOR)
  have hx₀S : extChartAt I x x ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR) :=
    ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv]; exact hxO⟩
  have hsymmS : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ (extChartAt I x).symm
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left
  have hmapS : MapsTo (extChartAt I x).symm
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) (OL ∩ OR) :=
    fun z hz => hz.2
  have hΨc : ContDiffOn ℝ ∞ (Ψ ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 (hΨsm.comp hsymmS hmapS)
  have hRc : ContDiffOn ℝ ∞ (D.rightCoord p hp ε ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 ((hRsm.mono inter_subset_right).comp hsymmS hmapS)
  have hLc : ContDiffOn ℝ ∞ (D.leftCoord q hq ε ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 ((hLsm.mono inter_subset_left).comp hsymmS hmapS)
  have hFc : ContDiffOn ℝ ∞ (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 ((hf.contMDiffOn (s := univ)).comp hsymmS (fun _ _ => mem_univ _))
  have hnx₀ := hS0.mem_nhds hx₀S
  have hRcd := (hRc.contDiffAt hnx₀).differentiableAt (by simp)
  have hLcd := (hLc.contDiffAt hnx₀).differentiableAt (by simp)
  have hFcd := (hFc.contDiffAt hnx₀).differentiableAt (by simp)
  have hΨcd := (hΨc.contDiffAt hnx₀).differentiableAt (by simp)
  have hmf : ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (g : M → E'),
      MDifferentiableAt I 𝓘(ℝ, E') g x → ∀ v : Fin n → ℝ,
        mfderiv I 𝓘(ℝ, E') g x v = fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
    intro E' _ _ g hg v
    rw [hg.mfderiv]
    simp [writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ]
    rfl
  have hFm : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := (hf x).mdifferentiableAt (by simp)
  have hLm : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
      (D.leftCoord q hq ε) x :=
    (hLsm.contMDiffAt (hOL.mem_nhds hxO.1)).mdifferentiableAt (by simp)
  have hRm : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D.rightCoord p hp ε) x :=
    (hRsm.contMDiffAt (hOR.mem_nhds hxO.2)).mdifferentiableAt (by simp)
  have hT2 : ∀ r : EuclideanSpace ℝ (Fin (D.chart p hp).k), ∃ v : Fin n → ℝ,
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v = 0 ∧
      fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) v = 0 ∧
      fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x) v = r := by
    intro r
    have hsp : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        ((D.chart q hq).sphereParam ε) w :=
      contMDiffAt_iff_contDiffAt.2 ((D.chart q hq).contDiffAt_sphereParam ε hw0')
    have hχq : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ (D.chart q hq).χ
        ((D.chart q hq).sphereParam ε w) :=
      (D.chart q hq).contMDiffAt_chart
        ((D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq hw0'))
    have hfl1 : ContMDiffAt I I ∞ (D.flow (f q - ε - c))
        ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)) := (D.contMDiff_flow _).contMDiffAt
    have c1 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞
        (fun u => (D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) w := hχq.comp w hsp
    have hP : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞
        (fun u => D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u))) w :=
      hfl1.comp w c1
    have hfl2 : ContMDiffAt I I ∞ (D.flow (c - (f p + ε))) x := (D.contMDiff_flow _).contMDiffAt
    have hland' : D.landing p hq ε c ε w ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      (D.chart p hp).image_lt_subset_image_ball (D.chart p hp).hRR'.le ⟨Y, hYR, hYland⟩
    have hsymm : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ (D.chart p hp).χ.symm
        (D.flow (c - (f p + ε)) x) := (D.chart p hp).contMDiffAt_symm hland'
    have c3 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞
        (fun u => D.flow (c - (f p + ε))
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) w :=
      hfl2.comp w hP
    have c4 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun u => (D.chart p hp).χ.symm (D.landing p hq ε c ε u)) w := hsymm.comp w c3
    have hYd : DifferentiableAt ℝ (fun u => (D.chart p hp).χ.symm (D.landing p hq ε c ε u)) w :=
      (contMDiffAt_iff_contDiffAt.1 c4).differentiableAt (by simp)
    have hNd : DifferentiableAt ℝ
        (fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))) w :=
      (ModelField.negPartL (D.chart p hp).hk).differentiableAt.comp w hYd
    have hsd : DifferentiableAt ℝ
        (fun u => ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))‖) w :=
      DifferentiableAt.norm ℝ ((ModelField.posPartL (D.chart p hp).hk).differentiableAt.comp w hYd)
        (by change posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w)) ≠ 0
            rw [hYsymm]; exact hYv)
    have hSeq : D.sardMap p hq ε c ε hp =
        (fun u => ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))‖) •
        (fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))) := by
      funext u; rfl
    have hdS := fderiv_smul hsd hNd
    rw [← hSeq] at hdS
    have hN0 : negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w)) = 0 := by
      rw [hYsymm]; exact hYu
    simp only [hN0, ContinuousLinearMap.smulRight_zero, add_zero] at hdS
    have hs0 : ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w))‖ ≠ 0 := by
      rw [hYsymm]; exact norm_ne_zero_iff.2 hYv
    obtain ⟨u', hu'⟩ := htr w ⟨hw0, ⟨Y, hYR, hYland⟩⟩ hSw
      (‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w))‖ • r)
    rw [hdS, smul_apply] at hu'
    have hNu : fderiv ℝ
        (fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))) w u'
          = r := smul_right_injective _ hs0 hu'
    have hPcd : DifferentiableAt ℝ (fun u => extChartAt I x
        (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) w :=
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := x)).comp w hP)).differentiableAt
        (by simp)
    have hev : ∀ᶠ u in 𝓝 w, u ≠ 0 ∧
        D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) ∈
          (extChartAt I x).source :=
      Filter.Eventually.and (isOpen_ne.mem_nhds hw0')
        (hP.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
          (mem_extChartAt_source x)))
    refine ⟨fderiv ℝ (fun u => extChartAt I x
        (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) w u', ?_, ?_, ?_⟩
    · have h1 : (f ∘ (extChartAt I x).symm) ∘ (fun u => extChartAt I x
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) =ᶠ[𝓝 w]
          fun _ => c := by
        filter_upwards [hev] with u hu
        simp only [Function.comp_apply, (extChartAt I x).left_inv hu.2]
        exact hfP u hu.1
      have h2 := fderiv_comp w hFcd hPcd
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply] at h2
      have h3 := DFunLike.congr_fun h2 u'
      simpa using h3.symm
    · have h1 : (D.leftCoord q hq ε ∘ (extChartAt I x).symm) ∘ (fun u => extChartAt I x
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) =ᶠ[𝓝 w]
          fun _ => 0 := by
        filter_upwards [hev] with u hu
        simp only [Function.comp_apply, (extChartAt I x).left_inv hu.2]
        exact hLP u hu.1
      have h2 := fderiv_comp w hLcd hPcd
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply] at h2
      have h3 := DFunLike.congr_fun h2 u'
      simpa using h3.symm
    · have h1 : (D.rightCoord p hp ε ∘ (extChartAt I x).symm) ∘ (fun u => extChartAt I x
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) =ᶠ[𝓝 w]
          fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u)) := by
        filter_upwards [hev] with u hu
        simp only [Function.comp_apply, (extChartAt I x).left_inv hu.2]
        exact hRP u hu.1
      have h2 := fderiv_comp w hRcd hPcd
      rw [h1.fderiv_eq] at h2
      have h3 := DFunLike.congr_fun h2 u'
      rw [← hNu, h3]
      rfl
  have hAj : ∀ (v : Fin n → ℝ) (j : Fin n),
      fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) v j =
        if h : (j : ℕ) < (D.chart p hp).k then
          fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x) v ⟨j, h⟩
        else if h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k then
          fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) v
            ⟨(j : ℕ) - (D.chart p hp).k, h'⟩
        else fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
    intro v j
    have hj := (hasFDerivAt_pi'.1 hΨcd.hasFDerivAt) j
    by_cases h : (j : ℕ) < (D.chart p hp).k
    · simp only [h, ↓reduceDIte]
      have hj' : HasFDerivAt (fun z => (Ψ ∘ (extChartAt I x).symm) z j)
          ((EuclideanSpace.proj (𝕜 := ℝ) (⟨j, h⟩ : Fin (D.chart p hp).k)).comp
            (fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x)))
          (extChartAt I x x) := by
        refine ((EuclideanSpace.proj (𝕜 := ℝ) (⟨j, h⟩ : Fin (D.chart p hp).k)).hasFDerivAt.comp
          (extChartAt I x x) hRcd.hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => ?_)
        simp only [Function.comp_apply, hΨ, h, ↓reduceDIte]
        rfl
      have := DFunLike.congr_fun (hj.unique hj') v
      simpa using this
    · simp only [h, ↓reduceDIte]
      by_cases h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k
      · simp only [h', ↓reduceDIte]
        have hj' : HasFDerivAt (fun z => (Ψ ∘ (extChartAt I x).symm) z j)
            ((EuclideanSpace.proj (𝕜 := ℝ)
              (⟨(j : ℕ) - (D.chart p hp).k, h'⟩ : Fin (n - (D.chart q hq).k))).comp
              (fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x)))
            (extChartAt I x x) := by
          refine ((EuclideanSpace.proj (𝕜 := ℝ)
            (⟨(j : ℕ) - (D.chart p hp).k, h'⟩ : Fin (n - (D.chart q hq).k))).hasFDerivAt.comp
            (extChartAt I x x) hLcd.hasFDerivAt).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => ?_)
          simp only [Function.comp_apply, hΨ, h, h', ↓reduceDIte]
          rfl
        have := DFunLike.congr_fun (hj.unique hj') v
        simpa using this
      · simp only [h', ↓reduceDIte]
        have hj' : HasFDerivAt (fun z => (Ψ ∘ (extChartAt I x).symm) z j)
            (fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) (extChartAt I x x) := by
          refine (hFcd.hasFDerivAt.sub_const c).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => ?_)
          simp only [Function.comp_apply, hΨ, h, h', ↓reduceDIte]
        have := DFunLike.congr_fun (hj.unique hj') v
        simpa using this
  have hsurj : Function.Surjective (fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    intro t
    obtain ⟨hdF0, hLsurj⟩ := hLd x hxL
    have hv0 : ∃ v0 : Fin n → ℝ, fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v0 ≠ 0 := by
      by_contra hcon
      apply hdF0
      ext1 v
      rw [hmf ℝ f hFm v]
      by_contra h'
      exact hcon ⟨v, h'⟩
    obtain ⟨v0, hv0⟩ := hv0
    have hLsurj' : ∀ l : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)), ∃ v : Fin n → ℝ,
        fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v = 0 ∧
        fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) v = l := by
      intro l
      obtain ⟨v, h1, h2⟩ := hLsurj l
      rw [hmf ℝ f hFm v] at h1
      rw [hmf _ _ hLm v] at h2
      exact ⟨v, h1, h2⟩
    set Fd := fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) with hFd
    set Ld := fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) with hLd'
    set Rd := fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x) with hRd'
    have hv0' : Fd ((Fd v0)⁻¹ • v0) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv0]
    obtain ⟨v2, hv2F, hv2L⟩ := hLsurj' (WithLp.toLp 2 (fun i : Fin (n - (D.chart q hq).k) =>
        t ⟨(D.chart p hp).k + i, by have := i.isLt; omega⟩) -
      t ⟨n - 1, by omega⟩ • Ld ((Fd v0)⁻¹ • v0))
    obtain ⟨v3, hv3F, hv3L, hv3R⟩ := hT2 (WithLp.toLp 2 (fun i : Fin (D.chart p hp).k =>
        t ⟨i, by have := i.isLt; omega⟩) - Rd (t ⟨n - 1, by omega⟩ • ((Fd v0)⁻¹ • v0) + v2))
    refine ⟨t ⟨n - 1, by omega⟩ • ((Fd v0)⁻¹ • v0) + v2 + v3, ?_⟩
    funext j
    rw [hAj]
    by_cases h : (j : ℕ) < (D.chart p hp).k
    · simp only [h, ↓reduceDIte]
      rw [map_add, hv3R]
      simp
    · simp only [h, ↓reduceDIte]
      by_cases h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k
      · simp only [h', ↓reduceDIte]
        rw [map_add, hv3L, map_add, hv2L, map_smul]
        simp only [add_zero, add_sub_cancel]
        show t _ = t j
        congr 1
        ext
        simp only
        omega
      · simp only [h', ↓reduceDIte]
        rw [map_add, hv3F, map_add, hv2F, map_smul, hv0']
        simp only [add_zero, smul_eq_mul, mul_one]
        congr 1
        ext
        simp only
        omega
  have hinj : Function.Injective (fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x)) :=
    LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).2 hsurj
  obtain ⟨Aeq, hAeq⟩ : ∃ Aeq : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      (Aeq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    ⟨(LinearEquiv.ofBijective ((fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext1 v; rfl⟩
  have hstrict : HasStrictFDerivAt (Ψ ∘ (extChartAt I x).symm)
      (Aeq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (extChartAt I x x) := by
    rw [hAeq]; exact (hΨc.contDiffAt hnx₀).hasStrictFDerivAt (by simp)
  obtain ⟨h, hcoe, hx₀h⟩ : ∃ h : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      (h : (Fin n → ℝ) → (Fin n → ℝ)) = Ψ ∘ (extChartAt I x).symm ∧
        extChartAt I x x ∈ h.source :=
    ⟨_, hstrict.toOpenPartialHomeomorph_coe, hstrict.mem_toOpenPartialHomeomorph_source⟩
  have hΨx : Ψ x = 0 := by
    funext j
    rw [hΨ]
    split_ifs
    · rw [hxR'.1]; rfl
    · rw [hxL'.1]; rfl
    · rw [hfx, sub_self]; rfl
  have hh0 : h (extChartAt I x x) = 0 := by
    rw [hcoe]
    change Ψ ((extChartAt I x).symm (extChartAt I x x)) = 0
    rw [extChartAt_to_inv]; exact hΨx
  have hW : IsOpen (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
      fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}) :=
    (hΨc.continuousOn_fderiv_of_isOpen hS0 (by simp)).isOpen_inter_preimage hS0 Units.isOpen
  have hx₀W : extChartAt I x x ∈ ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
      fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u} :=
    ⟨hx₀S, by rw [mem_preimage, ← hAeq]; exact ⟨Aeq.toUnit, rfl⟩⟩
  obtain ⟨ιL, hιL⟩ : ∃ ιL : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ),
      ∀ y (j : Fin n), ιL y j = coordN y j :=
    ⟨ContinuousLinearMap.pi fun j : Fin n => if h : (j : ℕ) < n - 1 then
      ContinuousLinearMap.proj (⟨j, h⟩ : Fin (n - 1)) else 0, fun y j => by
        unfold coordN
        by_cases h : (j : ℕ) < n - 1
        · simp [h]
        · simp [h]⟩
  obtain ⟨π, hπc, hπ⟩ : ∃ π : (Fin n → ℝ) → (Fin (n - 1) → ℝ), Continuous π ∧
      ∀ z (i : Fin (n - 1)), π z i = z ⟨i, by omega⟩ :=
    ⟨fun z i => z ⟨i, by omega⟩, by fun_prop, fun _ _ => rfl⟩
  have hπι : ∀ y, π (ιL y) = y := by
    intro y; funext i
    rw [hπ, hιL]
    unfold coordN
    simp [i.isLt]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin (n - 1) → ℝ) → M,
      φ = fun y => (extChartAt I x).symm (h.symm (ιL y)) := ⟨_, rfl⟩
  have hU1 : IsOpen (ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}))) :=
    (h.continuousOn_symm.isOpen_inter_preimage h.open_target hW).preimage ιL.continuous
  have hΨφ : ∀ y ∈ ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u})), Ψ (φ y) = ιL y := by
    intro y hy
    have := h.right_inv hy.1
    rw [hcoe] at this
    rw [hφ]
    exact this
  have hsymmcd : ∀ a ∈ h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}), ContDiffAt ℝ ∞ h.symm a := by
    rintro a ⟨ha, haW⟩
    obtain ⟨u, hu⟩ := haW.2
    have hcd : ContDiffAt ℝ ∞ (Ψ ∘ (extChartAt I x).symm) (h.symm a) :=
      hΨc.contDiffAt (hS0.mem_nhds haW.1)
    refine h.contDiffAt_symm ha (f₀' := ContinuousLinearEquiv.unitsEquiv ℝ _ u) ?_ ?_
    · rw [hcoe]
      change HasFDerivAt (Ψ ∘ (extChartAt I x).symm) (u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) _
      rw [hu]
      exact (hcd.differentiableAt (by simp)).hasFDerivAt
    · rw [hcoe]; exact hcd
  have hφsm1 : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ φ (ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}))) := by
    rw [hφ]
    have h1 : ContDiffOn ℝ ∞ (fun y => h.symm (ιL y)) (ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
        (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
          fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}))) := fun y hy =>
      ((hsymmcd _ hy).comp y ιL.contDiff.contDiffAt).contDiffWithinAt
    exact (contMDiffOn_extChartAt_symm x).comp (contMDiffOn_iff_contDiffOn.2 h1)
      (fun y hy => hy.2.1.1)
  have hBq : IsOpen ((D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq}) :=
    (D.chart q hq).isOpen_image_of_lt (D.rm_lt_R' q hq).le
  have hBp : IsOpen ((D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp}) :=
    (D.chart p hp).isOpen_image_of_lt (D.rm_lt_R' p hp).le
  set U1 := ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u})) with hU1def
  have hUo : IsOpen ((U1 ∩ φ ⁻¹' (D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq}))) ∩
      φ ⁻¹' (D.flow (c - (f p + ε)) ⁻¹' ((D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp}))) :=
    (hφsm1.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hφsm1.continuousOn.isOpen_inter_preimage hU1 (hBq.preimage (D.continuous_flow _)))
      (hBp.preimage (D.continuous_flow _))
  have hφ0 : φ 0 = x := by
    rw [hφ]
    simp only [map_zero]
    rw [← hh0, h.left_inv hx₀h, extChartAt_to_inv]
  have h0U1 : (0 : Fin (n - 1) → ℝ) ∈ U1 := by
    refine ⟨?_, ?_⟩
    · rw [map_zero, ← hh0]; exact h.map_source hx₀h
    · rw [mem_preimage, map_zero, ← hh0, h.left_inv hx₀h]; exact hx₀W
  have hlevel : ∀ y ∈ U1, f (φ y) = c := by
    intro y hy
    have e1 := congrFun (hΨφ y hy) ⟨n - 1, by omega⟩
    rw [hΨ, hιL] at e1
    have h1 : ¬ (n - 1 < (D.chart p hp).k) := by omega
    have h2 : ¬ (n - 1 - (D.chart p hp).k < n - (D.chart q hq).k) := by omega
    simp only [h1, h2, ↓reduceDIte] at e1
    have h3 : coordN y (n - 1) = 0 := by unfold coordN; simp
    rw [h3] at e1
    linarith
  have hcoordR : ∀ y ∈ U1, ∀ i : Fin (D.chart p hp).k,
      D.rightCoord p hp ε (φ y) i = coordN y i := by
    intro y hy i
    have e1 := congrFun (hΨφ y hy) ⟨i, by have := i.isLt; omega⟩
    rw [hΨ, hιL] at e1
    have h1 : (i : ℕ) < (D.chart p hp).k := i.isLt
    simp only [h1, ↓reduceDIte] at e1
    exact e1
  have hcoordL : ∀ y ∈ U1, ∀ i : Fin (n - (D.chart q hq).k),
      D.leftCoord q hq ε (φ y) i = coordN y (ℓ + i) := by
    intro y hy i
    have e1 := congrFun (hΨφ y hy) ⟨ℓ + i, by have := i.isLt; omega⟩
    rw [hΨ, hιL] at e1
    have h1 : ¬ (ℓ + (i : ℕ) < (D.chart p hp).k) := by omega
    have h2 : ℓ + (i : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k := by
      have := i.isLt; omega
    simp only [h1, h2, ↓reduceDIte] at e1
    rw [← e1]
    have h3 : (⟨ℓ + (i : ℕ) - (D.chart p hp).k, h2⟩ : Fin (n - (D.chart q hq).k)) = i :=
      Fin.ext (by simp only; omega)
    rw [h3]
  have hUU1 : (U1 ∩ φ ⁻¹' (D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq}))) ∩
      φ ⁻¹' (D.flow (c - (f p + ε)) ⁻¹' ((D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp})) ⊆
      U1 := inter_subset_left.trans inter_subset_left
  have himm : ∀ y ∈ U1, Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y) := by
    intro y hy
    have hφm : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y :=
      (hφsm1.contMDiffAt (hU1.mem_nhds hy)).mdifferentiableAt (by simp)
    have hφO : φ y ∈ OL ∩ OR := by rw [hφ]; exact hy.2.1.2
    have hΨm : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) Ψ (φ y) :=
      (hΨsm.contMDiffAt ((hOL.inter hOR).mem_nhds hφO)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp y hΨm hφm
    have hev : (Ψ ∘ φ) =ᶠ[𝓝 y] ιL :=
      Filter.eventually_of_mem (hU1.mem_nhds hy) fun y' hy' => hΨφ y' hy'
    have h2 := hev.mfderiv_eq (I := 𝓘(ℝ, Fin (n - 1) → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ))
    have h3 : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ιL y = ιL := by
      rw [mfderiv_eq_fderiv]; exact ιL.fderiv
    have hkey : ∀ v, mfderiv I 𝓘(ℝ, Fin n → ℝ) Ψ (φ y)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y v) = ιL v := by
      intro v
      rw [← ContinuousLinearMap.comp_apply, ← hcomp, h2, h3]
      rfl
    intro v₁ v₂ hv
    have := hkey v₁
    rw [hv, hkey v₂] at this
    rw [← hπι v₁, ← hπι v₂, this]
  refine ⟨_, φ,
    { isOpen_U := hUo
      zero_mem := ⟨⟨h0U1, by rw [mem_preimage, hφ0]; exact hxL'.2⟩,
        by rw [mem_preimage, hφ0]; exact hxR'.2⟩
      smooth := hφsm1.mono hUU1
      immersion := fun y hy => himm y (hUU1 hy)
      inj := ?_
      level := fun y hy => hlevel y (hUU1 hy)
      center := hφ0
      coordR := fun y hy => hcoordR y (hUU1 hy)
      coordL := fun y hy => hcoordL y (hUU1 hy)
      memL := ?_
      memR := ?_
      open_image := ?_ }⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [← hπι y₁, ← hπι y₂, ← hΨφ y₁ (hUU1 hy₁), ← hΨφ y₂ (hUU1 hy₂), heq]
  · intro y hy
    rw [mem_leftSphere_iff_coord hf D hq hε (by linarith) hac hc₂.le hUL (hlevel y (hUU1 hy))]
    constructor
    · rintro ⟨h0, -⟩ j hj
      by_cases hjn : j < n - 1
      · have e1 := hcoordL y (hUU1 hy) ⟨j - ℓ, by omega⟩
        rw [h0] at e1
        simp only at e1
        rw [show j = ℓ + (j - ℓ) by omega, ← e1]
        rfl
      · unfold coordN; simp [hjn]
    · intro hj
      refine ⟨?_, hy.1.2⟩
      refine PiLp.ext fun i => ?_
      rw [show (D.leftCoord q hq ε (φ y)).ofLp i = D.leftCoord q hq ε (φ y) i from rfl,
        hcoordL y (hUU1 hy) i, hj _ (by omega)]
      rfl
  · intro y hy
    rw [mem_rightSphere_iff_coord hf D hp hε (by linarith) hc₁.le hcb hUR (hlevel y (hUU1 hy))]
    constructor
    · rintro ⟨h0, -⟩ j hj
      have e1 := hcoordR y (hUU1 hy) ⟨j, by omega⟩
      rw [h0] at e1
      simp only at e1
      rw [← e1]
      rfl
    · intro hj
      refine ⟨?_, hy.2⟩
      refine PiLp.ext fun i => ?_
      rw [show (D.rightCoord p hp ε (φ y)).ofLp i = D.rightCoord p hp ε (φ y) i from rfl,
        hcoordR y (hUU1 hy) i, hj _ (by omega)]
      rfl
  · intro V hVU hV
    refine ⟨(extChartAt I x).source ∩ (extChartAt I x) ⁻¹' (h.source ∩ h ⁻¹' (π ⁻¹' V)),
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        (h.continuousOn.isOpen_inter_preimage h.open_source (hV.preimage hπc)), ?_⟩
    ext z
    constructor
    · rintro ⟨y, hyV, rfl⟩
      have hy1 := hUU1 (hVU hyV)
      have ht : h.symm (ιL y) ∈ (extChartAt I x).target := hy1.2.1.1
      have hez : extChartAt I x (φ y) = h.symm (ιL y) := by
        rw [hφ]; exact (extChartAt I x).right_inv ht
      refine ⟨⟨by rw [hφ]; exact (extChartAt I x).map_target ht, ?_, ?_⟩, hlevel y hy1⟩
      · rw [hez]; exact h.map_target hy1.1
      · rw [hez]
        change π (h (h.symm (ιL y))) ∈ V
        rw [h.right_inv hy1.1, hπι]
        exact hyV
    · rintro ⟨⟨hzs, hzh, hzV⟩, hzc⟩
      refine ⟨π (h (extChartAt I x z)), hzV, ?_⟩
      have hhz : h (extChartAt I x z) = Ψ z := by
        rw [hcoe]
        change Ψ ((extChartAt I x).symm (extChartAt I x z)) = Ψ z
        rw [(extChartAt I x).left_inv hzs]
      have hιeq : ιL (π (h (extChartAt I x z))) = h (extChartAt I x z) := by
        funext j
        rw [hιL]
        by_cases hj : (j : ℕ) < n - 1
        · unfold coordN
          simp only [hj, ↓reduceDIte, hπ]
        · unfold coordN
          simp only [hj, ↓reduceDIte]
          rw [hhz, hΨ]
          have h1 : ¬ ((j : ℕ) < (D.chart p hp).k) := by omega
          have h2 : ¬ ((j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have : f z = c := hzc
          rw [this, sub_self]
      rw [hφ]
      change (extChartAt I x).symm (h.symm (ιL (π (h (extChartAt I x z))))) = z
      rw [hιeq, h.left_inv hzh, (extChartAt I x).left_inv hzs]

theorem exists_whitney_arcs (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w₁ w₂ : Fin (D.chart q hq).k → ℝ}
    (hw₁ : w₁ ∈ D.sardZeros p hq ε c hp) (hw₂ : w₂ ∈ D.sardZeros p hq ε c hp) (hne : w₁ ≠ w₂)
    (hfin : (D.sardZeros p hq ε c hp).Finite) {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M}
    (hφ₁ : D.IsCornerChart c hp hq ε ℓ
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁))) U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂))) U₂ φ₂) :
    ∃ (γA γB : ℝ → M) (a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ) (δ : ℝ),
      D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ := by
  have arcGL : ∀ (N : ℕ), 3 ≤ N → ∀ (Φ : EuclideanSpace ℝ (Fin N) → M)
      (G : M → EuclideanSpace ℝ (Fin N)) (O S T F : Set M) (x₁ x₂ : M),
      (∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 → ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I ∞ Φ v) →
      (∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 → Φ v ∈ S) →
      IsOpen O → S ⊆ O → ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ G O →
      (∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 → G (Φ v) = v) →
      (∀ z ∈ S, ‖G z‖ = 1 ∧ Φ (G z) = z) →
      x₁ ∈ S → x₂ ∈ S → x₁ ≠ x₂ → x₁ ∈ T → x₂ ∈ T → F.Finite →
      (∀ z ∈ S, z ∈ T → z = x₁ ∨ z = x₂ ∨ z ∈ F) →
      ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t 1 ≠ 0) ∧
        InjOn γ (Icc (-1) 1) ∧ (∀ t, γ t ∈ S) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ T ↔ t = -1 ∨ t = 1) ∧
        γ (-1) = x₁ ∧ γ 1 = x₂ := by
    clear hφ₁ hφ₂ hfin hne hw₁ hw₂ hc₁ hc₂ hv hkp hkq h6 hℓ hℓn hf
    intro N hN Φ G O S T F x₁ x₂ hΦ hΦS hO hSO hG hGΦ hΦG hx₁S hx₂S hx₁₂ hx₁T hx₂T hF hST
    classical
    have hFS : (F ∩ S ∩ {z | z ≠ x₁ ∧ z ≠ x₂}).Finite := hF.subset (fun z hz => hz.1.1)
    set S' : Finset (EuclideanSpace ℝ (Fin N)) := hFS.toFinset.image G with hS'
    have hG1 := hΦG x₁ hx₁S
    have hG2 := hΦG x₂ hx₂S
    have hz₁₂ : G x₁ ≠ G x₂ := fun h => hx₁₂ (by rw [← hG1.2, h, hG2.2])
    have hzS : ∀ x ∈ S, (x = x₁ ∨ x = x₂) → G x ∉ S' := by
      intro x hx hxx hmem
      rw [hS', Finset.mem_image] at hmem
      obtain ⟨z, hz, hzG⟩ := hmem
      rw [Set.Finite.mem_toFinset] at hz
      have : z = x := by rw [← (hΦG z hz.1.2).2, hzG, (hΦG x hx).2]
      subst this
      rcases hxx with h | h
      · exact hz.2.1 h
      · exact hz.2.2 h
    obtain ⟨g, hg, hg1, hgm1, hgp1, hginj, hgd, hgS⟩ := exists_sphere_arc hN S' hG1.1 hG2.1 hz₁₂
      (hzS x₁ hx₁S (Or.inl rfl)) (hzS x₂ hx₂S (Or.inr rfl))
    have hg0 : ∀ t, g t ≠ 0 := fun t h => by
      have := hg1 t
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hγS : ∀ t, Φ (g t) ∈ S := fun t => hΦS _ (hg0 t)
    have hGγ : ∀ t, G (Φ (g t)) = g t := fun t => hGΦ _ (hg1 t)
    have hγsm : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (Φ ∘ g) t := fun t =>
      (hΦ _ (hg0 t)).comp t (contMDiff_iff_contDiff.2 hg).contMDiffAt
    have hIcc : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
    refine ⟨Φ ∘ g, fun t => hγsm t, ?_, ?_, hγS, ?_, ?_, ?_⟩
    · intro t _ h0
      have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) G (Φ (g t)) :=
        (hG.contMDiffAt (hO.mem_nhds (hSO (hγS t)))).mdifferentiableAt (by simp)
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I (Φ ∘ g) t := (hγsm t).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp t hGd hγd
      have heq : G ∘ (Φ ∘ g) = g := funext hGγ
      rw [heq, mfderiv_eq_fderiv] at hcomp
      have h1 : fderiv ℝ g t 1 = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) G (Φ (g t))
          (mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ g) t 1) := by
        exact DFunLike.congr_fun hcomp 1
      have h2 : mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ g) t 1 = 0 := h0
      rw [h2, map_zero] at h1
      apply hgd t
      rw [← fderiv_apply_one_eq_deriv]
      exact h1
    · intro s hs t ht hst
      apply hginj (hIcc hs) (hIcc ht)
      have := congrArg G hst
      simpa only [Function.comp_apply, hGγ] using this
    · intro t ht
      constructor
      · intro hT
        by_cases h1 : (Φ ∘ g) t = x₁
        · left
          apply hginj (hIcc ht) (by norm_num)
          rw [hgm1, ← hGγ t]
          exact congrArg G h1
        by_cases h2 : (Φ ∘ g) t = x₂
        · right
          apply hginj (hIcc ht) (by norm_num)
          rw [hgp1, ← hGγ t]
          exact congrArg G h2
        exfalso
        rcases hST _ (hγS t) hT with h | h | h
        · exact h1 h
        · exact h2 h
        apply hgS t (hIcc ht)
        rw [← hGγ t, hS', Finset.mem_image]
        exact ⟨Φ (g t), (Set.Finite.mem_toFinset _).2 ⟨⟨h, hγS t⟩, h1, h2⟩, rfl⟩
      · rintro (h | h)
        · subst h; simp only [Function.comp_apply, hgm1, hG1.2]; exact hx₁T
        · subst h; simp only [Function.comp_apply, hgp1, hG2.2]; exact hx₂T
    · simp only [Function.comp_apply, hgm1, hG1.2]
    · simp only [Function.comp_apply, hgp1, hG2.2]
  have arcSL : ∀ (m : ℕ) (γ : ℝ → M) (t₀ : ℝ) (φ : (Fin m → ℝ) → M) (U : Set (Fin m → ℝ))
      (Ψ : M → (Fin m → ℝ)) (O W : Set M) (π : Fin m → Prop) (S T : Set M) (ρ₁ : ℝ),
      IsOpen U → (0 : Fin m → ℝ) ∈ U → ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ U →
      (∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ y)) → InjOn φ U →
      IsOpen O → φ 0 ∈ O → ContMDiffOn I 𝓘(ℝ, Fin m → ℝ) ∞ Ψ O → (∀ y ∈ U, Ψ (φ y) = y) →
      IsOpen W → φ 0 ∈ W → W ∩ S ⊆ φ '' U →
      (∀ y ∈ U, φ y ∈ S ↔ ∀ j, π j → y j = 0) → (∀ y ∈ U, φ y ∈ T ↔ ∀ j, ¬ π j → y j = 0) →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t 1 ≠ 0) →
      InjOn γ (Icc (-1) 1) → (∀ t, γ t ∈ S) → (∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ T ↔ t = -1 ∨ t = 1) →
      (t₀ = -1 ∨ t₀ = 1) → γ t₀ = φ 0 → 0 < ρ₁ →
      ∃ (γ' : ℝ → M) (a : Fin m → ℝ) (δ : ℝ), ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ' t 1 ≠ 0) ∧
        InjOn γ' (Icc (-1) 1) ∧ (∀ t, γ' t ∈ S) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, γ' t ∈ T ↔ t = -1 ∨ t = 1) ∧
        a ≠ 0 ∧ (∀ j, π j → a j = 0) ∧ 0 < δ ∧ 2 * δ ≤ ρ₁ ∧
        (∀ t, |t - t₀| < δ → (t - t₀) • a ∈ U ∧ γ' t = φ ((t - t₀) • a)) ∧
        (∀ t, ρ₁ ≤ |t - t₀| → γ' t = γ t) := by
    clear hφ₁ hφ₂ hfin hne hw₁ hw₂ hc₁ hc₂ hv hkp hkq h6 hℓ hℓn hf arcGL
    intro m γ t₀ φ U Ψ O W π S T ρ₁ hU h0U hφ himm hinj hO hφO hΨ hΨφ hW hφW hWS hPS hQT hγ hγimm
      hγinj hγS hγT ht₀ hγt₀ hρ₁
    classical
    have ht₀I : t₀ ∈ Icc (-1 : ℝ) 1 := by rcases ht₀ with h | h <;> subst h <;> norm_num
    have hOpen : ∀ r : ℝ, IsOpen {t : ℝ | |t - t₀| < r} := fun r =>
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hOpen' : ∀ r : ℝ, IsOpen {t : ℝ | r < |t - t₀|} := fun r =>
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hself : ∀ r : ℝ, 0 < r → |t₀ - t₀| < r := fun r hr => by simpa using hr
    obtain ⟨r₀, hr₀, hr₀sub⟩ : ∃ r₀ > 0, ∀ t, |t - t₀| < r₀ → γ t ∈ O ∩ W := by
      have hopen : IsOpen (γ ⁻¹' (O ∩ W)) := (hO.inter hW).preimage hγ.continuous
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen t₀
        (by rw [mem_preimage, hγt₀]; exact ⟨hφO, hφW⟩)
      exact ⟨r, hr, fun t ht => hball (by rw [Metric.mem_ball, Real.dist_eq]; exact ht)⟩
    set α : ℝ → (Fin m → ℝ) := fun t => Ψ (γ t) with hαdef
    have hα1 : ∀ t, |t - t₀| < r₀ → ContDiffAt ℝ ∞ α t := by
      intro t ht
      have h1 : ContMDiffAt I 𝓘(ℝ, Fin m → ℝ) ∞ Ψ (γ t) :=
        hΨ.contMDiffAt (hO.mem_nhds (hr₀sub t ht).1)
      exact contMDiffAt_iff_contDiffAt.1 (h1.comp t (hγ t))
    have hα2 : ∀ t, |t - t₀| < r₀ → α t ∈ U ∧ γ t = φ (α t) ∧ ∀ j, π j → α t j = 0 := by
      intro t ht
      obtain ⟨y, hyU, hy⟩ := hWS ⟨(hr₀sub t ht).2, hγS t⟩
      have hαy : α t = y := by simp only [hαdef, ← hy, hΨφ y hyU]
      rw [hαy]
      exact ⟨hyU, hy.symm, (hPS y hyU).1 (by rw [hy]; exact hγS t)⟩
    have hα0 : α t₀ = 0 := by simp only [hαdef, hγt₀, hΨφ 0 h0U]
    obtain ⟨a, ha_def⟩ : ∃ a, a = deriv α t₀ := ⟨_, rfl⟩
    have hαd : ∀ t, |t - t₀| < r₀ → HasDerivAt α (deriv α t) t := fun t ht =>
      ((hα1 t ht).differentiableAt (by simp)).hasDerivAt
    have haP : ∀ j, π j → a j = 0 := by
      intro j hj
      have h1 : HasDerivAt (fun t => α t j) (a j) t₀ := by
        rw [ha_def]; exact (hasDerivAt_pi.1 (hαd t₀ (hself r₀ hr₀))) j
      have hev : (fun t => α t j) =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
        filter_upwards [(hOpen r₀).mem_nhds (hself r₀ hr₀)] with t ht
        exact (hα2 t ht).2.2 j hj
      have h2 : HasDerivAt (fun t => α t j) 0 t₀ :=
        (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev
      exact h1.unique h2
    have hmf : ∀ (β : ℝ → Fin m → ℝ) (g : ℝ → M) (t : ℝ) (v : Fin m → ℝ), β t ∈ U →
        g =ᶠ[𝓝 t] (fun s => φ (β s)) → HasDerivAt β v t →
        mfderiv 𝓘(ℝ, ℝ) I g t 1 = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (β t) v := by
      intro β g t v hβU hev hβd
      rw [hev.mfderiv_eq]
      have hφd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I φ (β t) :=
        (hφ.contMDiffAt (hU.mem_nhds hβU)).mdifferentiableAt (by simp)
      have hβd' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin m → ℝ) β t :=
        mdifferentiableAt_iff_differentiableAt.2 hβd.differentiableAt
      have hc := mfderiv_comp t hφd hβd'
      change mfderiv 𝓘(ℝ, ℝ) I (φ ∘ β) t 1 = _
      rw [hc, mfderiv_eq_fderiv, hβd.hasFDerivAt.fderiv]
      exact congrArg (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (β t)) (one_smul ℝ v)
    have ha0 : a ≠ 0 := by
      intro ha
      have hev : γ =ᶠ[𝓝 t₀] fun s => φ (α s) := by
        filter_upwards [(hOpen r₀).mem_nhds (hself r₀ hr₀)] with t ht
        exact (hα2 t ht).2.1
      have h := hmf α γ t₀ a (by rw [hα0]; exact h0U) hev (ha_def ▸ hαd t₀ (hself r₀ hr₀))
      subst ha
      exact hγimm t₀ ht₀I (h.trans (map_zero _))
    obtain ⟨bmp, hbmp⟩ : ∃ b : ContDiffBump (0 : ℝ), b.rIn = 1 ∧ b.rOut = 2 :=
      ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
    have hbC : ContDiff ℝ ∞ (bmp : ℝ → ℝ) := bmp.contDiff
    have hbD : Differentiable ℝ (bmp : ℝ → ℝ) := hbC.differentiable (by simp)
    obtain ⟨L, hL⟩ : ∃ L, ∀ s, ‖deriv (bmp : ℝ → ℝ) s‖ ≤ L :=
      (hbC.continuous_deriv (by simp)).bounded_above_of_compact_support bmp.hasCompactSupport.deriv
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    have hb1 : ∀ s : ℝ, |s| ≤ 1 → bmp s = 1 := fun s hs => bmp.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hbmp.1]; exact hs)
    have hb0 : ∀ s : ℝ, 2 ≤ |s| → bmp s = 0 := fun s hs => bmp.zero_of_le_dist
      (by rw [dist_zero_right, Real.norm_eq_abs, hbmp.2]; exact hs)
    have hbLip : ∀ s s' : ℝ, |bmp s - bmp s'| ≤ L * |s - s'| := by
      intro s s'
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := (bmp : ℝ → ℝ)) (s := univ)
        (fun x _ => hbD x) (fun x _ => hL x) convex_univ (mem_univ s') (mem_univ s)
      simpa [Real.norm_eq_abs] using this
    have hbd0 : ∀ s : ℝ, 2 < |s| → deriv (bmp : ℝ → ℝ) s = 0 := by
      intro s hs
      have hev : (bmp : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        have : {u : ℝ | 2 < |u|} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_abs).mem_nhds hs
        filter_upwards [this] with u hu
        exact hb0 u hu.le
      rw [hev.deriv_eq]
      exact deriv_const s 0
    set A := ‖a‖ with hA
    have hApos : 0 < A := norm_pos_iff.2 ha0
    set η := A / (4 * (1 + 2 * L)) with hη
    have h4L : (0 : ℝ) < 4 * (1 + 2 * L) := by linarith only [hL0]
    have hηpos : 0 < η := div_pos hApos h4L
    have hηL : η + 2 * L * η = A / 4 := by
      have h2 : η * (4 * (1 + 2 * L)) = A := div_mul_cancel₀ A h4L.ne'
      linarith only [h2]
    have hαcont : ContinuousAt (deriv α) t₀ := by
      have hon : ContDiffOn ℝ ∞ α {t | |t - t₀| < r₀} := fun t ht => (hα1 t ht).contDiffWithinAt
      exact (hon.continuousOn_deriv_of_isOpen (hOpen r₀) (by simp)).continuousAt
        ((hOpen r₀).mem_nhds (hself r₀ hr₀))
    obtain ⟨r', hr', hr'd⟩ := Metric.continuousAt_iff.1 hαcont η hηpos
    set r₁ := min r₀ r' with hr₁def
    have hr₁ : 0 < r₁ := lt_min hr₀ hr'
    have hr₁r₀ : ∀ t, |t - t₀| < r₁ → |t - t₀| < r₀ := fun t ht => lt_of_lt_of_le ht (min_le_left _ _)
    have hr₁d : ∀ t, |t - t₀| < r₁ → ‖deriv α t - a‖ ≤ η := by
      intro t ht
      have := hr'd (show dist t t₀ < r' by
        rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _))
      rw [dist_eq_norm, ← ha_def] at this
      exact this.le
    set rr : ℝ → (Fin m → ℝ) := fun t => α t - (t - t₀) • a with hrr
    have hrrd : ∀ t, |t - t₀| < r₀ → HasDerivAt rr (deriv α t - a) t := by
      intro t ht
      have h := (hαd t ht).sub (((hasDerivAt_id t).sub_const t₀).smul_const a)
      rw [one_smul] at h
      exact h
    have hrr0 : rr t₀ = 0 := by simp [hrr, hα0]
    have hball : {u : ℝ | |u - t₀| < r₁} = Metric.ball t₀ r₁ := by
      ext u; simp [Metric.mem_ball, Real.dist_eq]
    have hrrLip : ∀ s t, |s - t₀| < r₁ → |t - t₀| < r₁ → ‖rr t - rr s‖ ≤ η * |t - s| := by
      intro s t hs ht
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := rr) (s := {u : ℝ | |u - t₀| < r₁})
        (C := η) (fun x hx => (hrrd x (hr₁r₀ x hx)).differentiableAt)
        (fun x hx => by rw [(hrrd x (hr₁r₀ x hx)).deriv]; exact hr₁d x hx)
        (by rw [hball]; exact convex_ball t₀ r₁) hs ht
      simpa [Real.norm_eq_abs] using this
    have hrrb : ∀ t, |t - t₀| < r₁ → ‖rr t‖ ≤ η * |t - t₀| := fun t ht => by
      have := hrrLip t₀ t (hself r₁ hr₁) ht
      rwa [hrr0, sub_zero] at this
    set K := γ '' (Icc (-1 : ℝ) 1 ∩ {t | r₁ ≤ |t - t₀|}) with hK
    have hKc : IsCompact K :=
      (isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const)))).image hγ.continuous
    have h0K : φ 0 ∉ K := by
      rintro ⟨t, ⟨htI, htr⟩, hγt⟩
      have := hγinj htI ht₀I (hγt.trans hγt₀.symm)
      subst this
      simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at htr
      linarith only [htr, hr₁]
    obtain ⟨rs, hrs, hrsU⟩ : ∃ rs > 0, Metric.ball (0 : Fin m → ℝ) rs ⊆ U ∩ φ ⁻¹' Kᶜ := by
      have h1 : U ∩ φ ⁻¹' Kᶜ ∈ 𝓝 (0 : Fin m → ℝ) := Filter.inter_mem (hU.mem_nhds h0U)
        ((hφ.continuousOn.continuousAt (hU.mem_nhds h0U)).preimage_mem_nhds
          (hKc.isClosed.isOpen_compl.mem_nhds h0K))
      exact Metric.mem_nhds_iff.1 h1
    set ρ := min (min (r₁ / 4) (ρ₁ / 2)) (min (rs / (4 * (A + η))) (1 / 2)) with hρ
    have hρpos : 0 < ρ := lt_min (lt_min (div_pos hr₁ four_pos) (div_pos hρ₁ two_pos))
      (lt_min (div_pos hrs (mul_pos four_pos (add_pos hApos hηpos))) (by norm_num))
    have hρr₁ : ρ ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hρρ₁ : ρ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hρrs : ρ ≤ rs / (4 * (A + η)) := (min_le_right _ _).trans (min_le_left _ _)
    have hρ1 : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hρr₁' : 2 * ρ < r₁ := by linarith only [hρr₁, hr₁]
    have hρr₁'' : ρ < r₁ := by linarith only [hρr₁, hr₁]
    set lam : ℝ → ℝ := fun t => 1 - bmp ((t - t₀) / ρ) with hlam
    have hlam0 : ∀ t, |t - t₀| ≤ ρ → lam t = 0 := by
      intro t ht
      simp only [hlam]
      rw [hb1, sub_self]
      rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
      exact ht
    have hlam1 : ∀ t, 2 * ρ ≤ |t - t₀| → lam t = 1 := by
      intro t ht
      simp only [hlam]
      rw [hb0, sub_zero]
      rw [abs_div, abs_of_pos hρpos, le_div_iff₀ hρpos]
      exact ht
    have hlamb : ∀ t, 0 ≤ lam t ∧ lam t ≤ 1 := fun t =>
      ⟨by simp only [hlam]; linarith only [bmp.le_one (x := (t - t₀) / ρ)],
       by simp only [hlam]; linarith only [bmp.nonneg (x := (t - t₀) / ρ)]⟩
    have hlamLip : ∀ s t, |lam t - lam s| ≤ L / ρ * |t - s| := by
      intro s t
      simp only [hlam]
      have h := hbLip ((s - t₀) / ρ) ((t - t₀) / ρ)
      have e1 : 1 - bmp ((t - t₀) / ρ) - (1 - bmp ((s - t₀) / ρ)) =
          bmp ((s - t₀) / ρ) - bmp ((t - t₀) / ρ) := by ring
      have e2 : (s - t₀) / ρ - (t - t₀) / ρ = -(t - s) / ρ := by ring
      rw [e1]
      rw [e2, abs_div, abs_neg, abs_of_pos hρpos] at h
      calc _ ≤ L * (|t - s| / ρ) := h
        _ = L / ρ * |t - s| := by ring
    set lamd : ℝ → ℝ := fun t => -(deriv (bmp : ℝ → ℝ) ((t - t₀) / ρ) * (1 / ρ)) with hlamd_def
    have hlamd : ∀ t, HasDerivAt lam (lamd t) t := by
      intro t
      have hb : HasDerivAt (bmp : ℝ → ℝ) (deriv (bmp : ℝ → ℝ) ((t - t₀) / ρ)) ((t - t₀) / ρ) :=
        (hbD _).hasDerivAt
      have hin : HasDerivAt (fun t => (t - t₀) / ρ) (1 / ρ) t :=
        ((hasDerivAt_id t).sub_const t₀).div_const ρ
      exact (hb.comp t hin).const_sub 1
    have hlamdb : ∀ t, |lamd t| ≤ L / ρ := by
      intro t
      simp only [hlamd_def, abs_neg, abs_mul, one_div, abs_inv, abs_of_pos hρpos]
      have := hL ((t - t₀) / ρ)
      rw [Real.norm_eq_abs] at this
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hρpos.le)
    have hlamd0 : ∀ t, 2 * ρ < |t - t₀| → lamd t = 0 := by
      intro t ht
      simp only [hlamd_def]
      rw [hbd0, zero_mul, neg_zero]
      rw [abs_div, abs_of_pos hρpos, lt_div_iff₀ hρpos]
      exact ht
    have hlamC : ContDiff ℝ ∞ lam :=
      contDiff_const.sub (hbC.comp ((contDiff_id.sub contDiff_const).div_const ρ))
    set β : ℝ → (Fin m → ℝ) := fun t => (t - t₀) • a + lam t • rr t with hβ
    have hβP : ∀ t, |t - t₀| < r₀ → ∀ j, π j → β t j = 0 := by
      intro t ht j hj
      simp only [hβ, hrr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, haP j hj,
        (hα2 t ht).2.2 j hj]
      ring
    have hβρ : ∀ t, |t - t₀| ≤ ρ → β t = (t - t₀) • a := by
      intro t ht
      simp only [hβ, hlam0 t ht, zero_smul, add_zero]
    have hβα : ∀ t, 2 * ρ ≤ |t - t₀| → β t = α t := by
      intro t ht
      simp only [hβ, hlam1 t ht, one_smul, hrr]
      abel
    have hkey : ∀ s t, |s - t₀| < 2 * ρ → |t - t₀| < r₁ → 3 * A / 4 * |t - s| ≤ ‖β t - β s‖ := by
      intro s t hs ht
      have hs' : |s - t₀| < r₁ := lt_trans hs hρr₁'
      have e1 : β t - β s = (t - s) • a + (lam t • (rr t - rr s) + (lam t - lam s) • rr s) := by
        simp only [hβ, smul_sub, sub_smul]
        abel
      have b1 : ‖lam t • (rr t - rr s)‖ ≤ η * |t - s| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlamb t).1]
        calc lam t * ‖rr t - rr s‖ ≤ 1 * (η * |t - s|) :=
              mul_le_mul (hlamb t).2 (hrrLip s t hs' ht) (norm_nonneg _) zero_le_one
          _ = η * |t - s| := one_mul _
      have b2 : ‖(lam t - lam s) • rr s‖ ≤ 2 * L * η * |t - s| := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖rr s‖ ≤ η * (2 * ρ) :=
          (hrrb s hs').trans (mul_le_mul_of_nonneg_left hs.le hηpos.le)
        calc |lam t - lam s| * ‖rr s‖ ≤ (L / ρ * |t - s|) * (η * (2 * ρ)) :=
              mul_le_mul (hlamLip s t) h1 (norm_nonneg _)
                (mul_nonneg (div_nonneg hL0 hρpos.le) (abs_nonneg _))
          _ = 2 * L * η * |t - s| := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hρpos.ne']; ring
      have hna : ‖(t - s) • a‖ = |t - s| * A := by rw [norm_smul, Real.norm_eq_abs]
      have tri : ‖(t - s) • a‖ ≤ ‖β t - β s‖ +
          ‖lam t • (rr t - rr s) + (lam t - lam s) • rr s‖ := by
        rw [e1]
        calc ‖(t - s) • a‖ = ‖((t - s) • a + (lam t • (rr t - rr s) + (lam t - lam s) • rr s)) -
              (lam t • (rr t - rr s) + (lam t - lam s) • rr s)‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      have tri2 := norm_add_le (lam t • (rr t - rr s)) ((lam t - lam s) • rr s)
      have hts : 0 ≤ |t - s| := abs_nonneg _
      have e3 : η * |t - s| + 2 * L * η * |t - s| = A / 4 * |t - s| := by
        rw [← hηL]; ring
      linarith only [hna, tri, tri2, b1, b2, e3]
    have hβsmall : ∀ s, |s - t₀| < 2 * ρ → ‖β s‖ < rs := by
      intro s hs
      have hs' : |s - t₀| < r₁ := lt_trans hs hρr₁'
      have h1 : ‖β s‖ ≤ |s - t₀| * A + 1 * (η * |s - t₀|) := by
        calc ‖β s‖ ≤ ‖(s - t₀) • a‖ + ‖lam s • rr s‖ := norm_add_le _ _
          _ ≤ |s - t₀| * A + 1 * (η * |s - t₀|) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hlamb s).1]
            exact add_le_add le_rfl (mul_le_mul (hlamb s).2 (hrrb s hs') (norm_nonneg _) zero_le_one)
      have hAη : 0 < A + η := add_pos hApos hηpos
      have h2 : (A + η) * (2 * ρ) ≤ rs / 2 := by
        have := (le_div_iff₀ (mul_pos four_pos hAη)).1 hρrs
        linarith only [this]
      have h3 : (A + η) * |s - t₀| < (A + η) * (2 * ρ) := mul_lt_mul_of_pos_left hs hAη
      linarith only [h1, h2, h3, hrs]
    have hβU : ∀ t, |t - t₀| < r₁ → β t ∈ U := by
      intro t ht
      by_cases hE : |t - t₀| < 2 * ρ
      · exact (hrsU (mem_ball_zero_iff.2 (hβsmall t hE))).1
      · rw [hβα t (not_lt.1 hE)]
        exact (hα2 t (hr₁r₀ t ht)).1
    have hβd : ∀ t, |t - t₀| < r₀ →
        HasDerivAt β (a + (lam t • (deriv α t - a) + lamd t • rr t)) t := by
      intro t ht
      have h1 := ((hasDerivAt_id t).sub_const t₀).smul_const a
      rw [one_smul] at h1
      exact h1.add ((hlamd t).smul (hrrd t ht))
    have hβne : ∀ t, |t - t₀| < r₁ → a + (lam t • (deriv α t - a) + lamd t • rr t) ≠ 0 := by
      intro t ht h0
      have hb : ‖lam t • (deriv α t - a) + lamd t • rr t‖ ≤ A / 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hlamb t).1]
        have h1 : lam t * ‖deriv α t - a‖ ≤ η :=
          (mul_le_mul (hlamb t).2 (hr₁d t ht) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        have h2 : |lamd t| * ‖rr t‖ ≤ 2 * L * η := by
          by_cases hE : 2 * ρ < |t - t₀|
          · rw [hlamd0 t hE, abs_zero, zero_mul]
            exact mul_nonneg (mul_nonneg zero_le_two hL0) hηpos.le
          · have hr : ‖rr t‖ ≤ η * (2 * ρ) :=
              (hrrb t ht).trans (mul_le_mul_of_nonneg_left (not_lt.1 hE) hηpos.le)
            calc |lamd t| * ‖rr t‖ ≤ L / ρ * (η * (2 * ρ)) :=
                  mul_le_mul (hlamdb t) hr (norm_nonneg _) (div_nonneg hL0 hρpos.le)
              _ = 2 * L * η := by
                rw [div_mul_eq_mul_div, div_eq_iff hρpos.ne']; ring
        linarith only [h1, h2, hηL]
      have : a = -(lam t • (deriv α t - a) + lamd t • rr t) := eq_neg_of_add_eq_zero_left h0
      have hn : A ≤ A / 4 := by
        calc A = ‖a‖ := rfl
          _ = ‖-(lam t • (deriv α t - a) + lamd t • rr t)‖ := by rw [← this]
          _ ≤ A / 4 := by rw [norm_neg]; exact hb
      linarith only [hn, hApos]
    have hβsm : ∀ t, |t - t₀| < r₀ → ContDiffAt ℝ ∞ β t := by
      intro t ht
      have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => (t - t₀) • a) t :=
        (contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const
      exact hlin.add (hlamC.contDiffAt.smul ((hα1 t ht).sub hlin))
    set γ' : ℝ → M := fun t => if |t - t₀| < 2 * ρ then φ (β t) else γ t with hγ'
    have hγ'1 : ∀ t, |t - t₀| < r₁ → γ' t = φ (β t) := by
      intro t ht
      simp only [hγ']
      split_ifs with h
      · rfl
      · rw [(hα2 t (hr₁r₀ t ht)).2.1, hβα t (not_lt.1 h)]
    have hγ'2 : ∀ t, 2 * ρ ≤ |t - t₀| → γ' t = γ t := by
      intro t ht
      simp only [hγ', not_lt.2 ht, ↓reduceIte]
    have hev1 : ∀ t, |t - t₀| < r₁ → γ' =ᶠ[𝓝 t] fun s => φ (β s) := by
      intro t ht
      filter_upwards [(hOpen r₁).mem_nhds ht] with s hs
      exact hγ'1 s hs
    have hev2 : ∀ t, 2 * ρ < |t - t₀| → γ' =ᶠ[𝓝 t] γ := by
      intro t ht
      filter_upwards [(hOpen' (2 * ρ)).mem_nhds ht] with s hs
      exact hγ'2 s (le_of_lt hs)
    have hγ'sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' := by
      intro t
      by_cases ht : |t - t₀| < r₁
      · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev1 t ht)
        exact (hφ.contMDiffAt (hU.mem_nhds (hβU t ht))).comp t
          (contMDiffAt_iff_contDiffAt.2 (hβsm t (hr₁r₀ t ht)))
      · exact (hγ t).congr_of_eventuallyEq (hev2 t (lt_of_lt_of_le hρr₁' (not_lt.1 ht)))
    have hγ'imm : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ' t 1 ≠ 0 := by
      intro t htI
      by_cases ht : |t - t₀| < r₁
      · rw [hmf β γ' t _ (hβU t ht) (hev1 t ht) (hβd t (hr₁r₀ t ht))]
        intro h0
        exact hβne t ht (himm (β t) (hβU t ht) (h0.trans (map_zero _).symm))
      · rw [(hev2 t (lt_of_lt_of_le hρr₁' (not_lt.1 ht))).mfderiv_eq]
        exact hγimm t htI
    have hβinj : ∀ s t, |s - t₀| < 2 * ρ → |t - t₀| < r₁ → β t = β s → t = s := by
      intro s t hs ht h
      have h1 := hkey s t hs ht
      rw [h, sub_self, norm_zero] at h1
      have h2 : |t - s| ≤ 0 := by
        by_contra h2
        have := mul_pos (by linarith only [hApos] : (0 : ℝ) < 3 * A / 4) (lt_of_not_ge h2)
        linarith only [this, h1]
      have h3 := abs_nonpos_iff.1 h2
      linarith only [h3]
    have hγ'inj : InjOn γ' (Icc (-1) 1) := by
      have main : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |s - t₀| < 2 * ρ →
          γ' s = γ' t → s = t := by
        intro s hs t ht hsE hst
        have hsr₁ : |s - t₀| < r₁ := lt_trans hsE hρr₁'
        by_cases htr : |t - t₀| < r₁
        · rw [hγ'1 s hsr₁, hγ'1 t htr] at hst
          exact (hβinj s t hsE htr (hinj (hβU t htr) (hβU s hsr₁) hst.symm)).symm
        · exfalso
          have htK : γ t ∈ K := ⟨t, ⟨ht, not_lt.1 htr⟩, rfl⟩
          have hγ't : γ' t = γ t := hγ'2 t (lt_of_lt_of_le hρr₁' (not_lt.1 htr)).le
          have hsK := (hrsU (mem_ball_zero_iff.2 (hβsmall s hsE))).2
          rw [hγ'1 s hsr₁, hγ't] at hst
          exact hsK (hst ▸ htK)
      intro s hs t ht hst
      by_cases hsE : |s - t₀| < 2 * ρ
      · exact main s hs t ht hsE hst
      by_cases htE : |t - t₀| < 2 * ρ
      · exact (main t ht s hs htE hst.symm).symm
      · rw [hγ'2 s (not_lt.1 hsE), hγ'2 t (not_lt.1 htE)] at hst
        exact hγinj hs ht hst
    have hγ'S : ∀ t, γ' t ∈ S := by
      intro t
      by_cases ht : |t - t₀| < r₁
      · rw [hγ'1 t ht]
        exact (hPS _ (hβU t ht)).2 (hβP t (hr₁r₀ t ht))
      · rw [hγ'2 t (lt_of_lt_of_le hρr₁' (not_lt.1 ht)).le]
        exact hγS t
    have hβt₀ : β t₀ = 0 := by
      rw [hβρ t₀ (by rw [sub_self, abs_zero]; exact hρpos.le), sub_self, zero_smul]
    have hγ'T : ∀ t ∈ Icc (-1 : ℝ) 1, γ' t ∈ T ↔ t = -1 ∨ t = 1 := by
      intro t htI
      by_cases hE : |t - t₀| < 2 * ρ
      · have htr : |t - t₀| < r₁ := lt_trans hE hρr₁'
        rw [hγ'1 t htr, hQT _ (hβU t htr)]
        constructor
        · intro hQ
          have hβ0 : β t = 0 := by
            funext j
            by_cases hj : π j
            · exact hβP t (hr₁r₀ t htr) j hj
            · exact hQ j hj
          have := hβinj t₀ t (hself (2 * ρ) (by linarith only [hρpos])) htr (hβ0.trans hβt₀.symm)
          rw [this]
          exact ht₀
        · intro h
          have htt₀ : t = t₀ := by
            rcases h with h | h <;> rcases ht₀ with h' | h' <;> rw [h, h'] at hE ⊢ <;>
              norm_num at hE ⊢ <;> linarith only [hE, hρ1]
          rw [htt₀, hβt₀]
          intro j _
          rfl
      · rw [hγ'2 t (not_lt.1 hE)]
        exact hγT t htI
    refine ⟨γ', a, ρ, hγ'sm, hγ'imm, hγ'inj, hγ'S, hγ'T, ha0, haP, hρpos, by linarith only [hρρ₁], ?_, ?_⟩
    · intro t ht
      have h1 : |t - t₀| ≤ ρ := ht.le
      have htr : |t - t₀| < r₁ := lt_trans ht hρr₁''
      refine ⟨?_, ?_⟩
      · rw [← hβρ t h1]
        exact hβU t htr
      · rw [hγ'1 t htr, hβρ t h1]
    · intro t ht
      exact hγ'2 t (le_trans (by linarith only [hρρ₁]) ht)
  classical
  obtain ⟨hε, -, -, hrmp, hrmq, -, hfree⟩ := hv
  have hRp : 2 * ε < (D.chart p hp).R ^ 2 := by
    have h1 := pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2
    linarith only [h1, hrmp, hε]
  have hRq : 2 * ε < (D.chart q hq).R ^ 2 := by
    have h1 := pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2
    linarith only [h1, hrmq, hε]
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hac : a ≤ c := by linarith only [hfp.1, hc₁, hε]
  have hcb : c ≤ b := by linarith only [hfq.2, hc₂, hε]
  have hSLlev : D.leftSphere q hq ε c ⊆ f ⁻¹' {c} :=
    D.leftSphere_subset_level hf q hq hRq.le ⟨hac, hcb⟩ (fun y hy x hx => hfree y
      (by rw [uIcc_of_ge hc₂.le] at hy; exact ⟨by linarith only [hy.1, hc₁], hy.2⟩) x hx)
  have hSRlev : D.rightSphere p hp ε c ⊆ f ⁻¹' {c} :=
    D.rightSphere_subset_level hf p hp hRp.le ⟨hac, hcb⟩ (fun y hy x hx => hfree y
      (by rw [uIcc_of_le hc₁.le] at hy; exact ⟨hy.1, by linarith only [hy.2, hc₂]⟩) x hx)
  obtain ⟨OL, hOL, hSLOL, hψL, -⟩ := leftCoord_submersion hf D hq hε
    (by linarith only [hrmq, hε]) hac hc₂.le
    (fun y hy x hx => hfree y ⟨by linarith only [hy.1, hc₁], hy.2⟩ x hx)
  obtain ⟨OR, hOR, hSROR, hψR, -⟩ := rightCoord_submersion hf D hp hε
    (by linarith only [hrmp, hε]) hc₁.le hcb
    (fun y hy x hx => hfree y ⟨hy.1, by linarith only [hy.2, hc₂]⟩ x hx)
  set Ψ : M → (Fin (n - 1) → ℝ) := fun z j =>
    if h : (j : ℕ) < ℓ then D.rightCoord p hp ε z ⟨j, by omega⟩
    else D.leftCoord q hq ε z ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ with hΨ
  have hΨsm : ContMDiffOn I 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ Ψ (OL ∩ OR) := by
    refine contMDiffOn_pi_module_iff.2 fun j => ?_
    by_cases h : (j : ℕ) < ℓ
    · have e : (fun z => Ψ z j) = fun z => D.rightCoord p hp ε z ⟨j, by omega⟩ := by
        funext z; simp only [hΨ, h, ↓reduceDIte]
      rw [e]
      exact (EuclideanSpace.proj (⟨j, by omega⟩ : Fin (D.chart p hp).k)).contMDiff.comp_contMDiffOn
        (hψR.mono inter_subset_right)
    · have e : (fun z => Ψ z j) = fun z => D.leftCoord q hq ε z
          ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ := by
        funext z; simp only [hΨ, h, ↓reduceDIte]
      rw [e]
      exact (EuclideanSpace.proj (⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ :
        Fin (n - (D.chart q hq).k))).contMDiff.comp_contMDiffOn (hψL.mono inter_subset_left)
  have hcoord : ∀ (y : Fin (n - 1) → ℝ) (j : Fin (n - 1)), coordN y j = y j := by
    intro y j
    simp [coordN, j.isLt]
  have hconv : ∀ (y : Fin (n - 1) → ℝ) (P : ℕ → Prop),
      (∀ j : ℕ, P j → coordN y j = 0) ↔ (∀ j : Fin (n - 1), P j → y j = 0) := by
    intro y P
    constructor
    · intro h j hj
      rw [← hcoord y j]
      exact h j hj
    · intro h j hj
      by_cases hj' : j < n - 1
      · have := h ⟨j, hj'⟩ hj
        simpa [coordN, hj'] using this
      · simp [coordN, hj']
  have hΨφ : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ y ∈ U, Ψ (φ y) = y := by
    intro x U φ hφ y hy
    funext j
    by_cases h : (j : ℕ) < ℓ
    · simp only [hΨ, h, ↓reduceDIte]
      rw [hφ.coordR y hy, hcoord]
    · simp only [hΨ, h, ↓reduceDIte]
      rw [hφ.coordL y hy]
      have e : ℓ + ((j : ℕ) - ℓ) = j := by omega
      rw [e, hcoord]
  have hs2 : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by linarith only [hε])
  have hφ0 : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ →
        φ 0 ∈ D.leftSphere q hq ε c ∧ φ 0 ∈ D.rightSphere p hp ε c := by
    intro x U φ hφ
    exact ⟨(hφ.memL 0 hφ.zero_mem).2 (fun j _ => by simp [coordN]),
      (hφ.memR 0 hφ.zero_mem).2 (fun j _ => by simp [coordN])⟩
  have hx₁ := hφ₁.center
  have hx₂ := hφ₂.center
  have hw₁' : w₁ ∈ D.sardDom p hq ε c ε hp ∧ ‖w₁‖ = 1 ∧ D.sardMap p hq ε c ε hp w₁ = 0 := hw₁
  have hw₂' : w₂ ∈ D.sardDom p hq ε c ε hp ∧ ‖w₂‖ = 1 ∧ D.sardMap p hq ε c ε hp w₂ = 0 := hw₂
  have hw₁0 : w₁ ≠ 0 := hw₁'.1.1
  have hw₂0 : w₂ ≠ 0 := hw₂'.1.1
  set ΦL : EuclideanSpace ℝ (Fin (D.chart q hq).k) → M := fun v =>
    D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε
      ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v))) with hΦL
  set GLf : M → EuclideanSpace ℝ (Fin (D.chart q hq).k) := fun z =>
    (Real.sqrt (2 * ε))⁻¹ • negPart (D.chart q hq).hk
      ((D.chart q hq).χ.symm (D.flow (c - (f q - ε)) z)) with hGLf
  have hflowL : ∀ z : M, D.flow (c - (f q - ε)) (D.flow (f q - ε - c) z) = z := by
    intro z
    rw [D.flow_flow, show f q - ε - c + (c - (f q - ε)) = 0 by ring, D.flow_zero]
  have hΦLsm : ∀ v : EuclideanSpace ℝ (Fin (D.chart q hq).k), v ≠ 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) I ∞ ΦL v := by
    intro v hv
    have hw : (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v ≠ 0 := by
      intro h; exact hv ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).map_eq_zero_iff.1 h)
    have h1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (D.chart q hq).k) =>
        (D.chart q hq).sphereParam ε ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v)) v :=
      ((D.chart q hq).contDiffAt_sphereParam ε hw).comp v
        (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).contDiff.contDiffAt
    have h2 := (D.chart q hq).contMDiffAt_chart ((D.chart q hq).mem_ball_of_le
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq.le hw))
    exact ((D.contMDiff_flow _) _).comp v (h2.comp v (contMDiffAt_iff_contDiffAt.2 h1))
  have hΦLS : ∀ v : EuclideanSpace ℝ (Fin (D.chart q hq).k), v ≠ 0 →
      ΦL v ∈ D.leftSphere q hq ε c := by
    intro v hv
    have hw : (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v ≠ 0 := by
      intro h; exact hv ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).map_eq_zero_iff.1 h)
    exact ⟨_, ⟨_, (D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw, rfl⟩, rfl⟩
  have hOLo : IsOpen (D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R')) :=
    (D.chart q hq).isOpen_image_ball.preimage (D.continuous_flow _)
  have hSLO : D.leftSphere q hq ε c ⊆ D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R') := by
    intro z hz
    rw [D.mem_leftSphere_iff] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨y, (D.chart q hq).mem_ball_of_le
      ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq.le hy), hyz⟩
  have hGLsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) ∞ GLf
      (D.flow (c - (f q - ε)) ⁻¹' ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R')) := by
    intro z hz
    have h := ((((Real.sqrt (2 * ε))⁻¹ • ModelField.negPartL (D.chart q hq).hk).contMDiff
      (n := ∞)) _).comp z
      (((D.chart q hq).contMDiffAt_symm hz).comp z ((D.contMDiff_flow _) z))
    exact h.contMDiffWithinAt
  have hGΦL : ∀ v : EuclideanSpace ℝ (Fin (D.chart q hq).k), ‖v‖ = 1 → GLf (ΦL v) = v := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    have hw : (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v ≠ 0 := by
      intro h; exact hv0 ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).map_eq_zero_iff.1 h)
    have htoE : (D.chart q hq).toE ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v) = v :=
      (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).symm_apply_apply v
    simp only [hGLf, hΦL]
    rw [hflowL, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq.le hw)),
      (D.chart q hq).negPart_sphereParam, htoE, hv, div_one, smul_smul,
      inv_mul_cancel₀ hs2.ne', one_smul]
  have hΦGL : ∀ z ∈ D.leftSphere q hq ε c, ‖GLf z‖ = 1 ∧ ΦL (GLf z) = z := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyR := (D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq.le hy
    have hG : GLf (D.flow (f q - ε - c) ((D.chart q hq).χ y)) =
        (Real.sqrt (2 * ε))⁻¹ • negPart (D.chart q hq).hk y := by
      simp only [hGLf]
      rw [hflowL, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)]
    have hny : ‖negPart (D.chart q hq).hk y‖ = Real.sqrt (2 * ε) := by
      rw [← hy.2, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨?_, ?_⟩
    · rw [hG, norm_smul, hny, norm_inv, Real.norm_eq_abs, abs_of_pos hs2, inv_mul_cancel₀ hs2.ne']
    · rw [hG]
      simp only [hΦL]
      obtain ⟨hw0, hsp⟩ := (D.chart q hq).sphereParam_of_mem hε hy
      rw [map_smul, (D.chart q hq).sphereParam_smul ε (inv_pos.2 hs2) hw0, hsp]
  have hGx : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 →
      GLf (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))) =
        ‖(D.chart q hq).toE w‖⁻¹ • (D.chart q hq).toE w := by
    intro w hw
    have hn : 0 < ‖(D.chart q hq).toE w‖ := norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw)
    simp only [hGLf]
    rw [hflowL, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq.le hw)),
      (D.chart q hq).negPart_sphereParam, smul_smul]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs2.ne', one_mul]
  have hx₁₂ : D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁)) ≠
      D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂)) := by
    intro h
    have h' := congrArg GLf h
    rw [hGx w₁ hw₁0, hGx w₂ hw₂0] at h'
    apply hne
    have hc1 : 0 < ‖(D.chart q hq).toE w₁‖ := norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw₁0)
    have hc2 : 0 < ‖(D.chart q hq).toE w₂‖ := norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw₂0)
    have e1 : (D.chart q hq).toE w₁ = (‖(D.chart q hq).toE w₁‖ * ‖(D.chart q hq).toE w₂‖⁻¹) •
        (D.chart q hq).toE w₂ := by
      calc (D.chart q hq).toE w₁ = ‖(D.chart q hq).toE w₁‖ •
            (‖(D.chart q hq).toE w₁‖⁻¹ • (D.chart q hq).toE w₁) := by
            rw [smul_smul, mul_inv_cancel₀ hc1.ne', one_smul]
        _ = _ := by rw [h', smul_smul]
    have e2 : w₁ = (‖(D.chart q hq).toE w₁‖ * ‖(D.chart q hq).toE w₂‖⁻¹) • w₂ := by
      rw [← (D.chart q hq).toE_smul] at e1
      exact (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).symm.injective e1
    have hn := congrArg norm e2
    rw [norm_smul, hw₁'.2.1, hw₂'.2.1, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hc1 (inv_pos.2 hc2))] at hn
    rw [e2, ← hn, one_smul]
  set F : Set M := (fun w => D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)))
    '' D.sardZeros p hq ε c hp with hF
  have hFfin : F.Finite := hfin.image _
  have hLR : ∀ z ∈ D.leftSphere q hq ε c, z ∈ D.rightSphere p hp ε c → z ∈ F := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hzR
    obtain ⟨hw0, hsp⟩ := (D.chart q hq).sphereParam_of_mem hε hy
    set w' := (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) (negPart (D.chart q hq).hk y) with hw'
    have hn : 0 < ‖w'‖ := norm_pos_iff.2 hw0
    have hsp' : (D.chart q hq).sphereParam ε (‖w'‖⁻¹ • w') = y := by
      rw [(D.chart q hq).sphereParam_smul ε (inv_pos.2 hn) hw0, hsp]
    refine ⟨‖w'‖⁻¹ • w', ?_, ?_⟩
    · have hland : D.landing p hq ε c ε (‖w'‖⁻¹ • w') =
          D.flow (c - (f p + ε)) (D.flow (f q - ε - c) ((D.chart q hq).χ y)) := by
        simp only [GradientLikeStrip.landing]
        rw [hsp']
      rw [D.mem_rightSphere_iff] at hzR
      obtain ⟨yp, hyp, hypz⟩ := hzR
      have hypR : morseNorm n yp < (D.chart p hp).R := by
        have h1 := (D.chart p hp).morseNorm_sq_of_mem_rightModelSphere hyp
        exact lt_of_pow_lt_pow_left₀ 2 (D.chart p hp).R_pos.le (by rw [h1]; exact hRp)
      have hmem : ‖w'‖⁻¹ • w' ∈ D.sardDom p hq ε c ε hp ∧ ‖‖w'‖⁻¹ • w'‖ = 1 ∧
          D.sardMap p hq ε c ε hp (‖w'‖⁻¹ • w') = 0 := by
        refine ⟨⟨smul_ne_zero (inv_ne_zero hn.ne') hw0, ?_⟩, norm_smul_inv_norm hw0, ?_⟩
        · change D.landing p hq ε c ε (‖w'‖⁻¹ • w') ∈
            (D.chart p hp).χ '' {y | morseNorm n y < (D.chart p hp).R}
          rw [hland, ← hypz]
          exact ⟨yp, hypR, rfl⟩
        · change ModelField.scaledNegativePart (D.chart p hp).hk
            ((D.chart p hp).χ.symm (D.landing p hq ε c ε (‖w'‖⁻¹ • w'))) = 0
          rw [hland, ← hypz, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc yp hypR.le)]
          simp [ModelField.scaledNegativePart, hyp.1]
      exact hmem
    · change D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε (‖w'‖⁻¹ • w'))) =
        D.flow (f q - ε - c) ((D.chart q hq).χ y)
      rw [hsp']
  set rP : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) → (Fin n → ℝ) := fun v =>
    recombine (D.chart p hp).hk 0 ((Real.sqrt (2 * ε) / ‖v‖) • v) with hrP
  set ΦR : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) → M := fun v =>
    D.flow (f p + ε - c) ((D.chart p hp).χ (rP v)) with hΦR
  set GRf : M → EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) := fun z =>
    (Real.sqrt (2 * ε))⁻¹ • posPart (D.chart p hp).hk
      ((D.chart p hp).χ.symm (D.flow (c - (f p + ε)) z)) with hGRf
  have hflowR : ∀ z : M, D.flow (c - (f p + ε)) (D.flow (f p + ε - c) z) = z := by
    intro z
    rw [D.flow_flow, show f p + ε - c + (c - (f p + ε)) = 0 by ring, D.flow_zero]
  have hrPmem : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      rP v ∈ (D.chart p hp).rightModelSphere ε := by
    intro v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine ⟨negPart_recombine (D.chart p hp).hk _ _, ?_⟩
    rw [posPart_recombine, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hs2.le hn.le), div_mul_cancel₀ _ hn.ne', Real.sq_sqrt (by linarith only [hε])]
  have hrPR : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      morseNorm n (rP v) ≤ (D.chart p hp).R := fun v hv =>
    (D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hRp.le (hrPmem v hv)
  have hΦRsm : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart p hp).k))) I ∞ ΦR v := by
    intro v hv
    have heq : rP = fun v => ModelField.recombineL (D.chart p hp).hk
        (0, (Real.sqrt (2 * ε) / ‖v‖) • v) :=
      funext fun v => (ModelField.recombineL_apply _ _ _).symm
    have h0 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) =>
        (Real.sqrt (2 * ε) / ‖v‖) • v) v :=
      (contDiffAt_const.div (contDiffAt_id.norm ℝ hv) (norm_ne_zero_iff.2 hv)).smul contDiffAt_id
    have h1 : ContDiffAt ℝ ∞ rP v := by
      rw [heq]
      exact (ModelField.recombineL (D.chart p hp).hk).contDiff.contDiffAt.comp v
        (contDiffAt_const.prodMk h0)
    have h2 := (D.chart p hp).contMDiffAt_chart ((D.chart p hp).mem_ball_of_le (hrPR v hv))
    exact ((D.contMDiff_flow _) _).comp v (h2.comp v (contMDiffAt_iff_contDiffAt.2 h1))
  have hΦRS : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      ΦR v ∈ D.rightSphere p hp ε c := fun v hv => ⟨_, ⟨_, hrPmem v hv, rfl⟩, rfl⟩
  have hORo : IsOpen (D.flow (c - (f p + ε)) ⁻¹'
      ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')) :=
    (D.chart p hp).isOpen_image_ball.preimage (D.continuous_flow _)
  have hSRO : D.rightSphere p hp ε c ⊆ D.flow (c - (f p + ε)) ⁻¹'
      ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') := by
    intro z hz
    rw [D.mem_rightSphere_iff] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨y, (D.chart p hp).mem_ball_of_le
      ((D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hRp.le hy), hyz⟩
  have hGRsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart p hp).k))) ∞ GRf
      (D.flow (c - (f p + ε)) ⁻¹' ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')) := by
    intro z hz
    have h := ((((Real.sqrt (2 * ε))⁻¹ • ModelField.posPartL (D.chart p hp).hk).contMDiff
      (n := ∞)) _).comp z
      (((D.chart p hp).contMDiffAt_symm hz).comp z ((D.contMDiff_flow _) z))
    exact h.contMDiffWithinAt
  have hGΦR : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), ‖v‖ = 1 → GRf (ΦR v) = v := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    simp only [hGRf, hΦR]
    rw [hflowR, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc _ (hrPR v hv0))]
    simp only [hrP]
    rw [posPart_recombine, hv, div_one, smul_smul, inv_mul_cancel₀ hs2.ne', one_smul]
  have hΦGR : ∀ z ∈ D.rightSphere p hp ε c, ‖GRf z‖ = 1 ∧ ΦR (GRf z) = z := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyR := (D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hRp.le hy
    have hG : GRf (D.flow (f p + ε - c) ((D.chart p hp).χ y)) =
        (Real.sqrt (2 * ε))⁻¹ • posPart (D.chart p hp).hk y := by
      simp only [hGRf]
      rw [hflowR, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y hyR)]
    have hny : ‖posPart (D.chart p hp).hk y‖ = Real.sqrt (2 * ε) := by
      rw [← hy.2, Real.sqrt_sq (norm_nonneg _)]
    have hG1 : ‖(Real.sqrt (2 * ε))⁻¹ • posPart (D.chart p hp).hk y‖ = 1 := by
      rw [norm_smul, hny, norm_inv, Real.norm_eq_abs, abs_of_pos hs2, inv_mul_cancel₀ hs2.ne']
    refine ⟨by rw [hG]; exact hG1, ?_⟩
    rw [hG]
    simp only [hΦR, hrP]
    rw [hG1, div_one, smul_smul, mul_inv_cancel₀ hs2.ne', one_smul, ← hy.1,
      DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose]
  have hchart : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∃ W : Set M, IsOpen W ∧ φ 0 ∈ W ∧
        W ∩ D.leftSphere q hq ε c ⊆ φ '' U ∧ W ∩ D.rightSphere p hp ε c ⊆ φ '' U := by
    intro x U φ hφ
    obtain ⟨G, hGo, hG⟩ := hφ.open_image U subset_rfl hφ.isOpen_U
    refine ⟨G, hGo, ?_, ?_, ?_⟩
    · have h : φ 0 ∈ φ '' U := mem_image_of_mem φ hφ.zero_mem
      rw [hG] at h
      exact h.1
    · rintro z ⟨hzG, hzS⟩
      rw [hG]
      exact ⟨hzG, hSLlev hzS⟩
    · rintro z ⟨hzG, hzS⟩
      rw [hG]
      exact ⟨hzG, hSRlev hzS⟩
  have hPL : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ y ∈ U,
        (φ y ∈ D.leftSphere q hq ε c ↔ ∀ j : Fin (n - 1), ℓ ≤ (j : ℕ) → y j = 0) ∧
        (φ y ∈ D.rightSphere p hp ε c ↔ ∀ j : Fin (n - 1), (j : ℕ) < ℓ → y j = 0) := by
    intro x U φ hφ y hy
    exact ⟨(hφ.memL y hy).trans (hconv y (fun j => ℓ ≤ j)),
      (hφ.memR y hy).trans (hconv y (fun j => j < ℓ))⟩
  obtain ⟨W₁, hW₁o, hW₁0, hW₁L, hW₁R⟩ := hchart hφ₁
  obtain ⟨W₂, hW₂o, hW₂0, hW₂L, hW₂R⟩ := hchart hφ₂
  have hS₁ := hφ0 hφ₁
  have hS₂ := hφ0 hφ₂
  have hne12 : φ₁ 0 ≠ φ₂ 0 := by rw [hx₁, hx₂]; exact hx₁₂
  have hO₁ : φ₁ 0 ∈ OL ∩ OR := ⟨hSLOL hS₁.1, hSROR hS₁.2⟩
  have hO₂ : φ₂ 0 ∈ OL ∩ OR := ⟨hSLOL hS₂.1, hSROR hS₂.2⟩
  obtain ⟨γ₀, hγ₀sm, hγ₀imm, hγ₀inj, hγ₀S, hγ₀T, hγ₀m, hγ₀p⟩ := arcGL (D.chart q hq).k (by omega)
    ΦL GLf _ _ _ F (φ₁ 0) (φ₂ 0) hΦLsm hΦLS hOLo hSLO hGLsm hGΦL hΦGL hS₁.1 hS₂.1 hne12
    hS₁.2 hS₂.2 hFfin (fun z hz hzT => Or.inr (Or.inr (hLR z hz hzT)))
  obtain ⟨γ₁, a₁, δ₁, hγ₁sm, hγ₁imm, hγ₁inj, hγ₁S, hγ₁T, ha₁0, ha₁P, hδ₁, hδ₁ρ, hγ₁end,
    hγ₁far⟩ := arcSL (n - 1) γ₀ (-1) φ₁ U₁ Ψ (OL ∩ OR) W₁ (fun j => ℓ ≤ (j : ℕ)) _ _ 1
    hφ₁.isOpen_U hφ₁.zero_mem hφ₁.smooth hφ₁.immersion hφ₁.inj (hOL.inter hOR) hO₁ hΨsm
    (hΨφ hφ₁) hW₁o hW₁0 hW₁L (fun y hy => (hPL hφ₁ y hy).1)
    (fun y hy => (hPL hφ₁ y hy).2.trans (by simp only [not_le])) hγ₀sm hγ₀imm hγ₀inj hγ₀S
    hγ₀T (Or.inl rfl) hγ₀m one_pos
  have hγ₁p : γ₁ 1 = φ₂ 0 := by rw [hγ₁far 1 (by norm_num), hγ₀p]
  obtain ⟨γ₂, a₂, δ₂, hγ₂sm, hγ₂imm, hγ₂inj, hγ₂S, hγ₂T, ha₂0, ha₂P, hδ₂, hδ₂ρ, hγ₂end,
    hγ₂far⟩ := arcSL (n - 1) γ₁ 1 φ₂ U₂ Ψ (OL ∩ OR) W₂ (fun j => ℓ ≤ (j : ℕ)) _ _ 1
    hφ₂.isOpen_U hφ₂.zero_mem hφ₂.smooth hφ₂.immersion hφ₂.inj (hOL.inter hOR) hO₂ hΨsm
    (hΨφ hφ₂) hW₂o hW₂0 hW₂L (fun y hy => (hPL hφ₂ y hy).1)
    (fun y hy => (hPL hφ₂ y hy).2.trans (by simp only [not_le])) hγ₁sm hγ₁imm hγ₁inj hγ₁S
    hγ₁T (Or.inr rfl) hγ₁p one_pos
  obtain ⟨η₀, hη₀sm, hη₀imm, hη₀inj, hη₀S, hη₀T, hη₀m, hη₀p⟩ := arcGL (n - (D.chart p hp).k)
    (by omega) ΦR GRf _ _ _ F (φ₂ 0) (φ₁ 0) hΦRsm hΦRS hORo hSRO hGRsm hGΦR hΦGR hS₂.2 hS₁.2
    hne12.symm hS₂.1 hS₁.1 hFfin (fun z hz hzT => Or.inr (Or.inr (hLR z hzT hz)))
  obtain ⟨η₁, c₂, ε₁, hη₁sm, hη₁imm, hη₁inj, hη₁S, hη₁T, hc₂0, hc₂P, hε₁, hε₁ρ, hη₁end,
    hη₁far⟩ := arcSL (n - 1) η₀ (-1) φ₂ U₂ Ψ (OL ∩ OR) W₂ (fun j => (j : ℕ) < ℓ) _ _ 1
    hφ₂.isOpen_U hφ₂.zero_mem hφ₂.smooth hφ₂.immersion hφ₂.inj (hOL.inter hOR) hO₂ hΨsm
    (hΨφ hφ₂) hW₂o hW₂0 hW₂R (fun y hy => (hPL hφ₂ y hy).2)
    (fun y hy => (hPL hφ₂ y hy).1.trans (by simp only [not_lt])) hη₀sm hη₀imm hη₀inj hη₀S
    hη₀T (Or.inl rfl) hη₀m one_pos
  have hη₁p : η₁ 1 = φ₁ 0 := by rw [hη₁far 1 (by norm_num), hη₀p]
  obtain ⟨η₂, c₁, ε₂, hη₂sm, hη₂imm, hη₂inj, hη₂S, hη₂T, hc₁0, hc₁P, hε₂, hε₂ρ, hη₂end,
    hη₂far⟩ := arcSL (n - 1) η₁ 1 φ₁ U₁ Ψ (OL ∩ OR) W₁ (fun j => (j : ℕ) < ℓ) _ _ 1
    hφ₁.isOpen_U hφ₁.zero_mem hφ₁.smooth hφ₁.immersion hφ₁.inj (hOL.inter hOR) hO₁ hΨsm
    (hΨφ hφ₁) hW₁o hW₁0 hW₁R (fun y hy => (hPL hφ₁ y hy).2)
    (fun y hy => (hPL hφ₁ y hy).1.trans (by simp only [not_lt])) hη₁sm hη₁imm hη₁inj hη₁S
    hη₁T (Or.inr rfl) hη₁p one_pos
  have hπ : 0 < Real.pi := Real.pi_pos
  have h2π : 0 < 2 / Real.pi := div_pos two_pos hπ
  have hπ2 : 2 / Real.pi * Real.pi = 2 := div_mul_cancel₀ 2 hπ.ne'
  have hc₀ : ∀ x : ℝ, 2 / Real.pi * (Real.pi / 2 * x) = x := by
    intro x
    rw [← mul_assoc, div_mul_div_comm, mul_comm 2 Real.pi,
      div_self (mul_ne_zero hπ.ne' two_ne_zero), one_mul]
  set hh : ℝ → ℝ := fun t => 2 / Real.pi * t - 1 with hhdef
  have hhI : ∀ t ∈ Icc (0 : ℝ) Real.pi, hh t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 : 0 ≤ 2 / Real.pi * t := mul_nonneg h2π.le ht.1
    have h2 : 2 / Real.pi * t ≤ 2 := by
      calc 2 / Real.pi * t ≤ 2 / Real.pi * Real.pi := mul_le_mul_of_nonneg_left ht.2 h2π.le
        _ = 2 := hπ2
    exact ⟨by simp only [hhdef]; linarith only [h1], by simp only [hhdef]; linarith only [h2]⟩
  have hhm : ∀ t, hh t = -1 ↔ t = 0 := by
    intro t
    simp only [hhdef]
    constructor
    · intro h
      have : 2 / Real.pi * t = 0 := by linarith only [h]
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h2π.ne'
      · exact h'
    · intro h; rw [h, mul_zero, zero_sub]
  have hhp : ∀ t, hh t = 1 ↔ t = Real.pi := by
    intro t
    simp only [hhdef]
    constructor
    · intro h
      have : 2 / Real.pi * t = 2 / Real.pi * Real.pi := by linarith only [h, hπ2]
      exact mul_left_cancel₀ h2π.ne' this
    · intro h; rw [h, hπ2]; norm_num
  have hhd : ∀ t, HasDerivAt hh (2 / Real.pi) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (2 / Real.pi)).sub_const 1
    rw [mul_one] at this
    exact this
  have hhC : ContDiff ℝ ∞ hh := (contDiff_const.mul contDiff_id).sub contDiff_const
  set δ := min (min δ₁ δ₂) (min (Real.pi / 2 * ε₁) (Real.pi / 2 * ε₂)) with hδdef
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (mul_pos (div_pos hπ two_pos) hε₁)
    (mul_pos (div_pos hπ two_pos) hε₂))
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ Real.pi / 2 * ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ Real.pi / 2 * ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ₂, η₂ ∘ hh, a₁, -a₂, -((2 / Real.pi) • c₁), (2 / Real.pi) • c₂, δ, ?_⟩
  exact
    { hδ := hδpos
      smoothA := hγ₂sm
      smoothB := hη₂sm.comp (contMDiff_iff_contDiff.2 hhC)
      immA := hγ₂imm
      immB := by
        intro t ht
        have hc := mfderiv_comp t ((hη₂sm (hh t)).mdifferentiableAt (by simp))
          (mdifferentiableAt_iff_differentiableAt.2 (hhd t).differentiableAt)
        rw [hc, mfderiv_eq_fderiv, (hhd t).hasFDerivAt.fderiv]
        have e : (ContinuousLinearMap.toSpanSingleton ℝ (2 / Real.pi)) (1 : ℝ) =
            (2 / Real.pi) • (1 : ℝ) := by simp
        change mfderiv 𝓘(ℝ, ℝ) I η₂ (hh t) (ContinuousLinearMap.toSpanSingleton ℝ (2 / Real.pi) 1) ≠ 0
        rw [e]
        intro h0
        have key := (mfderiv 𝓘(ℝ, ℝ) I η₂ (hh t)).map_smul (2 / Real.pi) 1
        have h1 := key.symm.trans h0
        rcases smul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 h2π.ne'
        · exact hη₂imm (hh t) (hhI t ht) h2
      injA := hγ₂inj
      injB := by
        intro s hs t ht hst
        have h := hη₂inj (hhI s hs) (hhI t ht) hst
        simp only [hhdef] at h
        have : 2 / Real.pi * s = 2 / Real.pi * t := by linarith only [h]
        exact mul_left_cancel₀ h2π.ne' this
      memA := fun t ht => ⟨hγ₂S t, hγ₂T t ht⟩
      memB := by
        intro t ht
        refine ⟨hη₂S (hh t), ?_⟩
        change η₂ (hh t) ∈ _ ↔ _
        rw [hη₂T (hh t) (hhI t ht), hhm, hhp]
      dirA := ⟨ha₁0, neg_ne_zero.2 ha₂0, (hconv a₁ (fun j => ℓ ≤ j)).2 ha₁P,
        (hconv (-a₂) (fun j => ℓ ≤ j)).2 (fun j hj => by simp [ha₂P j hj])⟩
      dirB := ⟨neg_ne_zero.2 (smul_ne_zero h2π.ne' hc₁0),
        smul_ne_zero h2π.ne' hc₂0,
        (hconv _ (fun j => j < ℓ)).2 (fun j hj => by simp [hc₁P j hj]),
        (hconv _ (fun j => j < ℓ)).2 (fun j hj => by simp [hc₂P j hj])⟩
      endA₁ := by
        intro t ht
        have ht1 : |t - -1| < δ₁ := by rw [sub_neg_eq_add]; exact lt_of_lt_of_le ht hδ1
        obtain ⟨hU, heq⟩ := hγ₁end t ht1
        rw [sub_neg_eq_add] at hU heq
        have hfar : 1 ≤ |t - 1| := by
          rw [abs_lt] at ht1
          rw [abs_sub_comm, le_abs]
          left
          linarith only [ht1.2, hδ₁ρ]
        exact ⟨hU, (hγ₂far t hfar).trans heq⟩
      endA₂ := by
        intro t ht
        obtain ⟨hU, heq⟩ := hγ₂end t (lt_of_lt_of_le ht hδ2)
        have e : (1 - t) • -a₂ = (t - 1) • a₂ := by rw [smul_neg, ← neg_smul, neg_sub]
        rw [e]
        exact ⟨hU, heq⟩
      endB₂ := by
        intro t ht
        have hs : |hh t - -1| < ε₁ := by
          simp only [hhdef]
          rw [show 2 / Real.pi * t - 1 - -1 = 2 / Real.pi * t by ring, abs_mul,
            abs_of_pos h2π]
          calc 2 / Real.pi * |t| < 2 / Real.pi * δ :=
                mul_lt_mul_of_pos_left ht h2π
            _ ≤ 2 / Real.pi * (Real.pi / 2 * ε₁) := mul_le_mul_of_nonneg_left hδ3 h2π.le
            _ = ε₁ := hc₀ ε₁
        obtain ⟨hU, heq⟩ := hη₁end (hh t) hs
        have e : (hh t - -1) • c₂ = t • ((2 / Real.pi) • c₂) := by
          rw [smul_smul]
          congr 1
          simp only [hhdef]
          ring
        rw [e] at hU heq
        have hfar : 1 ≤ |hh t - 1| := by
          rw [abs_lt] at hs
          rw [abs_sub_comm, le_abs]
          left
          linarith only [hs.2, hε₁ρ]
        exact ⟨hU, (hη₂far (hh t) hfar).trans heq⟩
      endB₁ := by
        intro t ht
        have hs : |hh t - 1| < ε₂ := by
          simp only [hhdef]
          rw [show 2 / Real.pi * t - 1 - 1 = 2 / Real.pi * (t - Real.pi) by
              rw [mul_sub, hπ2]; ring,
            abs_mul, abs_of_pos h2π]
          calc 2 / Real.pi * |t - Real.pi| < 2 / Real.pi * δ :=
                mul_lt_mul_of_pos_left ht h2π
            _ ≤ 2 / Real.pi * (Real.pi / 2 * ε₂) := mul_le_mul_of_nonneg_left hδ4 h2π.le
            _ = ε₂ := hc₀ ε₂
        obtain ⟨hU, heq⟩ := hη₂end (hh t) hs
        have e : (hh t - 1) • c₁ = (Real.pi - t) • -((2 / Real.pi) • c₁) := by
          rw [smul_neg, smul_smul, ← neg_smul]
          congr 1
          simp only [hhdef]
          rw [mul_comm (Real.pi - t), mul_sub, hπ2]
          ring
        rw [e] at hU heq
        exact ⟨hU, heq⟩ }

end GradientLikeStrip

end

end DifferentialGeometry.Topology
