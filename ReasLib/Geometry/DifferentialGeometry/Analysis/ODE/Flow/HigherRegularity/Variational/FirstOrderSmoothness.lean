/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.OrbitComparison


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section LevelOneSmoothnessClause

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}

theorem exists_isLocalFlow_augmentedVectorField_and_contDiffOn_fromAugmentedFlow_one_of_C2
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (R_aug : ℝ≥0) (ε_aug : ℝ) (_hR_aug : 0 < R_aug) (_hε_aug : 0 < ε_aug)
      (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E))
      (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ)),
      IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
          (t₀ - ε_aug) (t₀ + ε_aug) aΦ ∧
        ContDiffOn ℝ 1 (fromAugmentedFlow aΦ)
          ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  obtain ⟨R, ε, hR, hε, aΦ, haΦ⟩ :=
    exists_isLocalFlow_augmentedVectorField_of_C2 hf_C2 t₀ (x₀, ContinuousLinearMap.id ℝ E)
  refine ⟨R, ε, hR, hε, aΦ, ε, R, hε, by exact_mod_cast hR, haΦ, ?_⟩
  have ht : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hC : ContDiffOn ℝ 1 (uncurry (augmentedVectorField f)) univ :=
    augmentedVectorField_uncurry_contDiff (k := 1) (by norm_num; exact hf_C2)
  have h := haΦ.contDiffOn_nat_of_mapsTo isOpen_ball ball_subset_closedBall ht
    Ioo_subset_Icc_self isOpen_univ 1 (by simpa using hC) (fun _ _ => mem_univ _)
  exact contDiffOn_fromAugmentedFlow_inherits le_rfl le_rfl (by simpa using h)

theorem exists_contDiffOn_fromAugmentedFlow_one_of_C2
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)),
      ContDiffOn ℝ 1 (fromAugmentedFlow aΦ)
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  obtain ⟨_, _, _, _, aΦ, T, ρ, hT, hρ, _, h_smooth⟩ :=
    exists_isLocalFlow_augmentedVectorField_and_contDiffOn_fromAugmentedFlow_one_of_C2
      hf_C2 t₀ x₀
  exact ⟨T, ρ, hT, hρ, aΦ, h_smooth⟩

end LevelOneSmoothnessClause


section VariationalLinearMapCongr

variable {f : ℝ → E → E} {t₀ : ℝ}

theorem variationalLinearMapAt_congr_of_eqOn
    {α₁ α₂ : ℝ → E} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont_1 : ContinuousOn (fun t => fderiv ℝ (f t) (α₁ t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd_1 : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α₁ t)‖ ≤ M)
    (hA_cont_2 : ContinuousOn (fun t => fderiv ℝ (f t) (α₂ t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd_2 : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α₂ t)‖ ≤ M)
    (h_eq : EqOn α₁ α₂ (Icc (t₀ - T) (t₀ + T)))
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA_cont_1 hA_bd_1 ht
      = variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA_cont_2 hA_bd_2 ht := by
  exact variationalLinearMapAt_congr_central hT hM hMT h_eq
    hA_cont_1 hA_bd_1 hA_cont_2 hA_bd_2 ht

end VariationalLinearMapCongr

section CoproductHelper

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
/-- On the common time interval the second component of the augmented flow
started at the identity gives the spatial derivative of the original flow. -/
theorem IsLocalFlow.hasFDerivAt_of_augmented
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {R : ℝ≥0} {l u : ℝ} {p₀ : E × (E →L[ℝ] E)}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ p₀ R l u aΦ)
    {x : E} {t a b : ℝ} (hx : closedBall x₀ r ∈ 𝓝 x)
    (hp : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall p₀ R)
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) (hi : Ioo a b ⊆ Icc tmin tmax)
    (hj : Ioo a b ⊆ Icc l u) {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 (uncurry f) Ω) (hg : ∀ s ∈ Ioo a b, (s, Φ (x,s)) ∈ Ω) :
    HasFDerivAt Φ ((fromAugmentedFlow aΦ (x,t)).coprod (timePieceFn f Φ (x,t))) (x,t) := by
  let p := (x, ContinuousLinearMap.id ℝ E)
  have heq := hΦ.eqOn_fst_augmented haΦ (mem_of_mem_nhds hx) hp
    ordConnected_Ioo ht₀ hi hj (fun s hs => hf.contDiffAt (hΩ.mem_nhds (hg s hs)))
  refine hΦ.hasFDerivAt_of_operator hx ht₀ ht hi hΩ hf hg
    (W := fun s => (aΦ (p, s)).2) ?_ ?_
  · simp only [haΦ.apply_initial p hp, p]
  · intro s hs
    have hs' := (haΦ.hasDerivWithinAt p hp s (hj hs)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) hj)
    rw [show Φ (x,s) = (aΦ (p,s)).1 from heq hs]
    exact hs'.map_clm (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))

omit [CompleteSpace E] in
theorem exists_fderiv_eq_fromAugmentedFlow_coprod_timePieceFn
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    (ht₀_a_Ioo : t₀ ∈ Ioo tmin_a tmax_a)
    (hR_aug_pos : (0 : ℝ) < (R_aug : ℝ)) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ)),
      ∀ q ∈ (Metric.ball x₀ (ρ : ℝ)) ×ˢ Set.Ioo (t₀ - T) (t₀ + T),
        fderiv ℝ Φ q = (fromAugmentedFlow aΦ q).coprod (timePieceFn f Φ q) := by
  let ρ := min r R_aug
  let a := max tmin tmin_a
  let b := min tmax tmax_a
  have ht : t₀ ∈ Ioo a b :=
    ⟨max_lt ht₀_Ioo.1 ht₀_a_Ioo.1, lt_min ht₀_Ioo.2 ht₀_a_Ioo.2⟩
  have hi : Ioo a b ⊆ Icc tmin tmax :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
  have hj : Ioo a b ⊆ Icc tmin_a tmax_a :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _))
  let T := min (t₀ - a) (b - t₀)
  have hT : 0 < T := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hρ : 0 < (ρ : ℝ) := lt_min hr_pos hR_aug_pos
  refine ⟨T, ρ, hT, hρ, ?_⟩
  rintro ⟨x,t⟩ ⟨hx,ht'⟩
  have ht'' : t ∈ Ioo a b := by
    have h₁ := min_le_left (t₀ - a) (b - t₀)
    have h₂ := min_le_right (t₀ - a) (b - t₀)
    unfold T at ht'
    constructor <;> linarith [ht'.1, ht'.2]
  have hx' : x ∈ ball x₀ (r : ℝ) := ball_subset_ball (min_le_left _ _) hx
  have hx'' : x ∈ closedBall x₀ (R_aug : ℝ) :=
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hx)
  exact (hΦ.hasFDerivAt_of_augmented haΦ (closedBall_mem_nhds_of_mem hx')
    (by simpa only [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx'')
    ht ht'' hi hj isOpen_univ hf_C1 (fun _ _ => mem_univ _)).fderiv

end CoproductHelper


end Flow
end ODE
end Analysis
end DifferentialGeometry

end
