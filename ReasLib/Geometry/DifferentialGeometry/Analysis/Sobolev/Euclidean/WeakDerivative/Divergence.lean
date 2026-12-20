/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Integration reference: https://github.com/scottnarmstrong/DeGiorgi
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem HasWeakDiv.congr_ae
    {Omega : Set E} {f g : E → ℝ} {F G : E → E}
    (h : HasWeakDiv f F Omega)
    (hf : f =ᵐ[volume.restrict Omega] g)
    (hF : F =ᵐ[volume.restrict Omega] G) : HasWeakDiv g G Omega := by
  intro phi hphi hphi_cpt hphi_sub
  rw [show (∫ x in Omega, ∑ i : Fin d,
      G x i * (fderiv ℝ phi x) (EuclideanSpace.single i 1)) =
        ∫ x in Omega, ∑ i : Fin d,
          F x i * (fderiv ℝ phi x) (EuclideanSpace.single i 1) from
      integral_congr_ae (hF.mono fun x hx => by dsimp only; rw [hx])]
  rw [h phi hphi hphi_cpt hphi_sub]
  congr 1
  exact integral_congr_ae (hf.mono fun x hx => by dsimp only; rw [hx])

theorem HasWeakDiv.const_smul
    {Omega : Set E} {g : E → ℝ} {F : E → E}
    (h : HasWeakDiv g F Omega) (c : ℝ) :
    HasWeakDiv (fun x => c * g x) (fun x => c • F x) Omega := by
  intro phi hphi hphi_cpt hphi_sub
  have heq : (fun x => ∑ i : Fin d,
      (c • F x) i * (fderiv ℝ phi x) (EuclideanSpace.single i 1)) =
      fun x => c * ∑ i : Fin d,
        F x i * (fderiv ℝ phi x) (EuclideanSpace.single i 1) := by
    funext x
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [heq, integral_const_mul, h phi hphi hphi_cpt hphi_sub]
  simp only [mul_assoc, integral_const_mul, mul_neg]

private theorem integrable_mul_partial
    {Omega : Set E} {f phi : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict Omega))
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hphi_cpt : HasCompactSupport phi) (i : Fin d) :
    Integrable (fun x => f x * (fderiv ℝ phi x) (EuclideanSpace.single i 1))
      (volume.restrict Omega) := by
  simpa only [smul_eq_mul] using
    hf.integrable_smul_right_of_hasCompactSupport
      ((hphi.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hphi_cpt.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))

theorem HasWeakDiv.add
    {Omega : Set E} {f g : E → ℝ} {F G : E → E}
    (h : HasWeakDiv f F Omega) (h' : HasWeakDiv g G Omega)
    (hF : ∀ i : Fin d, LocallyIntegrable (fun x => F x i) (volume.restrict Omega))
    (hG : ∀ i : Fin d, LocallyIntegrable (fun x => G x i) (volume.restrict Omega))
    (hf : LocallyIntegrable f (volume.restrict Omega))
    (hg : LocallyIntegrable g (volume.restrict Omega)) :
    HasWeakDiv (f + g) (F + G) Omega := by
  intro phi hphi hphi_cpt hphi_sub
  have hF_int := integrable_finsetSum Finset.univ
    (fun i _ => integrable_mul_partial (hF i) hphi hphi_cpt i)
  have hG_int := integrable_finsetSum Finset.univ
    (fun i _ => integrable_mul_partial (hG i) hphi hphi_cpt i)
  have hf_int : Integrable (fun x => f x * phi x) (volume.restrict Omega) := by
    simpa only [smul_eq_mul] using
      hf.integrable_smul_right_of_hasCompactSupport hphi.continuous hphi_cpt
  have hg_int : Integrable (fun x => g x * phi x) (volume.restrict Omega) := by
    simpa only [smul_eq_mul] using
      hg.integrable_smul_right_of_hasCompactSupport hphi.continuous hphi_cpt
  simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add hF_int hG_int, integral_add hf_int hg_int,
    h phi hphi hphi_cpt hphi_sub, h' phi hphi hphi_cpt hphi_sub, neg_add]

/-- Componentwise weak partial derivatives assemble into the weak divergence
of a vector field. -/
theorem hasWeakDiv_sum_of_hasWeakPartialDeriv
    {Ω : Set E} {F : E → E} {G : Fin d → E → ℝ}
    (hF_loc : ∀ i : Fin d,
      LocallyIntegrable (fun x => F x i) (volume.restrict Ω))
    (hG_loc : ∀ i : Fin d, LocallyIntegrable (G i) (volume.restrict Ω))
    (hparts : ∀ i : Fin d,
      HasWeakPartialDeriv i (G i) (fun x => F x i) Ω) :
    HasWeakDiv (fun x => ∑ i : Fin d, G i x) F Ω := by
  intro φ hφ hc hs
  have hright (i : Fin d) : Integrable (fun x => G i x * φ x) (volume.restrict Ω) :=
    (hG_loc i).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  rw [integral_finsetSum _ fun i _ => integrable_mul_partial (hF_loc i) hφ hc i]
  simp_rw [hparts _ φ hφ hc hs, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hright i]

theorem HasWeakDiv.mul_cutoff_univ
    {Ω : Set E} {f η : E → ℝ} {G : E → E}
    (hG : ∀ j, LocallyIntegrable (fun x => G x j) (volume.restrict Ω))
    (hf : LocallyIntegrable f (volume.restrict Ω)) (hdiv : HasWeakDiv f G Ω)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    HasWeakDiv (fun x => η x * f x + ∑ j, fderiv ℝ η x (EuclideanSpace.single j 1) * G x j)
      (fun x => η x • G x) univ := by
  let D (j : Fin d) (x : E) := fderiv ℝ η x (EuclideanSpace.single j 1)
  have hDc (j : Fin d) : Continuous (D j) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDcs (j : Fin d) : HasCompactSupport (D j) := hηc.fderiv_apply ℝ _
  have hDs (j : Fin d) : tsupport (D j) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans hηs
  intro φ hφ hφc _
  have hm := hdiv (fun x => η x * φ x) (hη.mul hφ) hηc.mul_right
    ((tsupport_smul_subset_left η φ).trans hηs)
  have hfd (x : E) (j : Fin d) :
      fderiv ℝ (fun y => η y * φ y) x (EuclideanSpace.single j 1) =
        η x * fderiv ℝ φ x (EuclideanSpace.single j 1) + D j x * φ x := by
    rw [fderiv_fun_mul (hη.differentiable (by simp)).differentiableAt
      (hφ.differentiable (by simp)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul, D]
    ring
  have hprod {a b : E → ℝ} (hb : LocallyIntegrable b (volume.restrict Ω))
      (ha : Continuous a) (hac : HasCompactSupport a) (has : tsupport a ⊆ Ω) :
      Integrable (fun x => b x * a x) volume := by
    have hi : IntegrableOn (fun x => b x * a x) Ω :=
      hb.integrable_smul_right_of_hasCompactSupport ha hac
    apply (integrableOn_iff_integrable_of_support_subset _).mp hi
    intro x hx
    by_contra hxΩ
    exact hx (by
      change b x * a x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hxΩ (has ht)), mul_zero])
  have hI₁ (j : Fin d) : Integrable (fun x => η x * G x j *
      fderiv ℝ φ x (EuclideanSpace.single j 1)) volume := by
    have hh := hprod (a := fun x => η x * fderiv ℝ φ x (EuclideanSpace.single j 1))
      (hG j) (hη.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
      hηc.mul_right (tsupport_mul_subset_left.trans hηs)
    exact hh.congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hI₂ (j : Fin d) : Integrable (fun x => D j x * G x j * φ x) volume := by
    have hh := hprod (hG j) ((hDc j).mul hφ.continuous) (hDcs j).mul_right
      (tsupport_mul_subset_left.trans (hDs j))
    exact hh.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hI₃ : Integrable (fun x => η x * f x * φ x) volume := by
    have hh := hprod hf (hη.continuous.mul hφ.continuous) hηc.mul_right
      (tsupport_mul_subset_left.trans hηs)
    exact hh.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hzero (x : E) (hx : x ∉ Ω) : η x = 0 ∧ ∀ j, D j x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hηs h)),
      fun j => image_eq_zero_of_notMem_tsupport (fun h => hx (hDs j h))⟩
  have hleft : (∫ x in Ω, ∑ j, G x j *
      fderiv ℝ (fun y => η y * φ y) x (EuclideanSpace.single j 1)) =
      (∫ x, ∑ j, η x * G x j * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
        ∫ x, ∑ j, D j x * G x j * φ x := by
    calc
      _ = ∫ x in Ω, ((∑ j, η x * G x j * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
          ∑ j, D j x * G x j * φ x) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [hfd, mul_add, Finset.sum_add_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ = ∫ x, ((∑ j, η x * G x j * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
          ∑ j, D j x * G x j * φ x) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp only [(hzero x hx).1, (hzero x hx).2, zero_mul, Finset.sum_const_zero, zero_add]
      _ = _ := integral_add (integrable_finsetSum _ fun j _ => hI₁ j)
        (integrable_finsetSum _ fun j _ => hI₂ j)
  have hright : (∫ x in Ω, f x * (η x * φ x)) = ∫ x, η x * f x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · intro x hx
      rw [(hzero x hx).1]
      ring
  rw [hleft, hright] at hm
  simp only [Measure.restrict_univ, PiLp.smul_apply, smul_eq_mul]
  change (∫ x, ∑ j, η x * G x j * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
    -∫ x, (η x * f x + ∑ j, D j x * G x j) * φ x
  simp_rw [add_mul, Finset.sum_mul]
  rw [integral_add hI₃ (integrable_finsetSum _ fun j _ => hI₂ j)]
  linarith

theorem HasWeakDiv.restrict
    {Ω U : Set E} (hU : U ⊆ Ω) {f : E → ℝ} {G : E → E}
    (h : HasWeakDiv f G Ω) : HasWeakDiv f G U := by
  intro φ hφ hφc hφs
  have hh := h φ hφ hφc (hφs.trans hU)
  have hleft (S : Set E) (hUS : U ⊆ S) :
      (∫ x in S, ∑ j, G x j * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x, ∑ j, G x j * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : x ∉ tsupport φ := fun ht => hx (hUS (hφs ht))
    simp only [fderiv_of_notMem_tsupport ℝ hn, zero_apply,
      mul_zero, Finset.sum_const_zero]
  have hright (S : Set E) (hUS : U ⊆ S) :
      (∫ x in S, f x * φ x) = ∫ x, f x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hUS (hφs ht))), mul_zero]
  rw [hleft Ω hU, hright Ω hU] at hh
  rw [hleft U Subset.rfl, hright U Subset.rfl]
  exact hh

/-- Divergence commutes with a weak derivative. Local integrability
inside the test domain suffices even if the field is singular at its boundary. -/
theorem HasWeakDiv.comm
    {Omega : Set E} {f g : E → ℝ} {F G : E → E} {l : Fin d}
    (hdiv : HasWeakDiv f F Omega)
    (hpartial : HasWeakPartialDeriv l g f Omega)
    (hparts : ∀ i : Fin d,
      HasWeakPartialDeriv l (fun x => G x i) (fun x => F x i) Omega)
    (hF : ∀ i : Fin d, LocallyIntegrableOn (fun x => F x i) Omega volume)
    (hG : ∀ i : Fin d, LocallyIntegrableOn (fun x => G x i) Omega volume) :
    HasWeakDiv g G Omega := by
  intro φ hφ hc hs
  let e := fun i : Fin d => EuclideanSpace.single i (1 : ℝ)
  let ψ := fun x => fderiv ℝ φ x (e l)
  have hψ : ContDiff ℝ ∞ ψ := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hcψ := hc.fderiv_apply ℝ (e l)
  have hsψ := (tsupport_fderiv_apply_subset ℝ (e l)).trans hs
  have hint {V η : E → ℝ} (hv : LocallyIntegrableOn V Omega volume)
      (hd : ContDiff ℝ ∞ η) (ht : HasCompactSupport η) (hz : tsupport η ⊆ Omega) (i : Fin d) :
      IntegrableOn (fun x => V x * fderiv ℝ η x (e i)) Omega :=
    (hv.integrable_smul_right_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const)
      (ht.fderiv_apply ℝ (e i)) ((tsupport_fderiv_apply_subset ℝ _).trans hz)).restrict
  have hb := hdiv ψ hψ hcψ hsψ
  rw [integral_finsetSum _ (fun i _ => hint (hF i) hψ hcψ hsψ i)] at hb
  have he (i : Fin d) : (∫ x in Omega, F x i * fderiv ℝ ψ x (e i)) =
      -∫ x in Omega, G x i * fderiv ℝ φ x (e i) :=
    HasWeakDerivOn.integral_fderiv_fderiv (hparts i) (e i) hφ hc hs
  rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_neg_distrib, neg_inj] at hb
  rw [integral_finsetSum _ (fun i _ => hint (hG i) hφ hc hs i), hb]
  exact hpartial φ hφ hc hs

end DeGiorgi

end
