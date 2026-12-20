/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.Compact
import ReasLib.Analysis.ODE.Uniqueness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Cutoff.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.BanachIC

open DifferentialGeometry.Analysis.ODE
noncomputable section

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orbit_unique_on
    {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → E} (hv : ContDiffOn ℝ 1 v Ω)
    {f g : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v (g t)) t)
    (hfΩ : MapsTo f (Ioo a b) Ω)
    (h₀ : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  have h₁ : IsIntegralCurveOn f (fun _ => v) (Ioo a b) :=
    fun s hs => (hf s hs).hasDerivWithinAt
  exact h₁.eqOn_of_contDiffAt_along (fun s hs => (hg s hs).hasDerivWithinAt)
    ordConnected_Ioo ht₀ h₀ fun t ht =>
      (hv.contDiffAt (hΩ.mem_nhds (hfΩ ht))).comp (t, f t) contDiffAt_snd

theorem orbit_unique_smooth
    {v : E → E} (hv : ContDiff ℝ 1 v)
    {f g : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v (g t)) t)
    (h₀ : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  exact orbit_unique_on isOpen_univ hv.contDiffOn ht₀ hf hg
    (fun _ _ => mem_univ _) h₀

section UniformRestart

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem orbit_unique_Icc
    {v : E → E} (hv : ContDiff ℝ ∞ v)
    {f g : ℝ → E} {a b : ℝ}
    (hf : IsIntegralCurveOn f (fun _ => v) (Icc a b))
    (hg : IsIntegralCurveOn g (fun _ => v) (Icc a b))
    (h₀ : f a = g a) :
    EqOn f g (Icc a b) := by
  intro t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h : ContDiff ℝ 1 v := hv.of_le (by simp)
  exact hf.eqOn_of_contDiffAt_along hg ordConnected_Icc ha h₀
    (fun s _ => h.contDiffAt.comp (s, f s) contDiffAt_snd) ht

omit [CompleteSpace E] in
@[deprecated_arg hgΩ _hgΩ (since := "2026-12-15")]
theorem orbit_unique_Icc_on
    {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → E} (hv : ContDiffOn ℝ ∞ v Ω)
    {f g : ℝ → E} {a b : ℝ}
    (hf : IsIntegralCurveOn f (fun _ => v) (Icc a b))
    (hg : IsIntegralCurveOn g (fun _ => v) (Icc a b))
    (hfΩ : MapsTo f (Icc a b) Ω)
    (_hgΩ : MapsTo g (Icc a b) Ω)
    (h₀ : f a = g a) :
    EqOn f g (Icc a b) := by
  intro t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h : ContDiffOn ℝ 1 v Ω := hv.of_le (by simp)
  exact hf.eqOn_of_contDiffAt_along hg ordConnected_Icc ha h₀ (fun s hs =>
    (h.contDiffAt (hΩ.mem_nhds (hfΩ hs))).comp (s, f s) contDiffAt_snd) ht

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {J : Set ℝ} {γ : P → ℝ → E}

omit [CompleteSpace E] in
private theorem smooth_slice (h : ContDiffOn ℝ ∞ (uncurry γ) (A ×ˢ J)) {t : ℝ}
    (ht : t ∈ J) : ContDiffOn ℝ ∞ (fun p => γ p t) A :=
  h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => ⟨hp, ht⟩)

/-- Smooth dependence of solutions on parameters and time. Only the initial
slice needs to be smooth. Neither the parameter set nor the time interval
needs to be open, and the starting time can be anywhere in the interval. -/
theorem contDiffOn_solutionFamily
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} (hv : ContDiffOn ℝ ∞ (uncurry v) Ω)
    (hJ : OrdConnected J) {c : ℝ} (hc : c ∈ J)
    (hinit : ContDiffOn ℝ ∞ (fun p => γ p c) A)
    (hγ : ∀ p ∈ A, IsIntegralCurveOn (γ p) v J)
    (hst : ∀ p ∈ A, ∀ t ∈ J, (t, γ p t) ∈ Ω) :
    ContDiffOn ℝ ∞ (uncurry γ) (A ×ˢ J) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  -- Only the part of the reference orbit between c and t needs a common radius.
  have hI : uIcc c t ⊆ J := hJ.uIcc_subset hc ht
  let γx := fun r => (r, γ x r)
  have hK : IsCompact (γx '' uIcc c t) :=
    isCompact_uIcc.image_of_continuousOn
      (continuousOn_id.prodMk ((hγ x hx).continuousOn.mono hI))
  obtain ⟨ε, hε, hloc⟩ := exists_time_dependent_flow_on hΩ hv hK
    (image_subset_iff.mpr fun r hr => hst x hx r (hI hr))
  let Q := fun r => ContDiffWithinAt ℝ ∞ (fun p => γ p r) A x
  have step (r : ℝ) (hr : r ∈ uIcc c t) (hslice : Q r)
      (s : ℝ) (hs : s ∈ J) (hdist : dist s r < ε) :
      ContDiffWithinAt ℝ ∞ (uncurry γ) (A ×ˢ J) (x, s) := by
    obtain ⟨U, hU, hxU, Φ, hi, hΦ, hd, _⟩ := hloc (r, γ x r) ⟨r, hr, rfl⟩
    let I := Ioo (r - ε) (r + ε)
    have hrI : r ∈ I := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    have hsI : s ∈ I := by
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
    have hsmooth : ContDiffAt ℝ ∞ Φ (γ x r, s) :=
      hΦ.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨hxU, hsI⟩)
    have hpair : ContDiffWithinAt ℝ ∞ (fun q : P × ℝ => (γ q.1 r, q.2))
        (A ×ˢ J) (x, s) :=
      (hslice.comp (x, s) contDiffWithinAt_fst (fun _ h => h.1)).prodMk contDiffWithinAt_snd
    refine (hsmooth.comp_contDiffWithinAt (x, s) hpair).congr_of_eventuallyEq_of_mem ?_ ⟨hx, hs⟩
    filter_upwards [self_mem_nhdsWithin,
      hpair.continuousWithinAt ((hU.prod isOpen_Ioo).mem_nhds ⟨hxU, hsI⟩)]
      with q hq hqΦ
    have hz : γ q.1 r ∈ U := hqΦ.1
    have hf : IsIntegralCurveOn (γ q.1) v (J ∩ I) := fun u hu =>
      (hγ q.1 hq.1 u hu.1).mono inter_subset_left
    have hg : IsIntegralCurveOn (fun u => Φ (γ q.1 r, u)) v (J ∩ I) :=
      fun u hu => (hd _ hz u hu.2).hasDerivWithinAt
    exact hf.eqOn_of_contDiffAt_along hg (hJ.inter ordConnected_Ioo)
      (show r ∈ J ∩ I from ⟨hI hr, hrI⟩) (hi _ hz).symm
      (fun u hu => (hv.contDiffAt (hΩ.mem_nhds (hst q.1 hq.1 u hu.1))).of_le (by simp))
      (show q.2 ∈ J ∩ I from ⟨hq.2, hqΦ.2⟩)
  -- Each short step works in either direction.
  have propagate (r s : ℝ) (hr : r ∈ uIcc c t) (hs : s ∈ uIcc c t)
      (hd : dist s r < ε) (h : Q r) : Q s :=
    (step r hr h s (hI hs) hd).comp (f := fun p => (p, s)) (s := A) x
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun _ hp => ⟨hp, hI hs⟩)
  have htQ : Q t := by
    refine isPreconnected_uIcc.induction₂' (fun r s => Q r → Q s) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) left_mem_uIcc right_mem_uIcc (hinit x hx)
    intro r hr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r hε)]
      with s hs hsr
    exact ⟨propagate r s hr hs hsr, propagate s r hs hr ((dist_comm r s).trans_lt hsr)⟩
  exact step t right_mem_uIcc htQ t ht (by simpa using hε)

@[deprecated_arg hA _hA (since := "2026-12-15")]
theorem flow_joint_right_on
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → E} (hv : ContDiffOn ℝ ∞ v Ω)
    {A : Set P} (_hA : IsOpen A)
    {a b : ℝ}
    {a₀ : P → E} (ha₀ : ContDiffOn ℝ ∞ a₀ A)
    {γ : P → ℝ → E}
    (hγ : ∀ p ∈ A,
      γ p a = a₀ p ∧
      IsIntegralCurveOn (γ p) (fun _ => v) (Icc a b))
    (hstay : ∀ p ∈ A, MapsTo (γ p) (Icc a b) Ω) :
    ContDiffOn ℝ ∞ (uncurry γ) (A ×ˢ Icc a b) := by
  by_cases hab : a ≤ b
  · exact contDiffOn_solutionFamily (γ := γ) (v := fun _ => v) (isOpen_univ.prod hΩ)
      (hv.comp contDiffOn_snd fun _ h => h.2) ordConnected_Icc (left_mem_Icc.mpr hab)
      (ha₀.congr fun p hp => (hγ p hp).1) (fun p hp => (hγ p hp).2)
      (fun p hp _ ht => ⟨mem_univ _, hstay p hp ht⟩)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

theorem flow_slice_right_on
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → E} (hv : ContDiffOn ℝ ∞ v Ω)
    {A : Set P} (hA : IsOpen A)
    {a b : ℝ}
    {a₀ : P → E} (ha₀ : ContDiffOn ℝ ∞ a₀ A)
    {γ : P → ℝ → E}
    (hγ : ∀ p ∈ A,
      γ p a = a₀ p ∧
      IsIntegralCurveOn (γ p) (fun _ => v) (Icc a b))
    (hstay : ∀ p ∈ A, MapsTo (γ p) (Icc a b) Ω) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun p => γ p t) A := by
  exact fun _ ht => smooth_slice (flow_joint_right_on hΩ hv hA ha₀ hγ hstay) ht

theorem flow_slice_right
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : E → E} (hv : ContDiff ℝ ∞ v)
    {A : Set P} (hA : IsOpen A)
    {a b : ℝ}
    {a₀ : P → E} (ha₀ : ContDiffOn ℝ ∞ a₀ A)
    {γ : P → ℝ → E}
    (hγ : ∀ p ∈ A,
      γ p a = a₀ p ∧
      IsIntegralCurveOn (γ p) (fun _ => v) (Icc a b)) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun p => γ p t) A := by
  exact flow_slice_right_on isOpen_univ hv.contDiffOn hA ha₀ hγ
    (fun _ _ _ _ => mem_univ _)

@[deprecated_arg hA _hA (since := "2026-12-15")]
theorem contDiffOn_solutionFamily_of_stays
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : Set ℝ} (hJ : IsOpen J)
    {V : Set E} (hV : IsOpen V)
    {v : ℝ → E → E}
    (hv : ContDiffOn ℝ ∞ (uncurry v) (J ×ˢ V))
    {A : Set P} (_hA : IsOpen A)
    {a b : ℝ} (hI : Icc a b ⊆ J)
    {a₀ : P → E} (ha₀ : ContDiffOn ℝ ∞ a₀ A)
    {γ : P → ℝ → E}
    (hγ : ∀ p ∈ A,
      γ p a = a₀ p ∧ IsIntegralCurveOn (γ p) v (Icc a b))
    (hstay : ∀ p ∈ A, MapsTo (γ p) (Icc a b) V) :
    ContDiffOn ℝ ∞ (uncurry γ) (A ×ˢ Icc a b) := by
  by_cases hab : a ≤ b
  · exact contDiffOn_solutionFamily (γ := γ) (hJ.prod hV) hv ordConnected_Icc
      (left_mem_Icc.mpr hab) (ha₀.congr fun p hp => (hγ p hp).1)
      (fun p hp => (hγ p hp).2) (fun p hp _ ht => ⟨hI ht, hstay p hp ht⟩)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

theorem ode_slice_right_on
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : Set ℝ} (hJ : IsOpen J)
    {V : Set E} (hV : IsOpen V)
    {v : ℝ → E → E}
    (hv : ContDiffOn ℝ ∞ (uncurry v) (J ×ˢ V))
    {A : Set P} (hA : IsOpen A)
    {a b : ℝ}
    (hI : Icc a b ⊆ J)
    {a₀ : P → E} (ha₀ : ContDiffOn ℝ ∞ a₀ A)
    {γ : P → ℝ → E}
    (hγ : ∀ p ∈ A,
      γ p a = a₀ p ∧
      IsIntegralCurveOn (γ p) v (Icc a b))
    (hstay : ∀ p ∈ A, MapsTo (γ p) (Icc a b) V) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun p => γ p t) A := by
  exact fun _ ht => smooth_slice
    (contDiffOn_solutionFamily_of_stays hJ hV hv hA hI ha₀ hγ hstay) ht

theorem ode_slice_right
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : ℝ → E → E}
    (hv : ContDiff ℝ ∞ (uncurry v))
    {A : Set P} (hA : IsOpen A)
    {a b : ℝ}
    {a₀ : P → E} (ha₀ : ContDiffOn ℝ ∞ a₀ A)
    {γ : P → ℝ → E}
    (hγ : ∀ p ∈ A,
      γ p a = a₀ p ∧
      IsIntegralCurveOn (γ p) v (Icc a b)) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun p => γ p t) A := by
  exact ode_slice_right_on isOpen_univ isOpen_univ hv.contDiffOn hA
    (subset_univ _) ha₀ hγ (fun _ _ _ _ => mem_univ _)

@[deprecated_arg hD _hD (since := "2026-12-15"),
  deprecated_arg hcont _hcont (since := "2026-12-15")]
theorem flow_slice_smooth
    {v : E → E} (hv : ContDiff ℝ ∞ v)
    {D : Set E} (_hD : IsOpen D) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {F : E → ℝ → E}
    (hinit : ∀ x ∈ D, F x t₀ = x)
    (_hcont : ∀ x ∈ D, ContinuousOn (F x) (Icc a b))
    (hderiv : ∀ x ∈ D, ∀ t ∈ Ioo a b, HasDerivAt (F x) (v (F x t)) t) :
    ∀ t ∈ Ioo a b, ContDiffOn ℝ ∞ (fun x ↦ F x t) D := by
  have h : ContDiffOn ℝ ∞ (uncurry F) (D ×ˢ Ioo a b) :=
    contDiffOn_solutionFamily (γ := F) (v := fun _ => v) isOpen_univ
      (hv.comp contDiff_snd).contDiffOn ordConnected_Ioo ht₀
      (contDiffOn_id.congr hinit)
      (fun x hx t ht => (hderiv x hx t ht).hasDerivWithinAt)
      (fun _ _ _ _ => mem_univ _)
  exact fun _ ht => smooth_slice h ht

end UniformRestart

end Flow
end ODE
end Analysis
end DifferentialGeometry
