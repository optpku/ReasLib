/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.C1Regularity.JointFrechetDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Parametric

/-!
# Regularity of a local flow on an open set

On each orbit the spatial derivative solves a linear equation in the Banach
space of endomorphisms. Solving for the whole operator makes smooth dependence
available without a finite basis or a uniform bound on the entire flow tube.
-/

noncomputable section

open Set Function Filter Metric
open scoped NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
  {U : Set E} {a b : ℝ} {Ω : Set (ℝ × E)}

omit [CompleteSpace E] in
theorem continuousOn_spatialCoeff (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {S : Set (E × ℝ)} (hS : S ⊆ closedBall x₀ r ×ˢ Icc tmin tmax)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 (uncurry f) Ω)
    (hg : MapsTo (fun p => (p.2, Φ p)) S Ω) :
    ContinuousOn (fun p => fderiv ℝ (f p.2) (Φ p)) S :=
  (hf.fderiv_prodMk_right (k := 0) hΩ (by simp)).continuousOn.comp
    (continuousOn_snd.prodMk (hΦ.continuousOn.mono hS)) hg

omit [CompleteSpace E] in
theorem exists_bound_spatialCoeff (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {K : Set E} {J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    (hk : K ⊆ closedBall x₀ r) (hj : J ⊆ Icc tmin tmax)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 (uncurry f) Ω)
    (hg : MapsTo (fun p => (p.2, Φ p)) (K ×ˢ J) Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ s ∈ J, ‖fderiv ℝ (f s) (Φ (x, s))‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hK.prod hJ).exists_bound_of_continuousOn
    (hΦ.continuousOn_spatialCoeff (Set.prod_mono hk hj) hΩ hf hg)
  exact ⟨max M 0, le_max_right _ _,
    fun x hx s hs => (hM (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)⟩

/-- The evolution of the spatial derivative of a flow. -/
noncomputable def spatialEvolution (f : ℝ → E → E) (Φ : E × ℝ → E) (a b t₀ : ℝ) :
    E → ℝ → E →L[ℝ] E :=
  linearODESolution (fun x s => ContinuousLinearMap.compL ℝ E E E
    (fderiv ℝ (f s) (Φ (x, s)))) a b t₀ (fun _ => ContinuousLinearMap.id ℝ E)

omit [CompleteSpace E] in
/-- Identify the derivative using any solution of the operator variational
equation. Only the reference trajectory needs to stay in the smooth domain. -/
theorem hasFDerivAt_of_operator
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x : E} {t : ℝ} (hx : closedBall x₀ r ∈ 𝓝 x)
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) (hi : Ioo a b ⊆ Icc tmin tmax)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 (uncurry f) Ω)
    (hg : ∀ s ∈ Ioo a b, (s, Φ (x,s)) ∈ Ω)
    {W : ℝ → E →L[ℝ] E} (hw : W t₀ = ContinuousLinearMap.id ℝ E)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt W ((fderiv ℝ (f s) (Φ (x,s))).comp (W s)) s) :
    HasFDerivAt Φ ((W t).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (f t (Φ (x,t))))) (x,t) := by
  refine hΦ.hasFDerivAt_of_space hx (mem_of_superset (isOpen_Ioo.mem_nhds ht) hi)
    (hf.continuousOn.continuousAt (hΩ.mem_nhds (hg t ht))) ?_
  have hA : ContinuousOn (fun s => fderiv ℝ (f s) (Φ (x,s))) (Ioo a b) :=
    (hf.fderiv_prodMk_right (k := 0) hΩ (by simp)).continuousOn.comp
      (continuousOn_id.prodMk ((hΦ.orbit_continuousOn x (mem_of_mem_nhds hx)).mono hi))
      (fun s hs => hg s hs)
  let K := Icc (min t₀ t) (max t₀ t)
  have hK : K ⊆ Ioo a b := Icc_subset_Ioo (lt_min ht₀.1 ht.1) (max_lt ht₀.2 ht.2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.mono hK)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.mp hx
  obtain ⟨L, hL⟩ := hΦ.exists_lipschitz
  have hsub := hK.trans hi
  refine hasFDerivAt_flow_of_variation (vSolution := fun v s => W s v)
    (Φ := Φ) hΩ hf hδ (show t₀ ∈ K from ⟨min_le_left _ _, le_max_left _ _⟩)
    ⟨min_le_right _ _, le_max_right _ _⟩ (fun y hy => hΦ.apply_initial y (hball hy))
    (fun y hy s hs => (hΦ.hasDerivWithinAt y (hball hy) s (hsub hs)).mono hsub)
    ⟨L, fun s hs => (hL s (hsub hs)).mono hball⟩
    (fun s hs => hg s (hK hs)) hM ?_ (fun _ => rfl)
  intro v
  refine ⟨by simp [hw], fun s hs => ?_⟩
  exact ((hd s (hK hs)).map_clm (ContinuousLinearMap.apply ℝ E v)).hasDerivWithinAt

/-- Spatial and time derivatives on any open product containing the initial
time. Only the individual orbit segment from the initial time to t needs a bound. -/
theorem hasFDerivAt_of_mapsTo
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hU : IsOpen U) (hu : U ⊆ closedBall x₀ r)
    (ht₀ : t₀ ∈ Ioo a b) (hi : Ioo a b ⊆ Icc tmin tmax)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 (uncurry f) Ω)
    (hg : MapsTo (fun p => (p.2, Φ p)) (U ×ˢ Ioo a b) Ω)
    {x : E} {t : ℝ} (hx : x ∈ U) (ht : t ∈ Ioo a b) :
    HasFDerivAt Φ ((spatialEvolution f Φ a b t₀ x t).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (f t (Φ (x, t))))) (x, t) := by
  let A := fun x s => fderiv ℝ (f s) (Φ (x, s))
  let C := fun x s => ContinuousLinearMap.compL ℝ E E E (A x s)
  have hA : ContinuousOn (uncurry A) (U ×ˢ Ioo a b) :=
    hΦ.continuousOn_spatialCoeff (Set.prod_mono hu hi) hΩ hf hg
  have hC : ContinuousOn (uncurry C) (U ×ˢ Ioo a b) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA
  refine hΦ.hasFDerivAt_of_operator (mem_of_superset (hU.mem_nhds hx) hu)
    ht₀ ht hi hΩ hf (fun s hs => @hg (x,s) ⟨hx,hs⟩)
    (W := spatialEvolution f Φ a b t₀ x) (by simp [spatialEvolution]) ?_
  exact fun s hs => linearODESolution_hasDerivAt (Z₀ := fun _ => ContinuousLinearMap.id ℝ E)
    ht₀ hC hx hs

/-- Smooth dependence to any finite order on the whole open product. -/
theorem contDiffOn_nat_of_mapsTo
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hU : IsOpen U) (hu : U ⊆ closedBall x₀ r)
    (ht₀ : t₀ ∈ Ioo a b) (hi : Ioo a b ⊆ Icc tmin tmax)
    (hΩ : IsOpen Ω) (n : ℕ) (hf : ContDiffOn ℝ (n : ℕ∞) (uncurry f) Ω)
    (hg : MapsTo (fun p => (p.2, Φ p)) (U ×ˢ Ioo a b) Ω) :
    ContDiffOn ℝ (n : ℕ∞) Φ (U ×ˢ Ioo a b) := by
  induction n with
  | zero => exact contDiffOn_zero.mpr (hΦ.continuousOn.mono (Set.prod_mono hu hi))
  | succ n ih =>
    have hfn : ContDiffOn ℝ (n : ℕ∞) (uncurry f) Ω := hf.of_le (by norm_cast; omega)
    have hgraph := (contDiffOn_snd.prodMk (ih hfn))
    have hA : ContDiffOn ℝ (n : ℕ∞)
        (fun p => fderiv ℝ (f p.2) (Φ p)) (U ×ˢ Ioo a b) :=
      (hf.fderiv_prodMk_right (k := (n : ℕ∞)) hΩ (by norm_cast)).comp hgraph hg
    have hW : ContDiffOn ℝ (n : ℕ∞) (uncurry (spatialEvolution f Φ a b t₀)) (U ×ˢ Ioo a b) :=
      linearODESolution_contDiffOn ht₀ hU n
        ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA) contDiffOn_const
    have hv : ContDiffOn ℝ (n : ℕ∞)
        (fun p => ContinuousLinearMap.toSpanSingleton ℝ (f p.2 (Φ p))) (U ×ˢ Ioo a b) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn
        (hfn.comp hgraph hg)
    rw [Nat.cast_succ, WithTop.coe_add, WithTop.coe_one]
    exact contDiffOn_succ_of_hasFDerivAt_coprod (hU.prod isOpen_Ioo) hW hv fun _ hp =>
      hΦ.hasFDerivAt_of_mapsTo hU hu ht₀ hi hΩ (hf.of_le (by norm_cast; omega)) hg hp.1 hp.2

theorem contDiffOn_infty_of_mapsTo
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hU : IsOpen U) (hu : U ⊆ closedBall x₀ r)
    (ht₀ : t₀ ∈ Ioo a b) (hi : Ioo a b ⊆ Icc tmin tmax)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ (uncurry f) Ω)
    (hg : MapsTo (fun p => (p.2, Φ p)) (U ×ˢ Ioo a b) Ω) :
    ContDiffOn ℝ ∞ Φ (U ×ˢ Ioo a b) :=
  contDiffOn_infty.mpr fun n => hΦ.contDiffOn_nat_of_mapsTo hU hu ht₀ hi hΩ n
    (hf.of_le (by exact_mod_cast le_top)) hg

end DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow
