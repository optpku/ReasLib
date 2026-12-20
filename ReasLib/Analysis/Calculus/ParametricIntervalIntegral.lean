/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Regularity of interval integrals with a parameter -/

public section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

namespace intervalIntegral

variable {P V F : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

attribute [local instance] Measure.Subtype.measureSpace

local instance (c d : ℝ) : IsFiniteMeasure (volume : Measure (Icc c d)) where
  measure_univ_lt_top := by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- Transfer an oriented integral to the compact subtype, retaining its sign. -/
theorem integral_eq_smul_integral_subtype (f : ℝ → F) (a b : ℝ) :
    (∫ t in a..b, f t) =
      (if a ≤ b then 1 else -1 : ℝ) • ∫ t : Icc (min a b) (max a b), f t := by
  rw [intervalIntegral_eq_integral_uIoc, integral_subtype measurableSet_Icc f, integral_Icc_eq_integral_Ioc]
  rfl

/-- Joint continuity along the closed interval suffices for continuity in a parameter. -/
theorem continuousOn {U : Set P} {f : P → ℝ → F}
    (hf : ContinuousOn f.uncurry (U ×ˢ uIcc a b)) :
    ContinuousOn (fun v => ∫ t in a..b, f v t) U := by
  simp_rw [integral_eq_smul_integral_subtype]
  have hmap : MapsTo (fun z : P × Icc (min a b) (max a b) => (z.1, (z.2 : ℝ)))
      (U ×ˢ univ) (U ×ˢ uIcc a b) := fun _ hz => ⟨hz.1, Subtype.property _⟩
  exact (continuousOn_integral_of_compact_support (μ := volume) isCompact_univ
    (f := fun v (t : Icc (min a b) (max a b)) => f v t) (s := U)
    (hf.comp (by fun_prop) hmap)
    (by simp)).const_smul _

/-- A continuous family of partial derivatives can be integrated over the interval.
Joint differentiability is unnecessary. -/
theorem hasFDerivAt_of_continuousOn {U : Set V} {f : V → ℝ → F} {D : V → ℝ → V →L[ℝ] F}
    (hU : IsOpen U) (hf : ContinuousOn f.uncurry (U ×ˢ uIcc a b))
    (hD : ContinuousOn D.uncurry (U ×ˢ uIcc a b))
    (hd : ∀ v ∈ U, ∀ t ∈ uIcc a b, HasFDerivAt (f · t) (D v t) v)
    {p : V} (hp : p ∈ U) :
    HasFDerivAt (fun v => ∫ t in a..b, f v t) (∫ t in a..b, D p t) p := by
  simp_rw [integral_eq_smul_integral_subtype]
  have hmap : MapsTo (fun z : V × Icc (min a b) (max a b) => (z.1, (z.2 : ℝ)))
      (U ×ˢ univ) (U ×ˢ uIcc a b) := fun _ hz => ⟨hz.1, Subtype.property _⟩
  exact (hasFDerivAt_integral_of_compactSpace (T := Icc (min a b) (max a b)) (μ := volume) (f := fun v t => f v t.val)
    (f' := fun v t => D v t.val) hU (hf.comp (by fun_prop) hmap) (hD.comp (by fun_prop) hmap)
    (fun v hv t => hd v hv t t.property) hp).const_smul _

/-- For a jointly differentiable family, compute the Fréchet derivative by integrating
the partial derivative in the first argument. -/
theorem hasFDerivAt_of_contDiffOn (f : V → ℝ → F) (U : Set V) (hU : IsOpen U)
    (a b : ℝ) (S : Set ℝ) (hS : IsOpen S) (hSI : uIcc a b ⊆ S) (p : V) (hp : p ∈ U)
    (hf : ContDiffOn ℝ 1 f.uncurry (U ×ˢ S)) :
    HasFDerivAt (fun v => ∫ t in a..b, f v t)
      (∫ t in a..b, fderiv ℝ (fun v => f v t) p) p := by
  let D (v : V) (t : ℝ) := (fderiv ℝ f.uncurry (v, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)
  have hD : ContinuousOn D.uncurry (U ×ˢ S) :=
    (hf.continuousOn_fderiv_of_isOpen (hU.prod hS) le_rfl).clm_comp continuousOn_const
  have hd (v) (hv : v ∈ U) (t) (ht : t ∈ uIcc a b) : HasFDerivAt (f · t) (D v t) v := by
    have hvt : (v, t) ∈ U ×ˢ S := ⟨hv, hSI ht⟩
    have h := ((hf.contDiffAt ((hU.prod hS).mem_nhds hvt)).differentiableAt one_ne_zero).hasFDerivAt
    exact h.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const t v))
  rw [show (∫ t in a..b, fderiv ℝ (fun v => f v t) p) = ∫ t in a..b, D p t from
    integral_congr fun t ht => (hd p hp t ht).fderiv]
  exact hasFDerivAt_of_continuousOn hU (hf.continuousOn.mono (prod_mono_right hSI))
    (hD.mono (prod_mono_right hSI)) hd hp

/-- Integrating over an oriented interval preserves smoothness on a parameter domain.
The joint domain can be any open neighborhood of the parameter cylinder. -/
theorem contDiffOn {n : ℕ∞} {U : Set V} {Ω : Set (V × ℝ)} {f : V × ℝ → F}
    (hf : ContDiffOn ℝ n f Ω) (hU : IsOpen U) (hΩ : IsOpen Ω) (hs : U ×ˢ uIcc a b ⊆ Ω) :
    ContDiffOn ℝ n (fun v => ∫ t in a..b, f (v, t)) U := by
  simp_rw [integral_eq_smul_integral_subtype]
  exact (hf.integral_compactSpace (μ := (volume : Measure (Icc (min a b) (max a b))))
    hU hΩ continuous_subtype_val (fun _ hv t => hs ⟨hv, t.property⟩)).const_smul _

/-- The global version permits any orientation, any normed target and any smoothness order. -/
theorem contDiff {n : ℕ∞} {f : V × ℝ → F} (hf : ContDiff ℝ n f) (a b : ℝ) :
    ContDiff ℝ n (fun v => ∫ t in a..b, f (v, t)) :=
  contDiffOn_univ.mp (contDiffOn hf.contDiffOn isOpen_univ isOpen_univ (subset_univ _))


/-- Smooth dependence of the segment average on its parameter and moving endpoint.
This form also applies when both endpoints coincide. -/
theorem contDiffOn_segmentAverage {n : ℕ∞} {Ω : Set (V × ℝ)} {f : V × ℝ → F}
    (hf : ContDiffOn ℝ n f Ω) (hΩ : IsOpen Ω)
    (hseg : ∀ z ∈ Ω, ∀ t ∈ uIcc a z.2, (z.1, t) ∈ Ω) :
    ContDiffOn ℝ n (fun z => ∫ t in (0 : ℝ)..1, f (z.1, a + (z.2 - a) * t)) Ω := by
  let φ (p : (V × ℝ) × ℝ) := (p.1.1, a + (p.1.2 - a) * p.2)
  have hφ : ContDiff ℝ n φ := by unfold φ; fun_prop
  have hs : Ω ×ˢ uIcc (0 : ℝ) 1 ⊆ φ ⁻¹' Ω := by
    intro p hp
    apply hseg p.1 hp.1
    have ht := lineMap_mem_segment ℝ a p.1.2 (t := p.2)
      (by simpa only [uIcc_of_le zero_le_one] using hp.2)
    simpa only [segment_eq_uIcc, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, smul_eq_mul,
      mul_comm, add_comm] using ht
  exact contDiffOn (hf.comp hφ.contDiffOn (fun _ h => h)) hΩ (hΩ.preimage hφ.continuous) hs

/-- Joint smoothness of the primitive in its parameter and upper endpoint.
The domain may have different time intervals over different parameters. -/
theorem contDiffOn_primitive {n : ℕ∞} {Ω : Set (V × ℝ)} {f : V × ℝ → F}
    (hf : ContDiffOn ℝ n f Ω) (hΩ : IsOpen Ω)
    (hseg : ∀ z ∈ Ω, ∀ t ∈ uIcc a z.2, (z.1, t) ∈ Ω) :
    ContDiffOn ℝ n (fun z => ∫ t in a..z.2, f (z.1, t)) Ω := by
  have hi := contDiffOn_segmentAverage hf hΩ hseg
  have hfac : ContDiffOn ℝ n (fun z : V × ℝ => z.2 - a) Ω := contDiffOn_snd.sub contDiffOn_const
  refine (hfac.smul hi).congr fun z _ => ?_
  change _ = (z.2 - a) • ∫ t in (0 : ℝ)..1, f (z.1, a + (z.2 - a) * t)
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    (smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) (fun t => f (z.1, t)) (z.2 - a) a).symm

variable [CompleteSpace F]

/-- Shrinking segments give uniform convergence of their averages on every
compact set of parameters. -/
theorem tendstoUniformlyOn_integral_comp_mul
    (G : P × ℝ → F) (K U : Set P) (S : Set ℝ)
    (hK : IsCompact K) (hKU : K ⊆ U) (hS : IsOpen S) (h0S : 0 ∈ S)
    (hG : ContinuousOn G (U ×ˢ S)) :
    TendstoUniformlyOn
      (fun s z => ∫ t in (0 : ℝ)..1, G (z, t * s))
      (fun z => G (z, 0)) (𝓝 0) K := by
  let W := {s : ℝ | ∀ t ∈ uIcc (0 : ℝ) 1, t * s ∈ S}
  have hW : W ∈ 𝓝 0 :=
    isCompact_uIcc.eventually_forall_mem (fun s t => t * s) S
      (fun _ _ => hS.mem_nhds (by simpa using h0S))
  let A (p : ℝ × P) := ∫ t in (0 : ℝ)..1, G (p.2, t * p.1)
  have hA : ContinuousOn A (W ×ˢ K) := by
    apply continuousOn (a := 0) (b := 1) (f := fun (p : ℝ × P) t => G (p.2, t * p.1))
    exact hG.comp (f := fun p : (ℝ × P) × ℝ => (p.1.2, p.2 * p.1.1))
      (by fun_prop) (fun _ hp => ⟨hKU hp.1.2, hp.1.1 _ hp.2⟩)
  have h0 : ContinuousOn (fun p : ℝ × P => G (p.2, 0)) (W ×ˢ K) :=
    hG.comp (continuousOn_snd.prodMk continuousOn_const) fun _ hp => ⟨hKU hp.2, h0S⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hm := hK.eventually_forall_mem_of_continuousWithinAt
    (fun s z => dist (G (z, 0)) (A (s, z))) (Iio ε) (S := W) (x₀ := 0)
    (fun z _ => Iio_mem_nhds (by simpa [A] using hε))
    (fun _ hz => (continuous_dist.comp_continuousOn (h0.prodMk hA)) _ ⟨mem_of_mem_nhds hW, hz⟩)
  rw [nhdsWithin_eq_nhds.2 hW] at hm
  exact hm

/-- The derivative may also be one-sided at the ends of a closed parameter interval.
Use the fundamental theorem on every subinterval and interchange the two integrals. -/
theorem hasDerivWithinAt_of_continuousOn {f g : ℝ → ℝ → F} {s u : ℝ} {X : Set ℝ}
    (hX : uIcc a b ⊆ X)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (X ×ˢ Icc s u))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (X ×ˢ Icc s u))
    (hd : ∀ x ∈ X, ∀ t ∈ Icc s u, HasDerivWithinAt (f x) (g x t) (Icc s u) t)
    (t : ℝ) (ht : t ∈ Icc s u) :
    HasDerivWithinAt (fun τ => ∫ x in a..b, f x τ) (∫ x in a..b, g x t) (Icc s u) t := by
  have hi (τ) (hτ : τ ∈ Icc s u) : IntervalIntegrable (fun x => f x τ) volume a b :=
    (hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hX hx, hτ⟩)).intervalIntegrable
  have hc : ContinuousOn (fun τ => ∫ x in a..b, g x τ) (Icc s u) :=
    continuousOn (f := fun τ x => g x τ)
      (hg.comp (continuousOn_snd.prodMk continuousOn_fst) (fun _ h => ⟨hX h.2, h.1⟩))
  have hstep (τ) (hτ : τ ∈ Icc s u) :
      (∫ x in a..b, f x τ) - (∫ x in a..b, f x t) = ∫ r in t..τ, ∫ x in a..b, g x r := by
    have hsub := uIcc_subset_Icc ht hτ
    have hw := hg.mono (Set.prod_mono hX hsub)
    rw [← integral_sub (hi τ hτ) (hi t ht)]
    refine Eq.trans ?_ (intervalIntegral_intervalIntegral_swap
      ((hw.integrableOn_compact (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)))
    apply integral_congr
    intro x hx
    have hfx := hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hr => ⟨hX hx, hsub hr⟩)
    have hgx := hg.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hr => ⟨hX hx, hsub hr⟩)
    refine (integral_eq_sub_of_hasDeriv_right hfx ?_ hgx.intervalIntegrable).symm
    intro r hr
    have hI : Icc s u ∈ 𝓝 r := mem_of_superset (Icc_mem_nhds hr.1 hr.2) hsub
    exact ((hd x (hX hx) r (mem_of_mem_nhds hI)).hasDerivAt hI).hasDerivWithinAt
  have hi' := (hc.mono (uIcc_subset_Icc ht ht)).intervalIntegrable (μ := volume)
  have hprim := @integral_hasDerivWithinAt_right F _ _ _ _ t t hi' (Icc s u) (Icc s u)
    (@FTCFilter.nhdsIcc t s u ⟨ht⟩)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc.continuousWithinAt ht)
  exact (hprim.add_const (∫ x in a..b, f x t)).congr
    (fun y hy => sub_eq_iff_eq_add.mp (hstep y hy)) (sub_eq_iff_eq_add.mp (hstep t ht))

end intervalIntegral

end
