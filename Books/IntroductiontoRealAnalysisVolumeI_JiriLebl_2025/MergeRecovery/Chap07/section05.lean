import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section05
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import ReasLib.MergeRecovery.PrivateAccess

section

open Filter Topology

universe u v

section Chap07
section Section05

section

variable {X : Type u} [PseudoMetricSpace X]
variable {Y : Type v} [PseudoMetricSpace Y]

/- Definition 7.5.1. A function `f : X → Y` between metric spaces is
continuous at `c` if for every `ε > 0` there is `δ > 0` such that
`dist x c < δ` implies `dist (f x) (f c) < ε`. When this holds for every
`c`, the function is continuous. -/
theorem polynomial_two_vars_continuous (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : Fin 2 → ℝ => MvPolynomial.eval x p) := by
  simpa using (MvPolynomial.continuous_eval (p := p))

theorem polynomial_finite_vars_continuous {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x p) := by
  simpa using (MvPolynomial.continuous_eval (p := p))

/- Example 7.5.4. A complex-valued function on a metric space is continuous at
`c` exactly when its real and imaginary parts are continuous at `c`. -/
theorem continuousAt_complex_iff_real_im {X : Type u} [PseudoMetricSpace X]
    {f : X → ℂ} {c : X} :
    ContinuousAt f c ↔
      ContinuousAt (fun x => Complex.re (f x)) c ∧
      ContinuousAt (fun x => Complex.im (f x)) c := by
  constructor
  · intro h
    constructor
    · -- compose with the continuous real part
      simpa using! (Complex.continuous_re.continuousAt.comp (x := c) h)
    · -- compose with the continuous imaginary part
      simpa using! (Complex.continuous_im.continuousAt.comp (x := c) h)
  · rintro ⟨hre, him⟩
    -- combine the real and imaginary parts into a product
    have hprod :
        ContinuousAt (fun x => (Complex.re (f x), Complex.im (f x))) c :=
      hre.prodMk him
    have :
        ContinuousAt
          (fun x =>
            Complex.equivRealProdCLM.symm (Complex.re (f x), Complex.im (f x))) c :=
      (Complex.equivRealProdCLM.symm.continuousAt.comp (x := c) hprod)
    simpa [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using this

/- Lemma 7.5.5. A continuous function maps compact sets to compact sets. -/
lemma compact_image_of_continuous {X : Type u} [PseudoMetricSpace X]
    {Y : Type v} [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) : IsCompact (f '' K) := by
  exact hK.image hf

/- Theorem 7.5.6. A continuous real-valued function on a nonempty compact
metric space is bounded and attains both its absolute minimum and maximum. -/
theorem continuous_on_compact_real_extrema {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x_min x_max : X, ∀ x : X, f x_min ≤ f x ∧ f x ≤ f x_max := by
  classical
  have hcompact :
      IsCompact (f '' (Set.univ : Set X)) :=
    compact_image_of_continuous (X := X) (Y := ℝ) (f := f) hf isCompact_univ
  have hnonempty : (f '' (Set.univ : Set X)).Nonempty := by
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    exact ⟨f x0, ⟨x0, trivial, rfl⟩⟩
  obtain ⟨ymax, hymax⟩ := hcompact.exists_isGreatest hnonempty
  obtain ⟨ymin, hymin⟩ := hcompact.exists_isLeast hnonempty
  rcases hymax.1 with ⟨x_max, -, rfl⟩
  rcases hymin.1 with ⟨x_min, -, rfl⟩
  refine ⟨x_min, x_max, ?_⟩
  intro x
  have hx : f x ∈ f '' (Set.univ : Set X) := ⟨x, trivial, rfl⟩
  constructor
  · exact hymin.2 hx
  · exact hymax.2 hx

/- Lemma 7.5.7. A function between metric spaces is continuous at a point
exactly when every open neighborhood of its value has a preimage that is an
open neighborhood of the point. -/
lemma continuousAt_iff_preimage_open_nhds {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ ⦃U : Set Y⦄, IsOpen U → f c ∈ U →
        ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ f ⁻¹' U := by
  constructor
  · intro hf U hU hfc
    have hpre : f ⁻¹' U ∈ 𝓝 c := hf.preimage_mem_nhds (IsOpen.mem_nhds hU hfc)
    rcases mem_nhds_iff.1 hpre with ⟨V, hVsubset, hVopen, hVc⟩
    exact ⟨V, hVopen, hVc, hVsubset⟩
  · intro hU
    refine Filter.tendsto_def.2 ?_
    intro s hs
    rcases mem_nhds_iff.1 hs with ⟨U, hUsubset, hUopen, hfcU⟩
    rcases hU hUopen hfcU with ⟨V, hVopen, hVc, hVsubset⟩
    have hVmem : V ∈ 𝓝 c := hVopen.mem_nhds hVc
    have hVs : V ⊆ f ⁻¹' s := by
      intro x hx
      exact hUsubset (hVsubset hx)
    exact mem_of_superset hVmem hVs

/- Theorem 7.5.8. A function between metric spaces is continuous if and only if
for every open set in the codomain, its preimage is open in the domain. -/
theorem continuous_iff_preimage_open {f : X → Y} :
    Continuous f ↔ ∀ U : Set Y, IsOpen U → IsOpen (f ⁻¹' U) := by
  constructor
  · intro hf U hU
    exact hU.preimage hf
  · intro hU
    refine (continuous_iff_continuousAt).2 ?_
    intro c
    refine (continuousAt_iff_preimage_open_nhds (f := f) (c := c)).2 ?_
    intro U hUopen hfc
    refine ⟨f ⁻¹' U, hU U hUopen, ?_, subset_rfl⟩
    simpa using hfc

/- Example 7.5.9. For a continuous function, closed sets pull back to closed
sets. In particular, if `f : X → ℝ` is continuous, then its zero set and its
nonnegative set are closed, while the positive set is open. -/
theorem preimage_closed_of_continuous {f : X → Y} (hf : Continuous f)
    {E : Set Y} (hE : IsClosed E) : IsClosed (f ⁻¹' E) := by
  simpa using hE.preimage hf

theorem continuous_uniformContinuous_of_compact [CompactSpace X] {f : X → Y}
    (hf : Continuous f) : UniformContinuous f := by
  simpa using
    (CompactSpace.uniformContinuous_of_continuous (f := f) hf)

/- Proposition 7.5.12. If `f : [a,b] × [c,d] → ℝ` is continuous, then
`g : [c,d] → ℝ` defined by `g y = ∫ x in a..b, f (x,y)` is continuous. -/
theorem lipschitz_uniformContinuous {K : NNReal} {f : X → Y}
    (hf : LipschitzWith K f) : UniformContinuous f := by
  simpa using hf.uniformContinuous

theorem sqrt_uniformContinuous_on_Icc :
    UniformContinuous (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  simpa using
    (continuous_uniformContinuous_of_compact
      (X := Set.Icc (0 : ℝ) 1) (Y := ℝ)
      (f := fun x => Real.sqrt x)
      (hf := Real.continuous_sqrt.comp continuous_subtype_val))

theorem sqrt_not_Lipschitz_on_Icc :
    ¬ ∃ K : NNReal, LipschitzWith K (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  classical
  intro h
  rcases h with ⟨K, hK⟩
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have h := hK.dist_le_mul (x := ⟨1, by norm_num⟩) (y := ⟨0, by norm_num⟩)
    change dist (Real.sqrt (1 : ℝ)) (Real.sqrt 0) ≤ (K : ℝ) * dist (1 : ℝ) 0 at h
    have hsqrt : dist (Real.sqrt (1 : ℝ)) (Real.sqrt 0) = (1 : ℝ) := by norm_num
    have hdist : dist (1 : ℝ) 0 = (1 : ℝ) := by norm_num
    have : (1 : ℝ) ≤ (K : ℝ) * (1 : ℝ) := by simpa [hsqrt, hdist] using h
    simpa using this
  have hKpos : 0 < (K : ℝ) := lt_of_lt_of_le (by norm_num) hKge1
  set t : ℝ := 1 / (2 * (K : ℝ))
  have ht_pos : 0 < t := by
    have hden_pos : 0 < 2 * (K : ℝ) := mul_pos (by norm_num) hKpos
    exact one_div_pos.mpr hden_pos
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have ht_le_half : t ≤ 1 / 2 := by
    have hden_le : (2 : ℝ) ≤ 2 * (K : ℝ) := by nlinarith
    have htwo_pos : 0 < (2 : ℝ) := by norm_num
    have h := one_div_le_one_div_of_le htwo_pos hden_le
    simpa [t, mul_comm, mul_left_comm, mul_assoc] using h
  have htsq_le_one : t ^ 2 ≤ 1 := by
    have htsq_le_half : t ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [ht_nonneg, ht_le_half]
    have hhalf_sq_le_one : (1 / 2 : ℝ) ^ 2 ≤ 1 := by norm_num
    exact htsq_le_half.trans hhalf_sq_le_one
  set x0 : Set.Icc (0 : ℝ) 1 := ⟨t ^ 2, by exact ⟨sq_nonneg t, htsq_le_one⟩⟩
  set y0 : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hineq := hK.dist_le_mul x0 y0
  change dist (Real.sqrt (x0 : ℝ)) (Real.sqrt (y0 : ℝ))
      ≤ (K : ℝ) * dist (x0 : ℝ) (y0 : ℝ) at hineq
  simp [x0, y0] at hineq
  have hineq' : t ≤ (K : ℝ) * t ^ 2 := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg] using hineq
  have hcontr : (1 : ℝ) ≤ (K : ℝ) * t := by
    have hfactor_nonneg : 0 ≤ 1 / t := le_of_lt (one_div_pos.mpr ht_pos)
    have h := mul_le_mul_of_nonneg_left hineq' hfactor_nonneg
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    simpa [pow_two, ht_ne, mul_comm, mul_left_comm, mul_assoc] using h
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hcalc : (K : ℝ) * t = (1 : ℝ) / 2 := by
    unfold t
    field_simp [hKne]
  have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by simpa [hcalc] using hcontr
  linarith

/- Definition 7.5.14. In a metric space `(X, d)` and subset `S`, a point `p`
is a cluster point of `S` if every open ball around `p` meets `S` at some point
other than `p`. -/
end

end Section05
end Chap07
