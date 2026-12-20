/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TorusClass.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.Periodization
import ReasLib.Analysis.FluidMechanics.NavierStokes.Energy.Domain

namespace OAI

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

abbrev Space := Coord 3

abbrev Vect := Coord 3

def measure : Measure Space := volume.restrict (Icc (0 : Space) 1)

@[simp] theorem measure_univ : measure univ = 1 := by
  simp [measure, Real.volume_Icc_pi]

instance : IsProbabilityMeasure measure := ⟨measure_univ⟩

def periodic (f : Space → ℝ) : Prop := FactorsThrough f PeriodicSpace.cover

def frame (i : Fin 3) : Space := Pi.single i 1

def D (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ := fderiv ℝ f x (frame i)

abbrev div (v : Space → Vect) (x : Space) : ℝ := ∑ i, D i (fun y => v y i) x

abbrev lap (f : Space → ℝ) (x : Space) : ℝ := ∑ i, D i (D i f) x

theorem D_mul {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  simp only [D, fderiv_fun_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem D_sub {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  simp only [D, fderiv_fun_sub (hf x) (hg x), sub_apply]

theorem continuous_D {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (D i f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contDiff_D {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (D i f) := (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem integrable_continuous {f : Space → ℝ} (hf : Continuous f) :
    Integrable f measure := hf.continuousOn.integrableOn_Icc

theorem memLp_continuous {f : Space → ℝ} (hf : Continuous f) (p : ENNReal) :
    MemLp f p measure := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Space) 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Icc).mono hC)

theorem periodic_faces {f : Space → ℝ} (hp : periodic f) (i : Fin 3) (x : Coord 2) :
    f (i.insertNth 1 x) = f (i.insertNth 0 x) := by
  apply hp
  apply Periodization.cover_eq_iff.mpr
  refine ⟨Pi.single i 1,?_⟩
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp [Periodization.lattice]
  · simp [Periodization.lattice, Fin.succAbove_ne]

theorem integral_D_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : periodic f) (i : Fin 3) : (∫ x, D i f x ∂measure) = 0 := by
  let F : Fin 3 → Space → ℝ := fun j x => if j = i then f x else 0
  have hF (j : Fin 3) : ContDiff ℝ 1 (F j) := by
    by_cases hj : j = i
    · simpa [F,hj] using hf
    · simp [F,hj,contDiff_const]
  have hD (x : Space) : (∑ j : Fin 3, fderiv ℝ (F j) x (Pi.single j 1)) = D i f x := by
    have he (j : Fin 3) : fderiv ℝ (F j) x (Pi.single j 1) = if j = i then D i f x else 0 := by
      by_cases hj : j = i
      · subst j; simp [F,D,frame]
      · simp [F,hj]
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hh := integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1
    (by intro j; norm_num) F (fun j => fderiv ℝ (F j)) ∅ countable_empty
    (fun j => (hF j).continuous.continuousOn)
    (fun x _ j => ((hF j).differentiable (by norm_num) x).hasFDerivAt)
    (by simpa only [hD,measure,IntegrableOn] using integrable_continuous (continuous_D hf i))
  simp only [hD] at hh
  change (∫ x in Icc (0 : Space) 1, D i f x) = 0
  rw [hh]
  apply Finset.sum_eq_zero
  intro j _
  have he : (fun x : Coord 2 => F j (j.insertNth 1 x)) =
      (fun x : Coord 2 => F j (j.insertNth 0 x)) := by
    funext x
    by_cases hj : j = i
    · simp only [F,hj,ite_true]
      exact periodic_faces hp i x
    · simp [F,hj]
  change (∫ x in Icc ((0 : Space) ∘ j.succAbove) ((1 : Space) ∘ j.succAbove),
    F j (j.insertNth 1 x)) - (∫ x in Icc ((0 : Space) ∘ j.succAbove) ((1 : Space) ∘ j.succAbove),
    F j (j.insertNth 0 x)) = 0
  rw [he,sub_self]

theorem periodic_D {f : Space → ℝ} (_hf : Differentiable ℝ f)
    (hp : periodic f) (i : Fin 3) : periodic (D i f) := by
  intro X Y hXY
  have hz : PeriodicSpace.cover (Y-X) = 0 := by rw [PeriodicSpace.cover_sub,hXY,sub_self]
  have he : (fun q : Space => f (q+(Y-X))) = f := by
    funext q
    apply hp
    rw [PeriodicSpace.cover_add,hz,add_zero]
  have hh := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := X) (Y-X)
  rw [he,show X+(Y-X) = Y from by abel] at hh
  exact congrArg (fun L : Space →L[ℝ] ℝ => L (frame i)) hh

theorem periodic_sub {f g : Space → ℝ} (hf : periodic f) (hg : periodic g) :
    periodic (fun x => f x - g x) := fun _ _ h => by dsimp only; rw [hf h,hg h]

theorem periodic_mul {f g : Space → ℝ} (hf : periodic f) (hg : periodic g) :
    periodic (fun x => f x * g x) := fun _ _ h => by dsimp only; rw [hf h,hg h]

theorem integral_mul_D {f g : Space → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : periodic f) (hgp : periodic g) (i : Fin 3)
    (_hfg : Integrable (fun x => f x * g x) measure)
    (hdfg : Integrable (fun x => D i f x * g x) measure)
    (hfdg : Integrable (fun x => f x * D i g x) measure) :
    (∫ x, f x * D i g x ∂measure) = -(∫ x, D i f x * g x ∂measure) := by
  have hh := integral_D_eq_zero (hf.mul hg) (periodic_mul hfp hgp) i
  simp only [D_mul (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    integral_add hdfg hfdg] at hh
  linarith only [hh]

/-- Energy estimates for this geometry via its integration-by-parts formula. -/
noncomputable abbrev energyDomain : ReasLib.NavierStokes.EnergyDomain Space where
  measure := measure
  frame := frame
  admissible := periodic
  square_mem := fun hf => by simpa only [sq] using periodic_mul hf hf
  derivative_mem := fun hf hp i => periodic_D hf hp i
  integrate_by_parts := fun hf hg hp hq i hfg hdg hfd => integral_mul_D hf hg hp hq i hfg hdg hfd

theorem integrable_mul_L2 {f g : Space → ℝ}
    (hf : MemLp f 2 measure) (hg : MemLp g 2 measure) :
    Integrable (fun x => f x * g x) measure :=
  energyDomain.integrable_mul_L2 hf hg

theorem integrable_sq_L2 {f : Space → ℝ} (hf : MemLp f 2 measure) :
    Integrable (fun x => (f x)^2) measure :=
  energyDomain.integrable_sq_L2 hf

theorem integrable_bdd_mul {a f : Space → ℝ} {B : ℝ}
    (ha : Continuous a) (hb : ∀ x, |a x| ≤ B) (hf : Integrable f measure) :
    Integrable (fun x => a x * f x) measure :=
  energyDomain.integrable_bdd_mul ha hb hf

theorem integral_transport_energy {e : Space → ℝ} {v : Space → Vect} {B : ℝ}
    (he : ContDiff ℝ 1 e) (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hep : periodic e) (hvp : ∀ i, periodic (fun x => v x i))
    (he2 : MemLp e 2 measure) (hDe2 : ∀ i, MemLp (D i e) 2 measure)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |D i (fun y => v y i) x| ≤ B)
    (hvdiv : ∀ x, div v x = 0) :
    (∫ x, ∑ i, v x i * e x * D i e x ∂measure) = 0 :=
  energyDomain.integral_transport_energy (v := v) he hv hep hvp he2 hDe2 hvb hDvb hvdiv

theorem integral_pressure_work {e : Space → Vect} {q : Space → ℝ}
    (he : ∀ i, ContDiff ℝ 1 (fun x => e x i)) (hq : ContDiff ℝ 1 q)
    (hep : ∀ i, periodic (fun x => e x i)) (hqp : periodic q)
    (he2 : ∀ i, MemLp (fun x => e x i) 2 measure)
    (hDe2 : ∀ i, MemLp (D i (fun x => e x i)) 2 measure)
    (hq2 : MemLp q 2 measure) (hDq2 : ∀ i, MemLp (D i q) 2 measure)
    (hediv : ∀ x, div e x = 0) :
    (∫ x, ∑ i, e x i * D i q x ∂measure) = 0 :=
  energyDomain.integral_pressure_work (e := e) he hq hep hqp he2 hDe2 hq2 hDq2 hediv

theorem integral_laplacian_energy {e : Space → ℝ}
    (he : ContDiff ℝ 2 e) (hep : periodic e) (he2 : MemLp e 2 measure)
    (hDe2 : ∀ i, MemLp (D i e) 2 measure)
    (hDDe2 : ∀ i, MemLp (D i (D i e)) 2 measure) :
    (∫ x, e x * lap e x ∂measure) = -(∫ x, ∑ i, (D i e x)^2 ∂measure) :=
  energyDomain.integral_laplacian_energy he hep he2 hDe2 hDDe2

theorem stretching_bound (e : Vect) (A : Fin 3 → Fin 3 → ℝ) {B : ℝ}
    (_hB : 0 ≤ B) (hA : ∀ i k, |A i k| ≤ B) :
    -(∑ i, ∑ k, e i * e k * A i k) ≤ 3 * B * (∑ i, (e i)^2) :=
  ReasLib.NavierStokes.EnergyDomain.stretching_bound e A _hB hA

abbrev energy (e : Space → Vect) : ℝ := ∫ x, ∑ i, (e x i)^2 ∂measure

abbrev work (e g : Space → Vect) : ℝ := ∫ x, ∑ i, e x i * g x i ∂measure

structure SliceH2 (v : Space → Vect) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (fun x => v x i)
  per : ∀ i, periodic (fun x => v x i)
  square_integrable : ∀ i, MemLp (fun x => v x i) 2 measure
  derivative_square_integrable : ∀ i k, MemLp (D k (fun x => v x i)) 2 measure
  second_square_integrable : ∀ i k l, MemLp (D l (D k (fun x => v x i))) 2 measure

structure PressureH1 (q : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 q
  per : periodic q
  square_integrable : MemLp q 2 measure
  derivative_square_integrable : ∀ k, MemLp (D k q) 2 measure

theorem integrable_energy {e : Space → Vect} (h2 : ∀ i, MemLp (fun x => e x i) 2 measure) :
    Integrable (fun x => ∑ i, (e x i)^2) measure :=
  energyDomain.integrable_energy (e := e) h2

theorem integrable_work {e g : Space → Vect}
    (he : ∀ i, MemLp (fun x => e x i) 2 measure)
    (hg : ∀ i, MemLp (fun x => g x i) 2 measure) :
    Integrable (fun x => ∑ i, e x i * g x i) measure :=
  energyDomain.integrable_work (e := e) (g := g) he hg

theorem energy_nonneg (e : Space → Vect) : 0 ≤ energy e :=
  energyDomain.energy_nonneg e

theorem SliceH2.toEnergyDomain {v} (h : SliceH2 v) : energyDomain.SliceH2 v :=
  ⟨h.smooth, h.per, h.square_integrable, h.derivative_square_integrable, h.second_square_integrable⟩

theorem PressureH1.toEnergyDomain {q} (h : PressureH1 q) : energyDomain.PressureH1 q :=
  ⟨h.smooth, h.per, h.square_integrable, h.derivative_square_integrable⟩

theorem difference_energy_inequality
    {e de v U : Space → Vect} {q : Space → ℝ} {ν B : ℝ}
    (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (he : SliceH2 e) (_hde : ∀ i, MemLp (fun x => de x i) 2 measure)
    (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hvp : ∀ i, periodic (fun x => v x i))
    (hU : ∀ i, ContDiff ℝ 1 (fun x => U x i))
    (hq : PressureH1 q)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |D i (fun y => v y i) x| ≤ B)
    (hDUb : ∀ x i k, |D k (fun y => U y i) x| ≤ B)
    (hvdiv : ∀ x, div v x = 0) (hediv : ∀ x, div e x = 0)
    (hpde : ∀ x i,
      de x i + (∑ k, v x k * D k (fun y => e y i) x) +
        (∑ k, e x k * D k (fun y => U y i) x) =
        -D i q x + ν * lap (fun y => e y i) x) :
    work e de ≤ 3 * B * energy e :=
  energyDomain.difference_energy_inequality (v := v) (U := U) hν hB he.toEnergyDomain hv hvp hU hq.toEnergyDomain hvb hDvb hDUb hvdiv hediv hpde

theorem continuous_slice {f : ℝ → Space → ℝ} {T t : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    Continuous (f t) := by
  apply continuousOn_univ.mp
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨ht,mem_univ x⟩)

theorem continuous_time {f : ℝ → Space → ℝ} {T : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) (x : Space) :
    ContinuousOn (fun t => f t x) (Icc 0 T) :=
  hc.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ x⟩)

theorem integral_continuous {f : ℝ → Space → ℝ} {T : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, f t x ∂measure) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
    (isCompact_Icc : IsCompact (Icc (0 : Space) 1))).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro t ht
    exact (continuous_slice hc ht).aestronglyMeasurable
  · intro t ht
    exact (ae_restrict_mem measurableSet_Icc).mono (fun x hx => hC (t,x) ⟨ht,hx⟩)
  · exact integrable_const C
  · exact ae_of_all _ (fun x => continuous_time hc x)

theorem integral_hasDerivAt {f df : ℝ → Space → ℝ} {T t : ℝ}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hdc : ContinuousOn (uncurry df) (Icc 0 T ×ˢ univ))
    (hd : ∀ s ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => f r x) (df s x) (Icc 0 T) s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => ∫ x, f t x ∂measure) (∫ x, df t x ∂measure) t := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
    (isCompact_Icc : IsCompact (Icc (0 : Space) 1))).exists_bound_of_continuousOn
    (hdc.mono (prod_mono Subset.rfl (subset_univ _)))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure)
    (s := Ioo 0 T) (F := f) (F' := df) (bound := fun _ => C) (Ioo_mem_nhds ht.1 ht.2)
    (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact (continuous_slice hc ⟨hr.1.le,hr.2.le⟩).aestronglyMeasurable)
    (integrable_continuous (continuous_slice hc ⟨ht.1.le,ht.2.le⟩))
    (continuous_slice hdc ⟨ht.1.le,ht.2.le⟩).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        intro r hr
        exact hC (r,x) ⟨⟨hr.1.le,hr.2.le⟩,hx⟩)
    (integrable_const C)
    (ae_of_all _ (fun x r hr => (hd r ⟨hr.1.le,hr.2.le⟩ x).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)))
  exact hh.2

end VelocityDetection.TorusClass
end

end OAI
