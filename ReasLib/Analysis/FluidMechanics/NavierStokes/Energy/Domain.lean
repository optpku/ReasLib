/-
Source: https://github.com/openai/math
-/

/-
Adapted from the cylinder and torus energy estimates in openai/math,
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! # Energy estimates from integration by parts

A spatial domain supplies a measure, three coordinate directions and a class of
admissible scalar functions with no boundary term in integration by parts.
The energy identities below apply equally to the periodic cylinder and torus.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ReasLib.NavierStokes

/-- Spatial data and boundary conditions for the three-component energy estimate. -/
structure EnergyDomain (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] where
  measure : Measure X
  frame : Fin 3 → X
  admissible : (X → ℝ) → Prop
  square_mem {f} : admissible f → admissible (fun x => (f x)^2)
  derivative_mem {f} : Differentiable ℝ f → admissible f → ∀ i,
    admissible (fun x => fderiv ℝ f x (frame i))
  integrate_by_parts {f g : X → ℝ} : ContDiff ℝ 1 f → ContDiff ℝ 1 g →
    admissible f → admissible g → ∀ i, Integrable (fun x => f x * g x) measure →
    Integrable (fun x => fderiv ℝ f x (frame i) * g x) measure →
    Integrable (fun x => f x * fderiv ℝ g x (frame i)) measure →
    (∫ x, f x * fderiv ℝ g x (frame i) ∂measure) =
      -(∫ x, fderiv ℝ f x (frame i) * g x ∂measure)

namespace EnergyDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
variable (G : EnergyDomain X)

def D (i : Fin 3) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x (G.frame i)

theorem integral_mul_D {f g : X → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : G.admissible f) (hgp : G.admissible g) (i : Fin 3)
    (hfg : Integrable (fun x => f x * g x) G.measure)
    (hdfg : Integrable (fun x => G.D i f x * g x) G.measure)
    (hfdg : Integrable (fun x => f x * G.D i g x) G.measure) :
    (∫ x, f x * G.D i g x ∂G.measure) = -(∫ x, G.D i f x * g x ∂G.measure) :=
  G.integrate_by_parts hf hg hfp hgp i hfg hdfg hfdg

abbrev div (v : X → (Fin 3 → ℝ)) (x : X) : ℝ := ∑ i, G.D i (fun y => v y i) x

abbrev lap (f : X → ℝ) (x : X) : ℝ := ∑ i, G.D i (G.D i f) x

theorem D_mul {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : X) :
    G.D i (fun y => f y * g y) x = G.D i f x * g x + f x * G.D i g x := by
  simp only [D, fderiv_fun_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem D_sub {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : X) :
    G.D i (fun y => f y - g y) x = G.D i f x - G.D i g x := by
  simp only [D, fderiv_fun_sub (hf x) (hg x), sub_apply]

theorem continuous_D {f : X → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (G.D i f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contDiff_D {f : X → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (G.D i f) := (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem integrable_mul_L2 {f g : X → ℝ}
    (hf : MemLp f 2 G.measure) (hg : MemLp g 2 G.measure) :
    Integrable (fun x => f x * g x) G.measure := hf.integrable_mul hg

theorem integrable_sq_L2 {f : X → ℝ} (hf : MemLp f 2 G.measure) :
    Integrable (fun x => (f x)^2) G.measure := by
  simpa only [sq] using G.integrable_mul_L2 hf hf

variable [OpensMeasurableSpace X]

theorem integrable_bdd_mul {a f : X → ℝ} {B : ℝ}
    (ha : Continuous a) (hb : ∀ x, |a x| ≤ B) (hf : Integrable f G.measure) :
    Integrable (fun x => a x * f x) G.measure :=
  hf.bdd_mul ha.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hb x)

/-- A divergence-free velocity transports a scalar without changing its integrated square. -/
theorem integral_transport_energy {e : X → ℝ} {v : X → (Fin 3 → ℝ)} {B : ℝ}
    (he : ContDiff ℝ 1 e) (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hep : G.admissible e) (hvp : ∀ i, G.admissible (fun x => v x i))
    (he2 : MemLp e 2 G.measure) (hDe2 : ∀ i, MemLp (G.D i e) 2 G.measure)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |G.D i (fun y => v y i) x| ≤ B)
    (hvdiv : ∀ x, G.div v x = 0) :
    (∫ x, ∑ i, v x i * e x * G.D i e x ∂G.measure) = 0 := by
  have hdi (i : Fin 3) : Integrable (fun x => G.D i (fun y => v y i) x * (e x)^2) G.measure :=
    G.integrable_bdd_mul (G.continuous_D (hv i) i) (fun x => hDvb x i) (G.integrable_sq_L2 he2)
  have hti (i : Fin 3) : Integrable (fun x => v x i * e x * G.D i e x) G.measure := by
    simpa only [mul_assoc] using G.integrable_bdd_mul (hv i).continuous (fun x => hvb x i)
      (G.integrable_mul_L2 he2 (hDe2 i))
  have hid (i : Fin 3) :
      2 * (∫ x, v x i * e x * G.D i e x ∂G.measure) =
        -(∫ x, G.D i (fun y => v y i) x * (e x)^2 ∂G.measure) := by
    have hdsq (x : X) : G.D i (fun y => (e y)^2) x = 2 * e x * G.D i e x := by
      simp only [sq, G.D_mul (he.differentiable (by norm_num)) (he.differentiable (by norm_num))]
      ring
    have hsqper : G.admissible (fun x => (e x)^2) := G.square_mem hep
    have hh := G.integral_mul_D (hv i) (he.pow 2) (hvp i) hsqper i
      (G.integrable_bdd_mul (hv i).continuous (fun x => hvb x i) (G.integrable_sq_L2 he2)) (hdi i)
      (by
        simp_rw [hdsq]
        convert (hti i).const_mul 2 using 1
        ext x
        ring)
    simpa only [hdsq, show (fun x => v x i * (2 * e x * G.D i e x)) =
      (fun x => 2 * (v x i * e x * G.D i e x)) by funext x; ring,
      integral_const_mul] using hh
  have hh : 2 * (∫ x, ∑ i, v x i * e x * G.D i e x ∂G.measure) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hti i), Finset.mul_sum]
    simp_rw [hid]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hdi i)]
    have hzero : (fun x => ∑ i, G.D i (fun y => v y i) x * (e x)^2) = (fun _ => 0) := by
      funext x
      rw [← Finset.sum_mul]
      change G.div v x * (e x)^2 = 0
      rw [hvdiv, zero_mul]
    rw [hzero, integral_zero, neg_zero]
  linarith

omit [OpensMeasurableSpace X] in
/-- The pressure gradient does no integrated work against a divergence-free field. -/
theorem integral_pressure_work {e : X → (Fin 3 → ℝ)} {q : X → ℝ}
    (he : ∀ i, ContDiff ℝ 1 (fun x => e x i)) (hq : ContDiff ℝ 1 q)
    (hep : ∀ i, G.admissible (fun x => e x i)) (hqp : G.admissible q)
    (he2 : ∀ i, MemLp (fun x => e x i) 2 G.measure)
    (hDe2 : ∀ i, MemLp (G.D i (fun x => e x i)) 2 G.measure)
    (hq2 : MemLp q 2 G.measure) (hDq2 : ∀ i, MemLp (G.D i q) 2 G.measure)
    (hediv : ∀ x, G.div e x = 0) :
    (∫ x, ∑ i, e x i * G.D i q x ∂G.measure) = 0 := by
  have h1 (i : Fin 3) := G.integrable_mul_L2 (he2 i) (hDq2 i)
  have h2 (i : Fin 3) := G.integrable_mul_L2 (hDe2 i) hq2
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  simp_rw [G.integral_mul_D (he _) hq (hep _) hqp _
    (G.integrable_mul_L2 (he2 _) hq2) (h2 _) (h1 _)]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => h2 i)]
  have hz : (fun x => ∑ i, G.D i (fun y => e y i) x * q x) = (fun _ => 0) := by
    funext x
    rw [← Finset.sum_mul]
    change G.div e x * q x = 0
    rw [hediv, zero_mul]
  rw [hz, integral_zero, neg_zero]

omit [OpensMeasurableSpace X] in
/-- Viscous work equals the negative integrated squared gradient. -/
theorem integral_laplacian_energy {e : X → ℝ}
    (he : ContDiff ℝ 2 e) (hep : G.admissible e) (he2 : MemLp e 2 G.measure)
    (hDe2 : ∀ i, MemLp (G.D i e) 2 G.measure)
    (hDDe2 : ∀ i, MemLp (G.D i (G.D i e)) 2 G.measure) :
    (∫ x, e x * G.lap e x ∂G.measure) = -(∫ x, ∑ i, (G.D i e x)^2 ∂G.measure) := by
  have hi (i : Fin 3) := G.integrable_mul_L2 he2 (hDDe2 i)
  have hi' (i : Fin 3) := G.integrable_sq_L2 (hDe2 i)
  simp only [lap, Finset.mul_sum, integral_finsetSum _ (fun i _ => hi i)]
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hid (i : Fin 3) :
      (∫ x, e x * G.D i (G.D i e) x ∂G.measure) = -(∫ x, (G.D i e x)^2 ∂G.measure) := by
    simpa only [sq] using G.integral_mul_D he1 (G.contDiff_D he i) hep
      (G.derivative_mem (he1.differentiable (by norm_num)) hep i) i
      (G.integrable_mul_L2 he2 (hDe2 i)) (G.integrable_mul_L2 (hDe2 i) (hDe2 i)) (hi i)
  simp_rw [hid]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi' i)]

theorem stretching_bound (e : (Fin 3 → ℝ)) (A : Fin 3 → Fin 3 → ℝ) {B : ℝ}
    (_hB : 0 ≤ B) (hA : ∀ i k, |A i k| ≤ B) :
    -(∑ i, ∑ k, e i * e k * A i k) ≤ 3 * B * (∑ i, (e i)^2) := by
  have hb (i k : Fin 3) : -(e i * e k * A i k) ≤ (B / 2) * ((e i)^2 + (e k)^2) := by
    have hy : |e i * e k| ≤ ((e i)^2 + (e k)^2) / 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [sq_nonneg (e i - e k), sq_nonneg (e i + e k)]
    calc
      -(e i * e k * A i k) ≤ |e i * e k * A i k| := neg_le_abs _
      _ = |e i * e k| * |A i k| := abs_mul _ _
      _ ≤ (((e i)^2 + (e k)^2) / 2) * B :=
        mul_le_mul hy (hA i k) (abs_nonneg _) (by positivity)
      _ = (B / 2) * ((e i)^2 + (e k)^2) := by ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  calc
    ∑ i, ∑ k, -(e i * e k * A i k) ≤
        ∑ i, ∑ k, (B / 2) * ((e i)^2 + (e k)^2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hb i k
    _ = 3 * B * (∑ i, (e i)^2) := by
      simp only [Fin.sum_univ_three]
      ring

abbrev energy (e : X → (Fin 3 → ℝ)) : ℝ := ∫ x, ∑ i, (e x i)^2 ∂G.measure

abbrev work (e g : X → (Fin 3 → ℝ)) : ℝ := ∫ x, ∑ i, e x i * g x i ∂G.measure

structure SliceH2 (v : X → (Fin 3 → ℝ)) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (fun x => v x i)
  per : ∀ i, G.admissible (fun x => v x i)
  square_integrable : ∀ i, MemLp (fun x => v x i) 2 G.measure
  derivative_square_integrable : ∀ i k, MemLp (G.D k (fun x => v x i)) 2 G.measure
  second_square_integrable : ∀ i k l, MemLp (G.D l (G.D k (fun x => v x i))) 2 G.measure

structure PressureH1 (q : X → ℝ) : Prop where
  smooth : ContDiff ℝ 1 q
  per : G.admissible q
  square_integrable : MemLp q 2 G.measure
  derivative_square_integrable : ∀ k, MemLp (G.D k q) 2 G.measure

omit [OpensMeasurableSpace X] in
theorem lap_sub {f g : X → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : X) : G.lap (fun y => f y - g y) x = G.lap f x - G.lap g x := by
  have hd : ∀ i, G.D i (fun y => f y - g y) = fun y => G.D i f y - G.D i g y :=
    fun i => funext (G.D_sub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) i)
  simp only [lap, hd, G.D_sub ((G.contDiff_D hf _).differentiable (by norm_num))
    ((G.contDiff_D hg _).differentiable (by norm_num)), Finset.sum_sub_distrib]

omit [OpensMeasurableSpace X] in
theorem SliceH2.sub {v U : X → (Fin 3 → ℝ)} (hv : G.SliceH2 v) (hU : G.SliceH2 U)
    (hper : ∀ i, G.admissible (fun x => v x i - U x i)) :
    G.SliceH2 (fun x i => v x i - U x i) := by
  have hd (i k : Fin 3) : G.D k (fun x => v x i - U x i) =
      fun x => G.D k (fun y => v y i) x - G.D k (fun y => U y i) x :=
    funext (G.D_sub ((hv.smooth i).differentiable (by norm_num))
      ((hU.smooth i).differentiable (by norm_num)) k)
  refine ⟨fun i => (hv.smooth i).sub (hU.smooth i),
    hper,
    fun i => (hv.square_integrable i).sub (hU.square_integrable i), ?_, ?_⟩
  · intro i k
    rw [hd]
    exact (hv.derivative_square_integrable i k).sub (hU.derivative_square_integrable i k)
  · intro i k l
    rw [hd]
    change MemLp (fun x => G.D l (fun y => G.D k (fun z => v z i) y - G.D k (fun z => U z i) y) x) 2 G.measure
    simp_rw [G.D_sub ((G.contDiff_D (hv.smooth i) k).differentiable (by norm_num))
      ((G.contDiff_D (hU.smooth i) k).differentiable (by norm_num))]
    exact (hv.second_square_integrable i k l).sub (hU.second_square_integrable i k l)

omit [OpensMeasurableSpace X] in
theorem PressureH1.sub {p q : X → ℝ} (hp : G.PressureH1 p) (hq : G.PressureH1 q)
    (hper : G.admissible (fun x => p x - q x)) :
    G.PressureH1 (fun x => p x - q x) := by
  refine ⟨hp.smooth.sub hq.smooth, hper,
    hp.square_integrable.sub hq.square_integrable, ?_⟩
  intro k
  change MemLp (fun x => G.D k (fun y => p y - q y) x) 2 G.measure
  simp_rw [G.D_sub (hp.smooth.differentiable (by norm_num))
    (hq.smooth.differentiable (by norm_num))]
  exact (hp.derivative_square_integrable k).sub (hq.derivative_square_integrable k)

omit [OpensMeasurableSpace X] in
theorem energy_eq_L2 (e : X → (Fin 3 → ℝ)) (E : Fin 3 → Lp ℝ 2 G.measure)
    (hE : ∀ i, (fun x => E i x) =ᵐ[G.measure] (fun x => e x i)) :
    G.energy e = ∑ i, ‖E i‖^2 := by
  have h2 (i : Fin 3) : MemLp (fun x => e x i) 2 G.measure := (memLp_congr_ae (hE i)).mp (Lp.memLp (E i))
  rw [energy, integral_finsetSum _ (fun i _ => G.integrable_sq_L2 (h2 i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hE i] with x hx
  simp [hx, sq]

omit [OpensMeasurableSpace X] in
/-- Vanishing energy forces each component to vanish almost everywhere. -/
theorem ae_zero_of_energy_zero {e : X → (Fin 3 → ℝ)}
    (h2 : ∀ i, MemLp (fun x => e x i) 2 G.measure) (hz : G.energy e = 0) (i : Fin 3) :
    (fun x => e x i) =ᵐ[G.measure] 0 := by
  let E (j : Fin 3) := (h2 j).toLp (fun x => e x j)
  have hE (j : Fin 3) : (fun x => E j x) =ᵐ[G.measure] (fun x => e x j) := (h2 j).coeFn_toLp
  have hsum := (G.energy_eq_L2 e E hE).symm.trans hz
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖E j‖)).mp hsum i (Finset.mem_univ i)
  have hi : E i = 0 := norm_eq_zero.mp (by nlinarith only [hsq, norm_nonneg (E i)])
  exact (hE i).symm.trans (by simpa only [hi] using Lp.coeFn_zero ℝ 2 G.measure)

omit [OpensMeasurableSpace X] in
theorem integrable_energy {e : X → (Fin 3 → ℝ)} (h2 : ∀ i, MemLp (fun x => e x i) 2 G.measure) :
    Integrable (fun x => ∑ i, (e x i)^2) G.measure :=
  integrable_finsetSum _ (fun i _ => G.integrable_sq_L2 (h2 i))

omit [OpensMeasurableSpace X] in
theorem integrable_work {e g : X → (Fin 3 → ℝ)}
    (he : ∀ i, MemLp (fun x => e x i) 2 G.measure)
    (hg : ∀ i, MemLp (fun x => g x i) 2 G.measure) :
    Integrable (fun x => ∑ i, e x i * g x i) G.measure :=
  integrable_finsetSum _ (fun i _ => G.integrable_mul_L2 (he i) (hg i))

omit [OpensMeasurableSpace X] in
theorem energy_nonneg (e : X → (Fin 3 → ℝ)) : 0 ≤ G.energy e :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The stretching bound controls the energy growth of a velocity difference. -/
theorem difference_energy_inequality
    {e de v U : X → (Fin 3 → ℝ)} {q : X → ℝ} {ν B : ℝ}
    (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (he : G.SliceH2 e)
    (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hvp : ∀ i, G.admissible (fun x => v x i))
    (hU : ∀ i, ContDiff ℝ 1 (fun x => U x i))
    (hq : G.PressureH1 q)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |G.D i (fun y => v y i) x| ≤ B)
    (hDUb : ∀ x i k, |G.D k (fun y => U y i) x| ≤ B)
    (hvdiv : ∀ x, G.div v x = 0) (hediv : ∀ x, G.div e x = 0)
    (hpde : ∀ x i,
      de x i + (∑ k, v x k * G.D k (fun y => e y i) x) +
        (∑ k, e x k * G.D k (fun y => U y i) x) =
        -G.D i q x + ν * G.lap (fun y => e y i) x) :
    G.work e de ≤ 3 * B * G.energy e := by
  have he1 (i : Fin 3) : ContDiff ℝ 1 (fun x => e x i) := (he.smooth i).of_le (by norm_num)
  let tr : X → ℝ := fun x => ∑ i, ∑ k, v x k * e x i * G.D k (fun y => e y i) x
  let st : X → ℝ := fun x => ∑ i, ∑ k, e x i * e x k * G.D k (fun y => U y i) x
  let pr : X → ℝ := fun x => ∑ i, e x i * G.D i q x
  let la : X → ℝ := fun x => ∑ i, e x i * G.lap (fun y => e y i) x
  have ht (i k : Fin 3) :
      Integrable (fun x => v x k * e x i * G.D k (fun y => e y i) x) G.measure := by
    simpa only [mul_assoc] using G.integrable_bdd_mul (hv k).continuous (fun x => hvb x k)
      (G.integrable_mul_L2 (he.square_integrable i) (he.derivative_square_integrable i k))
  have hs (i k : Fin 3) :
      Integrable (fun x => e x i * e x k * G.D k (fun y => U y i) x) G.measure := by
    simpa only [mul_comm] using G.integrable_bdd_mul (G.continuous_D (hU i) k)
      (fun x => hDUb x i k) (G.integrable_mul_L2 (he.square_integrable i) (he.square_integrable k))
  have hp (i : Fin 3) := G.integrable_mul_L2 (he.square_integrable i) (hq.derivative_square_integrable i)
  have hl (i : Fin 3) : Integrable (fun x => e x i * G.lap (fun y => e y i) x) G.measure := by
    simp only [lap, Finset.mul_sum]
    exact integrable_finsetSum _ (fun k _ =>
      G.integrable_mul_L2 (he.square_integrable i) (he.second_square_integrable i k k))
  have hti : Integrable tr G.measure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ht i k))
  have hsi : Integrable st G.measure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hs i k))
  have hpi : Integrable pr G.measure := integrable_finsetSum _ (fun i _ => hp i)
  have hli : Integrable la G.measure := integrable_finsetSum _ (fun i _ => hl i)
  have htr : (∫ x, tr x ∂G.measure) = 0 := by
    dsimp [tr]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ht i k))]
    have hid (i : Fin 3) := G.integral_transport_energy (he1 i) hv (he.per i) hvp
      (he.square_integrable i) (he.derivative_square_integrable i) hvb hDvb hvdiv
    simp_rw [hid, Finset.sum_const_zero]
  have hpr : (∫ x, pr x ∂G.measure) = 0 :=
    G.integral_pressure_work he1 hq.smooth he.per hq.per he.square_integrable
      (fun i => he.derivative_square_integrable i i) hq.square_integrable
      hq.derivative_square_integrable hediv
  have hla : (∫ x, la x ∂G.measure) ≤ 0 := by
    dsimp [la]
    rw [integral_finsetSum _ (fun i _ => hl i)]
    apply Finset.sum_nonpos
    intro i _
    rw [G.integral_laplacian_energy (he.smooth i) (he.per i) (he.square_integrable i)
      (he.derivative_square_integrable i) (fun k => he.second_square_integrable i k k)]
    exact neg_nonpos.mpr (integral_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hb : -(∫ x, st x ∂G.measure) ≤ 3 * B * G.energy e := by
    rw [← integral_neg, energy, ← integral_const_mul]
    exact integral_mono hsi.neg ((G.integrable_energy he.square_integrable).const_mul _)
      (fun x => stretching_bound (e x) (fun i k => G.D k (fun y => U y i) x) hB (hDUb x))
  have hpoint (x : X) :
      (∑ i, e x i * de x i) = -tr x - st x - pr x + ν * la x := by
    have hcomp (i : Fin 3) :
        e x i * de x i =
          -(∑ k, v x k * e x i * G.D k (fun y => e y i) x) -
          (∑ k, e x i * e x k * G.D k (fun y => U y i) x) -
          e x i * G.D i q x + ν * (e x i * G.lap (fun y => e y i) x) := by
      have hi := congrArg (fun r : ℝ => e x i * r) (hpde x i)
      simp only [mul_add, Finset.mul_sum, mul_neg] at hi
      have hswap : (∑ k, e x i * (v x k * G.D k (fun y => e y i) x)) =
          (∑ k, v x k * e x i * G.D k (fun y => e y i) x) := by
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hswap, ← mul_assoc] at hi
      simp only [lap, Fin.sum_univ_three] at hi ⊢
      nlinarith only [hi]
    simp only [hcomp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, tr, st, pr, la]
  have hw : G.work e de = -(∫ x, st x ∂G.measure) + ν * (∫ x, la x ∂G.measure) := by
    change (∫ x, (∑ i, e x i * de x i) ∂G.measure) = _
    simp_rw [hpoint]
    rw [integral_add (f := fun x => -tr x - st x - pr x) (g := fun x => ν * la x)
        ((hti.neg.sub hsi).sub hpi) (hli.const_mul _),
      integral_sub (f := fun x => -tr x - st x) (g := pr) (hti.neg.sub hsi) hpi,
      integral_sub (f := fun x => -tr x) (g := st) hti.neg hsi, integral_neg,
      integral_const_mul, htr, hpr]
    ring
  rw [hw]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hν hla)).trans hb

end EnergyDomain
end ReasLib.NavierStokes
