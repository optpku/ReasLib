/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.StampacchiaTruncation

/-! # Positive parts and approximation in the Sobolev norm

The moving indicator in the gradient formula converges by locality on the
zero set. This yields strong convergence of positive parts for every finite
exponent at least one.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Stampacchia's zero-set theorem for Sobolev witnesses: each weak-gradient
component vanishes a.e. on the zero set of the function. -/
theorem MemW1pWitness.weakGrad_ae_eq_zero_on_zeroSet
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω) :
    ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → hw.weakGrad x i = 0 := by
  intro i
  filter_upwards [hw.weakGrad_zero_on_zeroSet hΩ (by norm_num)] with x hx hu
  rw [hx hu]
  rfl

/-- Subtracting a constant preserves a `W^{1,2}` witness on finite-measure
domains. -/
noncomputable def MemW1pWitness.subConst
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} (hw : MemW1pWitness 2 u Ω) (c : ℝ) :
    MemW1pWitness 2 (fun x => u x - c) Ω :=
  { hw.subConst_of_one_le (by norm_num) hΩ c with weakGrad := hw.weakGrad }

/-- Multiply a `W^{1,2}` witness by a bounded smooth scalar factor. -/
noncomputable def MemW1pWitness.mulSmoothBounded
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    MemW1pWitness 2 (fun x => η x * u x) Ω :=
  { hw.mulSmoothBoundedP (by norm_num) hΩ hη _hC₀ _hC₁ hη_bound hη_grad_bound with
    weakGrad := fun x =>
      η x • hw.weakGrad x +
        (show E from WithLp.toLp 2 fun i => fderiv ℝ η x (EuclideanSpace.single i 1) * u x) }

/-
A compactly supported `W₀^{1,2}` witness already contains the approximation
data needed by the positive-part closure arguments.
-/
omit [NeZero d] in
theorem smoothApproxData_of_memW01p
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW01p 2 u Ω) :
    ∃ (hw : MemW1pWitness 2 u Ω) (φ : ℕ → E → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω))
        atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          2 (volume.restrict Ω))
          atTop (nhds 0) := by
  simpa [MemW01p] using hu.2

omit [NeZero d] in
theorem HasWeakPartialDeriv.of_eLpNormApprox
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {i : Fin d} {f g : E → ℝ} {ψ : ℕ → E → ℝ} {gψ : ℕ → E → ℝ}
    (hf_memLp : MemLp f 2 (volume.restrict Ω))
    (hg_memLp : MemLp g 2 (volume.restrict Ω))
    (hψ_wd : ∀ n, HasWeakPartialDeriv i (gψ n) (ψ n) Ω)
    (hψ_fun_memLp : ∀ n, MemLp (fun x => ψ n x - f x) 2 (volume.restrict Ω))
    (hψ_fun :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) 2 (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n, MemLp (fun x => gψ n x - g x) 2 (volume.restrict Ω))
    (hψ_grad :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) 2 (volume.restrict Ω))
        atTop (nhds 0)) :
    HasWeakPartialDeriv i g f Ω := by
  exact HasWeakPartialDeriv.of_tendsto_eLpNorm_sub (by norm_num)
    hf_memLp hg_memLp hψ_wd hψ_fun_memLp hψ_fun hψ_grad_memLp hψ_grad

/-! ## Indicator-Difference Convergence -/

theorem exists_subseq_tendsto_ae_of_tendsto_eLpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {ψ : ℕ → α → ℝ}
    (hψ :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) 2 μ) atTop (nhds 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => ψ (ns n) x) atTop (nhds (f x)) := by
  have htim : TendstoInMeasure μ ψ atTop f := by
    exact MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) hψ
  exact htim.exists_seq_tendsto_ae

omit [NeZero d] in
theorem tendsto_eLpNorm_indicator_diff_mul_of_tendsto_eLpNorm
    {μ : Measure E} {u G : E → ℝ} {ψ : ℕ → E → ℝ}
    (hψ_aestrong : ∀ n, AEStronglyMeasurable (ψ n) μ)
    (hu_aestrong : AEStronglyMeasurable u μ)
    (hG_memLp : MemLp G 2 μ)
    (hzero : ∀ᵐ x ∂μ, u x = 0 → G x = 0)
    (hψ :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (fun x =>
      (if 0 < ψ n x then G x else 0) -
        (if 0 < u x then G x else 0))
      2 μ) atTop (nhds 0) := by
  have h : TendstoInMeasure μ ψ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hψ
  exact ((TendstoInLp.const hG_memLp).indicator_pos (by simp) h hψ_aestrong
    hu_aestrong hzero).tendsto_eLpNorm

/-- Taking positive parts preserves strong convergence of Sobolev
functions and their weak gradients, even on unbounded open sets. -/
theorem MemW1pWitness.tendstoInLp_positivePart {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp' : p ≠ ∞)
    {u : E → ℝ} {v : ℕ → E → ℝ} (hw : MemW1pWitness p u Ω)
    (w : ∀ n, MemW1pWitness p (v n) Ω)
    (hu : TendstoInLp p (volume.restrict Ω) v u)
    (hg : TendstoInLp p (volume.restrict Ω) (fun n => (w n).weakGrad) hw.weakGrad) :
    TendstoInLp p (volume.restrict Ω) (fun n x => max (v n x) 0) (fun x => max (u x) 0) ∧
    TendstoInLp p (volume.restrict Ω) (fun n => ((w n).positivePart hΩ hp.out).weakGrad)
      (hw.positivePart hΩ hp.out).weakGrad := by
  refine ⟨hu.comp_of_norm_le hp' (Φ := fun t => max t 0)
    (continuous_id.max continuous_const) (a := 1) ?_, ?_⟩
  · intro x
    by_cases h : 0 ≤ x
    · simp [max_eq_left h]
    · simp [max_eq_right (le_of_not_ge h)]
  exact hg.indicator_pos hp' hu.tendstoInMeasure (fun n => (hu.memLpSeq n).aestronglyMeasurable)
    hu.memLp.aestronglyMeasurable (hw.weakGrad_zero_on_zeroSet hΩ hp.out)

section Lattice

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞}
  {u v : EuclideanSpace ℝ (Fin d) → ℝ}

omit [NeZero d] in
/-- A constant on a finite-measure set has zero weak gradient. -/
def MemW1pWitness.const [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    (p : ℝ≥0∞) (c : ℝ) : MemW1pWitness p (fun _ => c) Ω where
  memLp := memLp_const c
  weakGrad := 0
  weakGrad_component_memLp _ := memLp_const 0
  isWeakGrad i := by
    simpa using (HasWeakPartialDeriv.of_contDiff (i := i) (f := fun _ => c) hΩ contDiff_const)

omit [NeZero d] in
@[simp] theorem MemW1pWitness.const_weakGrad [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) (p : ℝ≥0∞) (c : ℝ) :
    (MemW1pWitness.const hΩ p c).weakGrad = 0 := rfl

/-- Use the right gradient on the tie set. By locality either choice gives
the same class almost everywhere. -/
def MemW1pWitness.pointwiseMin (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (hu : MemW1pWitness p u Ω) (hv : MemW1pWitness p v Ω) :
    MemW1pWitness p (fun x => min (u x) (v x)) Ω := by
  refine (hv.sub_of_one_le hp ((hv.sub_of_one_le hp hu).positivePart hΩ hp)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [min_def, max_def]
  split_ifs <;> linarith

@[simp] theorem MemW1pWitness.pointwiseMin_weakGrad (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (hu : MemW1pWitness p u Ω) (hv : MemW1pWitness p v Ω) :
    (hu.pointwiseMin hΩ hp hv).weakGrad = fun x => if u x < v x then hu.weakGrad x else hv.weakGrad x := by
  funext x
  change hv.weakGrad x - (if 0 < v x - u x then hv.weakGrad x - hu.weakGrad x else 0) = _
  by_cases h : u x < v x <;> simp [sub_pos, h]

/-- Pointwise maximum, with the same convention on ties. -/
def MemW1pWitness.pointwiseMax (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (hu : MemW1pWitness p u Ω) (hv : MemW1pWitness p v Ω) :
    MemW1pWitness p (fun x => max (u x) (v x)) Ω := by
  refine (hv.sub_of_one_le hp
    (((hu.sub_of_one_le hp hv).positivePart hΩ hp).const_smul (-1))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [max_def]
  split_ifs <;> linarith

@[simp] theorem MemW1pWitness.pointwiseMax_weakGrad (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (hu : MemW1pWitness p u Ω) (hv : MemW1pWitness p v Ω) :
    (hu.pointwiseMax hΩ hp hv).weakGrad = fun x => if v x < u x then hu.weakGrad x else hv.weakGrad x := by
  funext x
  change hv.weakGrad x -
    (-1 : ℝ) • (if 0 < u x - v x then hu.weakGrad x - hv.weakGrad x else 0) = _
  by_cases h : v x < u x <;> simp [sub_pos, h]

/-- Upper and lower clipping loses both endpoint gradients. -/
def MemW1pWitness.clip [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    (hp : 1 ≤ p) (hu : MemW1pWitness p u Ω) (a b : ℝ) :
    MemW1pWitness p (fun x => min (max (u x) a) b) Ω :=
  (hu.pointwiseMax hΩ hp (.const hΩ p a)).pointwiseMin hΩ hp (.const hΩ p b)

@[simp] theorem MemW1pWitness.clip_weakGrad [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hu : MemW1pWitness p u Ω) (a b : ℝ) :
    (hu.clip hΩ hp a b).weakGrad =
      fun x => if a < u x ∧ u x < b then hu.weakGrad x else 0 := by
  simp only [clip, pointwiseMin_weakGrad, pointwiseMax_weakGrad, const_weakGrad, Pi.zero_apply]
  funext x
  by_cases h : a < u x
  · simp [max_eq_left h.le, h]
  · simp [h]

end Lattice

/-- A compactly supported C¹ approximation of a function and its gradient. -/
abbrev HasW1pApproximation (Ω : Set E) (u : E → ℝ) (g : E → E) (p : ℝ≥0∞) : Prop :=
  ∃ ψ : ℕ → E → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) p (volume.restrict Ω)) atTop (nhds 0) ∧
    ∀ i : Fin d, Tendsto (fun n => eLpNorm (fun x =>
      (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - g x i) p (volume.restrict Ω))
      atTop (nhds 0)

/-- Compatibility constructor for callers carrying auxiliary data. -/
@[deprecated_arg hzero _hzero (since := "2026-12-16"),
  deprecated_arg happrox _happrox (since := "2026-12-16")]
noncomputable def MemW1pWitness.posPartOfAux
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (_hzero :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → hw.weakGrad x i = 0)
    (_happrox : HasW1pApproximation Ω u hw.weakGrad 2) :
    MemW1pWitness 2 (fun x => max (u x) 0) Ω := by
  exact hw.positivePart hΩ (by norm_num)

/-- Compatibility constructor with a prescribed approximation. -/
@[deprecated_arg happrox _happrox (since := "2026-12-16")]
noncomputable def MemW1pWitness.posPart
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (_happrox : HasW1pApproximation Ω u hw.weakGrad 2) :
    MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
  hw.positivePart hΩ (by norm_num)

end DeGiorgi
