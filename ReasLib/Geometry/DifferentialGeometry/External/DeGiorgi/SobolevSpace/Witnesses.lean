/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Calculus.Gradient.SMul
import ReasLib.Analysis.Calculus.Gradient.Euclidean
import ReasLib.MeasureTheory.Function.LpConvergence

/-!
# Chapter 02: Sobolev Witness Layer

This module introduces `W^{1,p}` membership predicates, explicit witnesses, and
zero-trace witness operations.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `MemW1p p f Ω μ` means `f ∈ W^{1,p}(Ω)` with respect to `μ`. -/
def MemW1p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemLp f p (μ.restrict Ω) ∧
  ∀ i : Fin d, ∃ g : E → ℝ,
    MemLp g p (μ.restrict Ω) ∧ HasWeakPartialDeriv i g f Ω

/-- An explicit `W^{1,p}` witness carrying the weak gradient. -/
structure MemW1pWitness (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) where
  /-- The function itself lies in `L^p(Ω)`. -/
  memLp : MemLp f p (μ.restrict Ω)
  /-- The weak gradient field. -/
  weakGrad : E → E
  /-- Each weak-gradient component lies in `L^p(Ω)`. -/
  weakGrad_component_memLp : ∀ i : Fin d,
    MemLp (fun x => weakGrad x i) p (μ.restrict Ω)
  /-- The displayed gradient is indeed a weak gradient. -/
  isWeakGrad : HasWeakGrad weakGrad f Ω

/-- `H¹(Ω) = W^{1,2}(Ω)`. -/
abbrev MemH1 (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  MemW1p 2 f Ω μ

/-- `W₀^{1,p}(Ω)` defined via approximation by smooth compactly supported
functions with convergence in both the function and gradient `L^p` norms. -/
def MemW01p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemW1p p f Ω μ ∧
  ∃ (hw : MemW1pWitness p f Ω μ) (φ : ℕ → E → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (μ.restrict Ω))
        atTop (nhds 0)

/-- `H₀¹(Ω) = W₀^{1,2}(Ω)`. -/
abbrev MemH01 (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  MemW01p 2 f Ω μ

/-- Choose an explicit weak-gradient witness from `W^{1,p}` membership. -/
noncomputable def MemW1p.someWitness
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : MemW1p p f Ω μ) :
    MemW1pWitness p f Ω μ := by
  rcases hf with ⟨hf_memLp, hf_grad⟩
  choose g hg_memLp hg_weak using hf_grad
  let G : E → E := fun x => WithLp.toLp 2 fun i => g i x
  exact
    { memLp := hf_memLp
      weakGrad := G
      weakGrad_component_memLp := hg_memLp
      isWeakGrad := hg_weak }

omit [NeZero d] in
/-- Forget the explicit gradient from a `W^{1,p}` witness. -/
theorem MemW1pWitness.memW1p
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : MemW1pWitness p f Ω μ) :
    MemW1p p f Ω μ := by
  refine ⟨hw.memLp, ?_⟩
  intro i
  exact ⟨fun x => hw.weakGrad x i, hw.weakGrad_component_memLp i, hw.isWeakGrad i⟩

/-- Addition of witnesses is valid whenever Lᵖ implies local integrability. -/
noncomputable def MemW1pWitness.add_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness p u Ω)
    (hv : MemW1pWitness p v Ω) :
    MemW1pWitness p (fun x => u x + v x) Ω where
  memLp := hu.memLp.add hv.memLp
  weakGrad := fun x => hu.weakGrad x + hv.weakGrad x
  weakGrad_component_memLp := by
    intro i
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ => rfl)
      ((hu.weakGrad_component_memLp i).add (hv.weakGrad_component_memLp i))
  isWeakGrad := by
    intro i
    exact (hu.isWeakGrad i).add (hv.isWeakGrad i)
      (hu.memLp.locallyIntegrable hp) (hv.memLp.locallyIntegrable hp)
      ((hu.weakGrad_component_memLp i).locallyIntegrable hp)
      ((hv.weakGrad_component_memLp i).locallyIntegrable hp)

/-- Add two `W^{1,2}` witnesses on the same domain. -/
noncomputable def MemW1pWitness.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    MemW1pWitness 2 (fun x => u x + v x) Ω :=
  { hu.add_of_one_le (by norm_num) hv with weakGrad := fun x => hu.weakGrad x + hv.weakGrad x }

noncomputable def MemW1pWitness.restrict
    {p : ℝ≥0∞} {Ω Ω' : Set E} {f : E → ℝ}
    (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω)
    (hw : MemW1pWitness p f Ω) :
    MemW1pWitness p f Ω' where
  memLp := hw.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := by
    intro i
    exact (hw.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)
  isWeakGrad := by
    intro i
    exact HasWeakPartialDeriv.restrict hΩ' hsub (hw.isWeakGrad i)

/-- Scalar multiplication commutes with each component of the weak gradient. -/
noncomputable def MemW1pWitness.const_smul {p : ℝ≥0∞}
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW1pWitness p u Ω) (c : ℝ) :
    MemW1pWitness p (fun x => c * u x) Ω where
  memLp := hu.memLp.const_mul c
  weakGrad := fun x => c • hu.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using (hu.weakGrad_component_memLp i).const_mul c
  isWeakGrad i := (hu.isWeakGrad i).const_smul c

/-- Multiply a `W^{1,2}` witness by a scalar. -/
noncomputable def MemW1pWitness.smul
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (c : ℝ) :
    MemW1pWitness 2 (fun x => c * u x) Ω :=
  { hu.const_smul c with weakGrad := fun x => c • hu.weakGrad x }

/-- Subtraction preserves the displayed weak gradient pointwise. -/
noncomputable def MemW1pWitness.sub_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} {u v : E → ℝ} (hu : MemW1pWitness p u Ω) (hv : MemW1pWitness p v Ω) :
    MemW1pWitness p (fun x => u x - v x) Ω where
  memLp := hu.memLp.sub hv.memLp
  weakGrad := fun x => hu.weakGrad x - hv.weakGrad x
  weakGrad_component_memLp i := (hu.weakGrad_component_memLp i).sub (hv.weakGrad_component_memLp i)
  isWeakGrad i := (hu.isWeakGrad i).sub (hv.isWeakGrad i)
    (hu.memLp.locallyIntegrable hp) (hv.memLp.locallyIntegrable hp)
    ((hu.weakGrad_component_memLp i).locallyIntegrable hp)
    ((hv.weakGrad_component_memLp i).locallyIntegrable hp)

/-- Subtracting a constant has no effect on the weak gradient. -/
noncomputable def MemW1pWitness.subConst_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    {u : E → ℝ} (hw : MemW1pWitness p u Ω) (c : ℝ) :
    MemW1pWitness p (fun x => u x - c) Ω where
  memLp := hw.memLp.sub (memLp_const c)
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := hw.weakGrad_component_memLp
  isWeakGrad := by
    intro i
    have h0 : HasWeakPartialDeriv i 0 (fun _ : E => c) Ω := by
      simpa [Pi.zero_def] using
        (HasWeakPartialDeriv.of_contDiff (i := i) (f := fun _ => c) hΩ contDiff_const)
    have h := (hw.isWeakGrad i).sub h0 (hw.memLp.locallyIntegrable hp)
      ((memLp_const (p := p) c).locallyIntegrable hp)
      ((hw.weakGrad_component_memLp i).locallyIntegrable hp)
      ((memLp_const (p := p) (0 : ℝ)).locallyIntegrable hp)
    rw [sub_zero] at h
    exact h

/-- Multiply a `W^{1,p}` witness by a bounded smooth scalar factor. -/
noncomputable def MemW1pWitness.mulSmoothBoundedP
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hw : MemW1pWitness p u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    MemW1pWitness p (fun x => η x * u x) Ω where
  memLp := by
    let _ := hC₀
    let _ := hC₁
    refine MemLp.of_le_mul (g := u) (c := C₀) hw.memLp ?_ ?_
    · exact hη.continuous.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        calc
          ‖η x * u x‖ = |η x| * ‖u x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
          _ ≤ C₀ * ‖u x‖ := by
            gcongr
            exact hη_bound x
  weakGrad := fun x =>
    η x • hw.weakGrad x +
      (show E from WithLp.toLp 2 fun i => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
  weakGrad_component_memLp := by
    intro i
    have hfirst : MemLp (fun x => η x * hw.weakGrad x i) p (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := fun x => hw.weakGrad x i) (c := C₀)
        (hw.weakGrad_component_memLp i) ?_ ?_
      · exact hη.continuous.aestronglyMeasurable.mul
          (hw.weakGrad_component_memLp i).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖η x * hw.weakGrad x i‖ = |η x| * ‖hw.weakGrad x i‖ := by
              rw [norm_mul, Real.norm_eq_abs]
            _ ≤ C₀ * ‖hw.weakGrad x i‖ := by
              gcongr
              exact hη_bound x
    have hderiv_cont : Continuous (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    have hsecond :
        MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) p
          (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := u) (c := C₁) hw.memLp ?_ ?_
      · exact hderiv_cont.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖
                = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := by
                    rw [norm_mul]
            _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                  gcongr
                  simpa using (ContinuousLinearMap.le_opNorm (fderiv ℝ η x)
                    (EuclideanSpace.single i (1 : ℝ)))
            _ ≤ C₁ * ‖u x‖ := by
                  gcongr
                  exact hη_grad_bound x
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ => rfl) (hfirst.add hsecond)
  isWeakGrad := by
    intro i
    simpa using HasWeakDerivOn.mul_contDiffOn hΩ
      (hw.isWeakGrad i) hη.contDiffOn
      (hw.memLp.locallyIntegrable hp)
      ((hw.weakGrad_component_memLp i).locallyIntegrable hp)

/-- A smooth compactly supported function on `ℝ^d` carries a canonical
`W^{1,p}` witness on the whole space. -/
noncomputable def MemW1pWitness.ofContDiffHasCompactSupport
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW1pWitness p f Set.univ where
  memLp := hf.continuous.memLp_of_hasCompactSupport hf_supp
  weakGrad := fun x =>
    WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
  weakGrad_component_memLp := by
    intro i
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact hderiv_smooth.continuous.memLp_of_hasCompactSupport (hf_supp.fderiv_apply (𝕜 := ℝ) _)
  isWeakGrad := by
    intro i
    simpa [PiLp.toLp_apply] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i)
        (f := f) isOpen_univ (hf.of_le (by norm_cast)))

omit [NeZero d] in
/-- The weak gradient field of a witness lies in `L^p(Ω)` as a Euclidean-space
valued map. -/
theorem MemW1pWitness.weakGrad_memLp
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp hw.weakGrad p (μ.restrict Ω) := by
  refine MemLp.of_eval_piLp ?_
  intro i
  simpa using hw.weakGrad_component_memLp i

/-- Change the presentation of an exponent, preserving the actual gradient. -/
def MemW1pWitness.castExponent {p q : ℝ≥0∞} {Ω : Set E} {μ : Measure E} {u : E → ℝ}
    (hw : MemW1pWitness p u Ω μ) (h : p = q) : MemW1pWitness q u Ω μ where
  memLp := h ▸ hw.memLp
  weakGrad := hw.weakGrad
  weakGrad_component_memLp i := h ▸ hw.weakGrad_component_memLp i
  isWeakGrad := hw.isWeakGrad

omit [NeZero d] in
@[simp] theorem MemW1pWitness.castExponent_weakGrad
    {p q : ℝ≥0∞} {Ω : Set E} {μ : Measure E} {u : E → ℝ}
    (hw : MemW1pWitness p u Ω μ) (h : p = q) :
    (hw.castExponent h).weakGrad = hw.weakGrad := rfl


/-- Change an a.e. representative without changing the chosen weak gradient. -/
def MemW1pWitness.congr
    {p : ℝ≥0∞} {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    MemW1pWitness p v Ω where
  memLp := MemLp.ae_eq huv hu.memLp
  weakGrad := hu.weakGrad
  weakGrad_component_memLp := hu.weakGrad_component_memLp
  isWeakGrad := fun j => (hu.isWeakGrad j).congr_ae huv Filter.EventuallyEq.rfl

omit [NeZero d] in
@[simp] theorem MemW1pWitness.congr_weakGrad
    {p : ℝ≥0∞} {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    (hu.congr huv).weakGrad = hu.weakGrad := rfl

omit [NeZero d] in
/-- The weak gradient on an open set is independent of the integrability
exponent and of the choice of its representative. -/
theorem MemW1pWitness.weakGrad_ae_eq_of_one_le
    {Ω : Set E} (hΩ : IsOpen Ω) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : E → ℝ} (u : MemW1pWitness p f Ω) (v : MemW1pWitness q f Ω) :
    u.weakGrad =ᵐ[volume.restrict Ω] v.weakGrad := by
  have hc (i : Fin d) :
      (fun x => u.weakGrad x i) =ᵐ[volume.restrict Ω] fun x => v.weakGrad x i :=
    (u.isWeakGrad i).ae_eq hΩ (v.isWeakGrad i)
      ((u.weakGrad_component_memLp i).locallyIntegrable hp)
      ((v.weakGrad_component_memLp i).locallyIntegrable hq)
  filter_upwards [ae_all_iff.2 hc] with x hx
  ext i
  exact hx i

omit [NeZero d] in
/-- The Euclidean norm of the weak gradient lies in `L^p(Ω)`. -/
theorem MemW1pWitness.weakGrad_norm_memLp
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp (fun x => ‖hw.weakGrad x‖) p (μ.restrict Ω) := by
  exact hw.weakGrad_memLp.norm

omit [NeZero d] in
/-- Forget the zero-trace approximation data from a `W₀^{1,p}` witness. -/
theorem MemW01p.memW1p
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : MemW01p p f Ω μ) :
    MemW1p p f Ω μ :=
  hf.1

omit [NeZero d] in
/-- The coordinatewise approximation yields convergence in both Lᵖ spaces. -/
theorem MemW1pWitness.tendstoInLp_of_approximation
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (hw : MemW1pWitness p f Ω μ)
    {φ : ℕ → E → ℝ} (hs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hc : ∀ n, HasCompactSupport (φ n))
    (h : Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0))
    (hg : ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (μ.restrict Ω))
        atTop (nhds 0)) :
    TendstoInLp p (μ.restrict Ω) φ f ∧
    TendstoInLp p (μ.restrict Ω) (fun n => gradient (φ n)) hw.weakGrad := by
  refine ⟨tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n =>
    ((hs n).continuous.memLp_of_hasCompactSupport (hc n)).restrict Ω, hw.memLp, h⟩,
      TendstoInLp.of_eval_piLp fun i => ?_⟩
  simp_rw [gradient_apply_eq_fderiv_single]
  exact tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n =>
    ((((hs n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hc n).fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω,
      hw.weakGrad_component_memLp i, hg i⟩

omit [NeZero d] in
/-- Zero boundary values expressed by approximation of a function and its gradient. -/
theorem memW01p_iff_tendstoInLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E}
    {f : E → ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts μ] :
    MemW01p p f Ω μ ↔
  ∃ (hw : MemW1pWitness p f Ω μ) (φ : ℕ → E → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    TendstoInLp p (μ.restrict Ω) φ f ∧
    TendstoInLp p (μ.restrict Ω) (fun n => gradient (φ n)) hw.weakGrad := by
  constructor
  · rintro ⟨_, hw, φ, hs, hc, ht, h, hg⟩
    exact ⟨hw, φ, hs, hc, ht, hw.tendstoInLp_of_approximation hs hc h hg⟩
  · rintro ⟨hw, φ, hs, hc, ht, h, hg⟩
    refine ⟨hw.memW1p, hw, φ, hs, hc, ht, h.tendsto_eLpNorm, fun i => ?_⟩
    simpa only [Pi.sub_apply, gradient_apply_eq_fderiv_single] using!
      (hg.eval_piLp i).tendsto_eLpNorm

section Extension

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {Ω U : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The graph of the weak gradient is closed for simultaneous strong limits. -/
noncomputable def MemW1pWitness.of_tendstoInLp
    {G : ℕ → E → E} (hu : TendstoInLp p (volume.restrict Ω) φ u)
    (hg : TendstoInLp p (volume.restrict Ω) G v)
    (hw : ∀ n, HasWeakGrad (G n) (φ n) Ω) :
    MemW1pWitness p u Ω where
  memLp := hu.memLp
  weakGrad := v
  weakGrad_component_memLp := hg.memLp.eval_piLp
  isWeakGrad i := HasWeakPartialDeriv.of_tendstoInLp hu (hg.eval_piLp i) fun n => hw n i

/-- A strong limit of smooth functions and their gradients is a Sobolev
function with the indicated weak gradient, on any domain. -/
noncomputable def MemW1pWitness.of_tendstoInLp_gradient
    (hs : ∀ n, ContDiff ℝ 1 (φ n)) (hu : TendstoInLp p (volume.restrict Ω) φ u)
    (hg : TendstoInLp p (volume.restrict Ω) (fun n => gradient (φ n)) v) :
    MemW1pWitness p u Ω :=
  .of_tendstoInLp hu hg fun n i => by
    simp only [gradient_apply_eq_fderiv_single]
    exact (HasWeakPartialDeriv.of_contDiff isOpen_univ (hs n)).mono (Set.subset_univ _)

omit [NeZero d] in
/-- Extend the smooth approximation of a zero-boundary function to the
whole space. The displayed gradient extends by zero as well. -/
theorem MemW01p.exists_tendstoInLp_indicator (hu : MemW01p p u Ω)
    (hΩ : IsOpen Ω) (hw : MemW1pWitness p u Ω) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧ (∀ n, tsupport (φ n) ⊆ Ω) ∧
      TendstoInLp p volume φ (Ω.indicator u) ∧
      TendstoInLp p volume (fun n => gradient (φ n)) (Ω.indicator hw.weakGrad) := by
  obtain ⟨w, φ, hs, hc, ht, h, k⟩ := memW01p_iff_tendstoInLp.mp hu
  have kg := k.congr (fun _ => Filter.EventuallyEq.rfl)
    (w.weakGrad_ae_eq_of_one_le hΩ hp.out hp.out hw)
  have hm := hΩ.measurableSet.nullMeasurableSet (μ := volume)
  exact ⟨φ, hs, hc, ht, h.zeroExtend hm fun n => (subset_tsupport _).trans (ht n),
    kg.zeroExtend hm fun n => (subset_tsupport _).trans (tsupport_gradient_subset.trans (ht n))⟩

/-- A zero extension restricted to any target set, with the weak gradient given pointwise. -/
noncomputable def MemW01p.zeroExtend (hu : MemW01p p u Ω)
    (hΩ : IsOpen Ω) (hw : MemW1pWitness p u Ω) (U : Set E) :
    MemW1pWitness p (Ω.indicator u) U where
  memLp := ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hw.memLp).restrict _
  weakGrad := Ω.indicator hw.weakGrad
  weakGrad_component_memLp := (((memLp_indicator_iff_restrict
    hΩ.measurableSet.nullMeasurableSet).mpr hw.weakGrad_memLp).restrict U).eval_piLp
  isWeakGrad := by
    obtain ⟨φ, hs, _, _, h, k⟩ := hu.exists_tendstoInLp_indicator hΩ hw
    exact (MemW1pWitness.of_tendstoInLp_gradient (fun n => (hs n).of_le (by simp))
      (h.mono_measure (Measure.restrict_le_self (s := U)))
      (k.mono_measure (Measure.restrict_le_self (s := U)))).isWeakGrad

omit [NeZero d] in
@[simp] theorem MemW01p.zeroExtend_weakGrad (hu : MemW01p p u Ω)
    (hΩ : IsOpen Ω) (hw : MemW1pWitness p u Ω) (U : Set E) :
    (hu.zeroExtend hΩ hw U).weakGrad = Ω.indicator hw.weakGrad := rfl

omit [NeZero d] in
theorem MemW01p.zeroExtend_weakGrad_apply (hu : MemW01p p u Ω)
    (hΩ : IsOpen Ω) (hw : MemW1pWitness p u Ω) (U : Set E) (x : E) (i : Fin d) :
    (hu.zeroExtend hΩ hw U).weakGrad x i = Ω.indicator (fun y => hw.weakGrad y i) x := by
  by_cases hx : x ∈ Ω <;> simp [hx]

omit [NeZero d] in
/-- On a larger domain, extension by zero still has zero boundary data.
Measurability of the original domain suffices. -/
theorem MemW01p.indicator (hu : MemW01p p u Ω) (hΩ : MeasurableSet Ω) (hsub : Ω ⊆ U) :
    MemW01p p (Ω.indicator u) U := by
  obtain ⟨hw, φ, hs, hc, ht, h, k⟩ := memW01p_iff_tendstoInLp.mp hu
  have hm := hΩ.nullMeasurableSet (μ := volume)
  have hle := Measure.restrict_le_self (μ := volume) (s := U)
  have hv := (h.zeroExtend hm fun n => (subset_tsupport _).trans (ht n)).mono_measure hle
  have hg := (k.zeroExtend hm fun n =>
    (subset_tsupport _).trans (tsupport_gradient_subset.trans (ht n))).mono_measure hle
  exact memW01p_iff_tendstoInLp.mpr
    ⟨MemW1pWitness.of_tendstoInLp_gradient (fun n => (hs n).of_le (by simp)) hv hg,
      φ, hs, hc, fun n => (ht n).trans hsub, hv, hg⟩

end Extension

omit [NeZero d] in
/-- The closure of the smooth tests under addition passes to every exponent at least one. -/
theorem MemW01p.add_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} {u v : E → ℝ} (hu : MemW01p p u Ω) (hv : MemW01p p v Ω) :
    MemW01p p (fun x => u x + v x) Ω := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨wu, φ, hs, hc, ht, h, hg⟩ := memW01p_iff_tendstoInLp.mp hu
  obtain ⟨wv, ψ, ks, kc, kt, k, kg⟩ := memW01p_iff_tendstoInLp.mp hv
  refine memW01p_iff_tendstoInLp.mpr ⟨wu.add_of_one_le hp wv,
    fun n x => φ n x + ψ n x, fun n => (hs n).add (ks n), fun n => (hc n).add (kc n),
    fun n => (tsupport_add (φ n) (ψ n)).trans (union_subset (ht n) (kt n)), h.add k, ?_⟩
  have heq (n : ℕ) : gradient (fun x => φ n x + ψ n x) =
      gradient (φ n) + gradient (ψ n) := by
    funext x
    exact gradient_add ((hs n).differentiable (by simp) x) ((ks n).differentiable (by simp) x)
  simp_rw [heq]
  exact hg.add kg

omit [NeZero d] in
theorem MemW01p.const_smul_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} {u : E → ℝ} (hu : MemW01p p u Ω) (c : ℝ) :
    MemW01p p (fun x => c * u x) Ω := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨wu, φ, hs, hc, ht, h, hg⟩ := memW01p_iff_tendstoInLp.mp hu
  refine memW01p_iff_tendstoInLp.mpr ⟨wu.const_smul c, fun n x => c * φ n x,
    fun n => contDiff_const.mul (hs n), fun n => (hc n).mul_left,
    fun n => (tsupport_smul_subset_right (fun _ : E => c) (φ n)).trans (ht n),
    h.const_smul c, ?_⟩
  have heq (n : ℕ) : gradient (fun x => c * φ n x) = c • gradient (φ n) := by
    funext x
    exact gradient_const_mul ((hs n).differentiable (by simp) x) c
  simp_rw [heq]
  exact hg.const_smul c

omit [NeZero d] in
/-- `H₀¹(Ω)` is closed under addition. -/
theorem MemW01p.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x + v x) Ω := by
  exact hu.add_of_one_le (by norm_num) hv

omit [NeZero d] in
/-- `H₀¹(Ω)` is closed under scalar multiplication. -/
theorem MemW01p.smul
    {Ω : Set E} {u : E → ℝ} (c : ℝ)
    (hu : MemW01p 2 u Ω) :
    MemW01p 2 (fun x => c * u x) Ω := by
  exact hu.const_smul_of_one_le (by norm_num) c

omit [NeZero d] in
/-- `H₀¹(Ω)` is closed under subtraction. -/
theorem MemW01p.sub
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x - v x) Ω := by
  simpa [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul] using hu.add (hv.smul (-1))

omit [NeZero d] in
/-- Restrict the classical gradient witness to any open set. The support need
not be contained in that set unless zero boundary values are required. -/
theorem MemW1p.of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW1p p f Ω :=
  ((MemW1pWitness.ofContDiffHasCompactSupport hf hf_supp).restrict hΩ
    (Set.subset_univ Ω)).memW1p

omit [NeZero d] in
/-- A smooth compactly supported function whose support is contained in an open
set belongs to `W₀^{1,p}` on that set. -/
theorem memW01p_of_contDiff_hasCompactSupport_subset
    {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ Ω) :
    MemW01p p f Ω := by
  let hw : MemW1pWitness p f Ω :=
    (MemW1pWitness.ofContDiffHasCompactSupport hf hf_supp).restrict hΩ (Set.subset_univ Ω)
  refine ⟨hw.memW1p, hw, fun _ => f, fun _ => hf, fun _ => hf_supp, fun _ => hf_sub, ?_, ?_⟩
  · simp
  · intro i
    simp [hw, MemW1pWitness.restrict, MemW1pWitness.ofContDiffHasCompactSupport]

omit [NeZero d] in
/-- A smooth compactly supported function belongs to `W₀^{1,p}(ℝ^d)`. -/
theorem memW01p_of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW01p p f Set.univ := by
  exact memW01p_of_contDiff_hasCompactSupport_subset isOpen_univ hf hf_supp (subset_univ _)

end DeGiorgi
