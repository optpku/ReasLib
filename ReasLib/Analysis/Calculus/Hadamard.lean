/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! # Smooth divided differences and rescaling -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth extension of the divided difference across the diagonal. -/
def hadamardFactor (f : ℝ → F) (a x : ℝ) : F :=
  ∫ t in (0 : ℝ)..1, deriv f (a + (x - a) * t)

/-- A one-sided version of the divided difference. -/
def hadamardFactorWithin (f : ℝ → F) (U : Set ℝ) (a x : ℝ) : F :=
  ∫ t in (0 : ℝ)..1, derivWithin f U (a + (x - a) * t)

theorem hadamardFactorWithin_eq_hadamardFactor
    {f g : ℝ → F} {U W : Set ℝ} (hU : UniqueDiffOn ℝ U) (hW : IsOpen W)
    (heq : EqOn f g (W ∩ U)) (hg : DifferentiableOn ℝ g W)
    {a x : ℝ} (hseg : uIcc a x ⊆ W ∩ U) :
    hadamardFactorWithin f U a x = hadamardFactor g a x := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  have hr : a + (x - a) * t ∈ uIcc a x := by
    simpa only [segment_eq_uIcc, AffineMap.lineMap_apply_ring', add_comm, mul_comm] using
      (lineMap_mem_segment (𝕜 := ℝ) a x ht')
  have hpoint := hseg hr
  have hnear : f =ᶠ[𝓝[U] (a + (x - a) * t)] g := by
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hpoint.1),
      self_mem_nhdsWithin] with y hyW hyU
    exact heq ⟨hyW, hyU⟩
  dsimp only
  rw [hnear.derivWithin_eq_of_mem hpoint.2]
  exact ((hg _ hpoint.1).differentiableAt (hW.mem_nhds hpoint.1)).derivWithin
    (hU _ hpoint.2)

theorem hadamardFactorWithin_Ici_zero_eq {f : ℝ → F} {x : ℝ} (hx : 0 < x) :
    hadamardFactorWithin f (Ici 0) 0 x = hadamardFactor f 0 x := by
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall fun t ht => by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
    simp only [sub_zero, zero_add]
    exact derivWithin_of_mem_nhds (Ici_mem_nhds (mul_pos hx ht'.1))

theorem hadamardFactorWithin_self [CompleteSpace F] (f : ℝ → F) (U : Set ℝ) (a : ℝ) :
    hadamardFactorWithin f U a a = derivWithin f U a := by
  simp [hadamardFactorWithin]

/-- Joint smoothness up to the loss of one derivative. Each time fibre need
only contain the segment from the base time to the evaluation point. -/
theorem ContDiffOn.hadamardFactor_param {n : ℕ∞} {m : WithTop ℕ∞}
    {a : ℝ} {Ω : Set (E × ℝ)} {f : E × ℝ → F} (hf : ContDiffOn ℝ m f Ω)
    (h : (n : WithTop ℕ∞) + 1 ≤ m) (hΩ : IsOpen Ω)
    (hseg : ∀ z ∈ Ω, ∀ t ∈ uIcc a z.2, (z.1, t) ∈ Ω) :
    ContDiffOn ℝ n (fun p : E × ℝ => hadamardFactor (fun t => f (p.1, t)) a p.2) Ω := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ h
  have hder : ContDiffOn ℝ n (fun p : E × ℝ => deriv (fun t => f (p.1, t)) p.2) Ω := by
    apply (hfd.clm_apply (contDiffOn_const (c := ((0 : E), (1 : ℝ))))).congr
    intro p hp
    have hd : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h₁ : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f p := (hf.contDiffAt (hΩ.mem_nhds hp)).of_le h
    exact ((h₁.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
  exact intervalIntegral.contDiffOn_segmentAverage hder hΩ hseg

theorem ContDiff.hadamardFactor_param {n : ℕ∞} {m : WithTop ℕ∞}
    {f : E × ℝ → F} (hf : ContDiff ℝ m f) (h : (n : WithTop ℕ∞) + 1 ≤ m) (a : ℝ) :
    ContDiff ℝ n (fun p : E × ℝ => hadamardFactor (fun t => f (p.1, t)) a p.2) :=
  contDiffOn_univ.mp (hf.contDiffOn.hadamardFactor_param h isOpen_univ (by simp))

theorem ContDiff.hadamardFactor {n : ℕ∞} {m : WithTop ℕ∞}
    {f : ℝ → F} (hf : ContDiff ℝ m f) (h : (n : WithTop ℕ∞) + 1 ≤ m) (a : ℝ) :
    ContDiff ℝ n (_root_.hadamardFactor f a) :=
  ((hf.comp (contDiff_snd (E := ℝ))).hadamardFactor_param h a).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

theorem contDiff_rescaled_hadamardFactor
    (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : E × ℝ × ℝ =>
      q.2.1 • hadamardFactor (fun t => f (q.1, t)) 0 (q.2.2 * q.2.1)) :=
  contDiff_snd.fst.smul ((hf.hadamardFactor_param (n := ⊤) (by simp) 0).comp
    (contDiff_fst.prodMk (contDiff_snd.snd.mul contDiff_snd.fst)))

variable [CompleteSpace F]

theorem hadamardFactor_self (f : ℝ → F) (a : ℝ) :
    hadamardFactor f a a = deriv f a := by
  simp [hadamardFactor]

theorem ContDiffOn.sub_eq_smul_hadamardFactor {f : ℝ → F} {a x : ℝ}
    (hf : ContDiffOn ℝ 1 f (uIcc a x)) :
    f x - f a = (x - a) • hadamardFactor f a x := by
  rw [← intervalIntegral.integral_deriv_of_contDiffOn_uIcc hf]
  symm
  simpa only [hadamardFactor, mul_zero, mul_one, add_zero,
    add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul (deriv f) (x - a) a
      (a := (0 : ℝ)) (b := 1)

theorem ContDiff.sub_eq_smul_hadamardFactor {f : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (a x : ℝ) :
    f x - f a = (x - a) • _root_.hadamardFactor f a x :=
  ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).contDiffOn).sub_eq_smul_hadamardFactor

theorem rescaled_hadamardFactor_eq (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f)
    (p : E) (t s : ℝ) (hs : s ≠ 0) :
    t • hadamardFactor (fun r => f (p, r)) 0 (s * t) =
      s⁻¹ • (f (p, s * t) - f (p, 0)) := by
  have hsmooth : ContDiff ℝ ∞ (fun r => f (p, r)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  rw [hsmooth.sub_eq_smul_hadamardFactor 0 (s * t), sub_zero,
    smul_smul, inv_mul_cancel_left₀ hs]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rescaled_hadamardFactor_at_zero (f : E × ℝ → F) (p : E) (t : ℝ) :
    t • hadamardFactor (fun r => f (p, r)) 0 ((0 : ℝ) * t) =
      t • deriv (fun r => f (p, r)) 0 := by
  rw [zero_mul, hadamardFactor_self]

/-- Dilation of the input followed by the inverse dilation of the difference
extends smoothly through zero, with value the differential. -/
theorem exists_contDiff_rescaling {f : E → F} (hf : ContDiff ℝ ∞ f) (a : E) :
    ∃ L : ℝ × E → F, ContDiff ℝ ∞ L ∧
      (∀ x, L (0, x) = fderiv ℝ f a x) ∧
      (∀ s x, s • L (s, x) = f (a + s • x) - f a) ∧
      (∀ s, s ≠ 0 → ∀ x, L (s, x) = s⁻¹ • (f (a + s • x) - f a)) ∧
      ∀ x, L (1, x) = f (a + x) - f a := by
  let G (p : E × ℝ) := f (a + p.2 • p.1)
  let L (p : ℝ × E) := hadamardFactor (fun t => G (p.2, t)) 0 p.1
  have hg : ContDiff ℝ ∞ G := hf.comp (by fun_prop)
  have hs (s : ℝ) (x : E) : s • L (s, x) = f (a + s • x) - f a := by
    have hx : ContDiff ℝ ∞ (fun t => G (x, t)) := hg.comp (contDiff_const.prodMk contDiff_id)
    simpa only [L, G, sub_zero, zero_smul, add_zero] using
      (hx.sub_eq_smul_hadamardFactor 0 s).symm
  refine ⟨L, (hg.hadamardFactor_param (n := ⊤) (by simp) 0).comp
    (contDiff_snd.prodMk contDiff_fst), ?_, hs, ?_, ?_⟩
  · intro x
    have hp : HasDerivAt (fun t : ℝ => a + t • x) x 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add a
    have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hp
    simpa only [L, G, hadamardFactor_self, Function.comp_def, zero_smul, add_zero] using h.deriv
  · intro s hs' x
    exact (inv_smul_smul₀ hs' (L (s, x))).symm.trans (congrArg (s⁻¹ • ·) (hs s x))
  · intro x
    simpa only [one_smul] using hs 1 x

end
