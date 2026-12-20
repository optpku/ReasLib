/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Distribution.WeakDerivative
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
import ReasLib.MeasureTheory.Function.LpSpace.SmoothLinearCombination

/-! # Weak differentiation of weighted fluxes -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A weak derivative in one specified direction with both representatives in
the same Lᵖ space. This allows differentiating a divergence without selecting
new representatives after every product or addition. -/
structure HasLpWeakPartial (p : ℝ≥0∞) (Ω : Set E) (j : Fin d) (f g : E → ℝ) : Prop where
  mem : MemLp f p (volume.restrict Ω)
  dmem : MemLp g p (volume.restrict Ω)
  weak : DeGiorgi.HasWeakPartialDeriv j g f Ω

variable {p : ℝ≥0∞} {Ω K : Set (EuclideanSpace ℝ (Fin d))} {j : Fin d}
  {f g u v : EuclideanSpace ℝ (Fin d) → ℝ}

namespace HasLpWeakPartial

theorem chosen (hf : DeGiorgi.MemW1p p f Ω) (j : Fin d) :
    HasLpWeakPartial p Ω j f (chosenWeakPartialOrZero p j f Ω) :=
  ⟨hf.1, chosenWeakPartialOrZero_memLp_of_mem hf j,
    chosenWeakPartialOrZero_isWeakPartial_of_mem hf j⟩

theorem add (hf : HasLpWeakPartial p Ω j f g) (hu : HasLpWeakPartial p Ω j u v) (hp : 1 ≤ p) :
    HasLpWeakPartial p Ω j (f + u) (g + v) :=
  ⟨hf.mem.add hu.mem, hf.dmem.add hu.dmem,
    hf.weak.add hu.weak (hf.mem.locallyIntegrable hp) (hu.mem.locallyIntegrable hp)
      (hf.dmem.locallyIntegrable hp) (hu.dmem.locallyIntegrable hp)⟩

theorem sub (hf : HasLpWeakPartial p Ω j f g) (hu : HasLpWeakPartial p Ω j u v) (hp : 1 ≤ p) :
    HasLpWeakPartial p Ω j (f - u) (g - v) :=
  ⟨hf.mem.sub hu.mem, hf.dmem.sub hu.dmem,
    hf.weak.sub hu.weak (hf.mem.locallyIntegrable hp) (hu.mem.locallyIntegrable hp)
      (hf.dmem.locallyIntegrable hp) (hu.dmem.locallyIntegrable hp)⟩

theorem sum {ι : Type*} [Fintype ι] (hp : 1 ≤ p) (f g : ι → E → ℝ)
    (h : ∀ i, HasLpWeakPartial p Ω j (f i) (g i)) :
    HasLpWeakPartial p Ω j (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) :=
  ⟨memLp_finsetSum Finset.univ fun i _ => (h i).mem,
    memLp_finsetSum Finset.univ fun i _ => (h i).dmem,
    HasWeakDerivOn.finset_sum Finset.univ
      (fun i _ => (h i).mem.locallyIntegrable hp)
      (fun i _ => (h i).dmem.locallyIntegrable hp) (fun i _ => (h i).weak)⟩

theorem unique_of_ae (hf : HasLpWeakPartial p Ω j f g) (hu : HasLpWeakPartial p Ω j u v)
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (he : f =ᵐ[volume.restrict Ω] u) :
    g =ᵐ[volume.restrict Ω] v :=
  (hf.weak.congr_ae he .rfl).ae_eq hΩ hu.weak
    (hf.dmem.locallyIntegrable hp) (hu.dmem.locallyIntegrable hp)

/-- A smooth multiplier need only be bounded on the common compact support. -/
theorem mul (hf : HasLpWeakPartial p Ω j f g) (hp : 1 ≤ p)
    (hΩ : IsOpen Ω) (hc : IsCompact K) (hs : K ⊆ Ω)
    (hz : f =ᵐ[volume.restrict (Ω \ K)] 0)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a Ω) :
    HasLpWeakPartial p Ω j (fun x => a x * f x)
      (fun x => a x * g x + fderiv ℝ a x (EuclideanSpace.single j 1) * f x) := by
  have hD : ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x (EuclideanSpace.single j 1)) Ω :=
    (ha.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hzf : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f x = 0 :=
    (ae_restrict_sdiff_iff hc.measurableSet).mp hz
  have hzg := hf.weak.ae_zero_off hΩ hc.isClosed (hf.dmem.locallyIntegrable hp) hzf
  have ha' := ha.continuousOn.mono hs
  exact ⟨hf.mem.continuousOn_mul_of_ae_zero_off ha' hc hc.measurableSet hzf,
    (hf.dmem.continuousOn_mul_of_ae_zero_off ha' hc hc.measurableSet hzg).add
      (hf.mem.continuousOn_mul_of_ae_zero_off (hD.continuousOn.mono hs) hc hc.measurableSet hzf),
    HasWeakDerivOn.mul_contDiffOn hΩ hf.weak ha (hf.mem.locallyIntegrable hp) (hf.dmem.locallyIntegrable hp)⟩

end HasLpWeakPartial

/-- One summand of the divergence of a matrix times a vector field. -/
def fluxTerm (p : ℝ≥0∞) (Ω : Set E) (j : Fin d) (a v : E → ℝ) (x : E) : ℝ :=
  a x * chosenWeakPartialOrZero p j v Ω x + fderiv ℝ a x (EuclideanSpace.single j 1) * v x

/-- The divergence of a matrix times a vector field, expanded using the product rule. -/
def weakFlux (p : ℝ≥0∞) (Ω : Set E) (A : Fin d → Fin d → E → ℝ)
    (v : Fin d → E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, fluxTerm p Ω j (A i j) (v i) x

theorem hasLpWeakPartial_fluxTerm (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    (hc : IsCompact K) (hs : K ⊆ Ω) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a Ω)
    (hv : MemWkp 2 p v Ω) (hz : v =ᵐ[volume.restrict (Ω \ K)] 0) (j b : Fin d) :
    HasLpWeakPartial p Ω b (fluxTerm p Ω j a v)
      (fluxTerm p Ω j (fun x => fderiv ℝ a x (EuclideanSpace.single b 1)) v +
        fluxTerm p Ω j a (chosenWeakPartialOrZero p b v Ω)) := by
  have hw (i : Fin d) := (HasLpWeakPartial.chosen hv.memW1p i).mul hp hΩ hc hs hz ha
  have hD : ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x (EuclideanSpace.single b 1)) Ω :=
    (ha.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hzb := chosenWeakPartialOrZero_ae_zero_on hp (hΩ.sdiff hc.isClosed)
    sdiff_subset hz b
  have h₁ := (HasLpWeakPartial.chosen hv.memW1p j).mul hp hΩ hc hs hz hD
  have h₂ := (HasLpWeakPartial.chosen (hv.chosenWeakPartial_mem b).memW1p j).mul
    hp hΩ hc hs hzb ha
  have h := h₁.add h₂ hp
  refine ⟨(hw j).dmem, h.dmem, HasWeakDerivOn.swap (hw j).weak (hw b).weak ?_⟩
  exact h.weak.congr_ae (Eventually.of_forall fun x => add_comm _ _) .rfl

/-- Differentiation commutes with divergence. The two contributions differentiate
the coefficients and the vector field, respectively. -/
theorem hasLpWeakPartial_weakFlux (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    (hc : IsCompact K) (hs : K ⊆ Ω) {A : Fin d → Fin d → E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    {v : Fin d → E → ℝ} (hv : ∀ i, MemWkp 2 p (v i) Ω)
    (hz : ∀ i, v i =ᵐ[volume.restrict (Ω \ K)] 0) (b : Fin d) :
    HasLpWeakPartial p Ω b (weakFlux p Ω A v)
      (weakFlux p Ω (fun i j x => fderiv ℝ (A i j) x (EuclideanSpace.single b 1)) v +
        weakFlux p Ω A (fun i => chosenWeakPartialOrZero p b (v i) Ω)) := by
  have h := HasLpWeakPartial.sum hp _ _ (fun i =>
    HasLpWeakPartial.sum hp _ _ (fun j =>
      hasLpWeakPartial_fluxTerm hp hΩ hc hs (hA i j) (hv i) (hz i) j b))
  simp only [Pi.add_apply, Finset.sum_add_distrib] at h
  exact h


local notation "D" i:max u:max => chosenWeakPartialOrZero p i u Ω
local notation "∂ₑ" i:max u:max => fun x => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Pair a matrix flux with the derivative of a test function. The first
index runs over the entries of the field, the second over test directions. -/
def fluxPairing (A : Fin d → Fin d → E → ℝ) (v : Fin d → E → ℝ) (ψ : E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, A i j x * v i x * fderiv ℝ ψ x (EuclideanSpace.single j 1)

private theorem integral_double_sum {μ : Measure E} {w : Fin d → Fin d → E → ℝ}
    (h : ∀ i j, Integrable (w i j) μ) :
    (∫ x, ∑ i, ∑ j, w i j x ∂μ) = ∑ i, ∑ j, ∫ x, w i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

private theorem integrable_fluxTerm_mul (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    {a v ψ : E → ℝ} (ha : ContDiffOn ℝ ∞ a Ω) (hv : DeGiorgi.MemW1p p v Ω)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) (j : Fin d) :
    Integrable (fun x => fluxTerm p Ω j a v x * ψ x) (volume.restrict Ω) := by
  have hD : ContDiffOn ℝ ∞ (∂ₑ j a) Ω :=
    (ha.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have h := (HasLpWeakPartial.chosen hv j).dmem.locallyIntegrable hp
  simp only [fluxTerm, add_mul]
  exact (h.mul_test ha.continuousOn hψ.continuous hc hs).add
    ((hv.1.locallyIntegrable hp).mul_test hD.continuousOn hψ.continuous hc hs)

private theorem integrable_product_fderiv {u a φ : E → ℝ} (ha : ContinuousOn a Ω)
    (hu : LocallyIntegrable u (volume.restrict Ω)) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (j : Fin d) :
    Integrable (fun x => a x * u x * (∂ₑ j φ) x) (volume.restrict Ω) :=
  hu.mul_test ha ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hφs)

/-- Integration by parts with a matrix smooth only inside Ω. -/
theorem integral_fluxPairing (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    {A : Fin d → Fin d → E → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    {v : Fin d → E → ℝ} (hv : ∀ i, DeGiorgi.MemW1p p (v i) Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, fluxPairing A v ψ x) = -∫ x in Ω, weakFlux p Ω A v x * ψ x := by
  have hi (i) := (hv i).1.locallyIntegrable hp
  have hL (i j) := integrable_product_fderiv (hA i j).continuousOn (hi i) hψ hc hs j
  have hR (i j) := integrable_fluxTerm_mul hp hΩ (hA i j) (hv i) hψ hc hs j
  simp only [fluxPairing, weakFlux, Finset.sum_mul]
  rw [integral_double_sum hL, integral_double_sum hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    HasWeakDerivOn.mul_contDiffOn hΩ (HasLpWeakPartial.chosen (hv i) j).weak
      (hA i j) (hi i) ((HasLpWeakPartial.chosen (hv i) j).dmem.locallyIntegrable hp) ψ hψ hc hs

/-- Differentiate the principal part of a variational equation. Testing
against ∂ₗψ transfers one derivative to the field. All derivatives of the
coefficients enter through the single flux div((∂ₗA)v). -/
theorem integral_fluxPairing_fderiv (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    {A : Fin d → Fin d → E → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    {v : Fin d → E → ℝ} (hv : ∀ i, DeGiorgi.MemW1p p (v i) Ω)
    (l : Fin d) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    let B := fun i j => ∂ₑ l (A i j)
    Integrable (fun x => weakFlux p Ω B v x * ψ x) (volume.restrict Ω) ∧
      (∫ x in Ω, fluxPairing A v (∂ₑ l ψ) x) = (∫ x in Ω, weakFlux p Ω B v x * ψ x) -
        ∫ x in Ω, fluxPairing A (fun i => D l (v i)) ψ x := by
  intro B
  have hw (i j) := HasLpWeakPartial.chosen (hv i) j
  have hi (i) := (hv i).1.locallyIntegrable hp
  have hd (i j) := (hw i j).dmem.locallyIntegrable hp
  have hB (i j) : ContDiffOn ℝ ∞ (B i j) Ω :=
    ((hA i j).fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hF (i j) := integrable_fluxTerm_mul hp hΩ (hB i j) (hv i) hψ hc hs j
  have hL (i j) := integrable_product_fderiv (hA i j).continuousOn (hi i)
    ((hψ.fderiv_right (by simp)).clm_apply (contDiff_const (c := EuclideanSpace.single l (1 : ℝ))))
    (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs) j
  have hR (i j) := integrable_product_fderiv (hA i j).continuousOn (hd i l) hψ hc hs j
  simp only [weakFlux, Finset.sum_mul, fluxPairing]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j, ?_⟩
  rw [integral_double_sum hL, integral_double_sum hF, integral_double_sum hR,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    HasWeakDerivOn.integral_mul_fderiv_fderiv hΩ (hw i l).weak (hw i j).weak
      (hi i) (hd i l) (hd i j) (hA i j) hψ hc hs

end DifferentialGeometry.Analysis.Sobolev.Euclidean
