/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Flux

/-! # Weak differentiation of weighted elliptic equations -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "∂ₑ" i:max u:max => fun x => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The forcing after differentiating a divergence equation with density ρ.
The vector field v is independent of the unknown u, so the same operator
handles any choices of weak representatives and higher derivatives. -/
def differentiatedSource (p : ℝ≥0∞) (Ω : Set E) (A : Fin d → Fin d → E → ℝ)
    (ρ : E → ℝ) (l : Fin d) (u : E → ℝ) (v : Fin d → E → ℝ) (f : E → ℝ) : E → ℝ :=
  weakFlux p Ω (fun i j => ∂ₑ l (A i j)) v -
    (fun x => (∂ₑ l ρ) x * u x) + (fun x => (∂ₑ l ρ) x * f x) +
    (fun x => ρ x * chosenWeakPartialOrZero p l f Ω x)

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {A : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
  {ρ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Transfer support, integrability or estimates for a whole family using
only stability under smooth linear combinations. -/
theorem differentiatedSource_of_smoothLinearCombination {J : Type*} (p : ℝ≥0∞)
    (hΩ : IsOpen Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (l : Fin d) (u : J → E → ℝ) (v : J → Fin d → E → ℝ) (f : J → E → ℝ)
    {P : (J → E → ℝ) → Prop} (h : IsClosedUnderSmoothLinearCombinations Ω P)
    (hv : ∀ a, P (fun i => v i a))
    (hDv : ∀ a b, P (fun i => chosenWeakPartialOrZero p b (v i a) Ω))
    (hu : P u) (hf : P f) (hDf : P (fun i => chosenWeakPartialOrZero p l (f i) Ω)) :
    P (fun i => differentiatedSource p Ω A ρ l (u i) (v i) (f i)) := by
  have hd {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) (j : Fin d) :
      ContDiffOn ℝ ∞ (∂ₑ j g) Ω :=
    (hg.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  unfold differentiatedSource
  refine h.add (h.add (h.sub ?_ (h.mul (hd hρ l) hu)) (h.mul (hd hρ l) hf)) (h.mul hρ hDf)
  exact h.sum _ fun i => h.sum _ fun j => h.add
    (h.mul (hd (hA i j) l) (hDv i j)) (h.mul (hd (hd (hA i j) l) j) (hv i))

/-- A local bound for all data with the same smooth coefficients. The
exponent used for measuring the data may differ from the one used to
choose weak representatives. -/
theorem differentiatedSource_eLpNorm_le (p : ℝ≥0∞) (hΩ : IsOpen Ω)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (l : Fin d) (μ : Measure E) {K : Set E} (hc : IsCompact K)
    (hs : K ⊆ Ω) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    let N := fun h : E → ℝ => eLpNorm h q (μ.restrict K)
    let D := fun a h => chosenWeakPartialOrZero p a h Ω
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ℝ) (v : Fin d → E → ℝ) (f : E → ℝ),
      N (differentiatedSource p Ω A ρ l u v f) ≤ ENNReal.ofReal C *
        ((∑ a, (N (v a) + ∑ b, N (D b (v a)))) + N u + N f + N (D l f)) := by
  intro N D
  let J := (E → ℝ) × (Fin d → E → ℝ) × (E → ℝ)
  let S (j : J) a := N (j.2.1 a) + ∑ b, N (D b (j.2.1 a))
  let B (j : J) := (∑ a, S j a) + N j.1 + N j.2.2 + N (D l j.2.2)
  have hv (j : J) a : S j a ≤ B j :=
    (Finset.single_le_sum (f := S j) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  have h := IsClosedUnderSmoothLinearCombinations.eLpNorm μ hc hc.measurableSet hs hq
    (w := fun _ => 1) (fun _ => le_rfl) B
  have he := differentiatedSource_of_smoothLinearCombination p hΩ hA hρ l
    (fun j : J => j.1) (fun j => j.2.1) (fun j => j.2.2) h
    (fun a => ENNReal.HasPolynomialBound.of_le fun j => le_self_add.trans (hv j a))
    (fun a b => ENNReal.HasPolynomialBound.of_le fun j => by
      refine le_trans ?_ (le_add_self.trans (hv j a))
      exact Finset.single_le_sum (f := fun b => N (D b (j.2.1 a)))
        (fun _ _ => zero_le) (Finset.mem_univ b))
    (ENNReal.HasPolynomialBound.of_le fun _ => le_add_self.trans (le_self_add.trans le_self_add))
    (ENNReal.HasPolynomialBound.of_le fun _ => le_add_self.trans le_self_add)
    (ENNReal.HasPolynomialBound.of_le fun _ => le_add_self)
  obtain ⟨C, hC, hb⟩ := he.uniform
  exact ⟨C, hC, fun u v f => hb (u, v, f)⟩

/-- Differentiate a weighted weak equation in any coordinate direction.
Neither the solution nor the coefficients need compact support in Ω. -/
theorem differentiated_variational_identity {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΩ : IsOpen Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω)
    {u f : E → ℝ} {v : Fin d → E → ℝ}
    (hu : DeGiorgi.MemW1p p u Ω) (hv : ∀ i, DeGiorgi.MemW1p p (v i) Ω)
    (hf : DeGiorgi.MemW1p p f Ω)
    (hbase : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, fluxPairing A v φ x) + (∫ x in Ω, ρ x * u x * φ x) =
        ∫ x in Ω, ρ x * f x * φ x)
    (l : Fin d) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, fluxPairing A (fun i => chosenWeakPartialOrZero p l (v i) Ω) ψ x) +
      (∫ x in Ω, ρ x * chosenWeakPartialOrZero p l u Ω x * ψ x) =
      ∫ x in Ω, differentiatedSource p Ω A ρ l u v f x * ψ x := by
  have hb := hbase (∂ₑ l ψ) ((hψ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  obtain ⟨hI, hmain⟩ := integral_fluxPairing_fderiv hp hΩ hA hv l hψ hc hs
  have hibp {g : E → ℝ} (hg : DeGiorgi.MemW1p p g Ω) :=
    HasWeakDerivOn.integral_mul_fderiv_eq hΩ (HasLpWeakPartial.chosen hg l).weak hρ
      (hg.1.locallyIntegrable hp) ((HasLpWeakPartial.chosen hg l).dmem.locallyIntegrable hp)
      hψ hc hs
  have hdρ : ContinuousOn (∂ₑ l ρ) Ω :=
    (hρ.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hU := (hu.1.locallyIntegrable hp).mul_test hdρ hψ.continuous hc hs
  have hF := (hf.1.locallyIntegrable hp).mul_test hdρ hψ.continuous hc hs
  have hD := ((HasLpWeakPartial.chosen hf l).dmem.locallyIntegrable hp).mul_test
    hρ.continuousOn hψ.continuous hc hs
  rw [hmain, hibp hu, hibp hf] at hb
  simp only [differentiatedSource, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul]
  erw [integral_add ((hI.sub hU).add hF) hD, integral_add (hI.sub hU) hF, integral_sub hI hU]
  linarith

/-- Differentiate the forcing once more. The two fluxes separate the
derivative of the coefficient matrix from the derivative of the field. -/
def differentiatedSourceDeriv (p : ℝ≥0∞) (Ω : Set E) (A : Fin d → Fin d → E → ℝ)
    (ρ : E → ℝ) (a b : Fin d) (u : E → ℝ) (v : Fin d → E → ℝ) (f : E → ℝ) : E → ℝ :=
  let B := fun i j => ∂ₑ a (A i j)
  let D := fun i h => chosenWeakPartialOrZero p i h Ω
  weakFlux p Ω (fun i j => ∂ₑ b (B i j)) v + weakFlux p Ω B (fun i => D b (v i)) -
    (fun x => (∂ₑ a ρ) x * D b u x + (∂ₑ b (∂ₑ a ρ)) x * u x) +
    (fun x => (∂ₑ a ρ) x * D b f x + (∂ₑ b (∂ₑ a ρ)) x * f x) +
    (fun x => ρ x * D b (D a f) x + (∂ₑ b ρ) x * D a f x)

theorem hasLpWeakPartial_differentiatedSource {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΩ : IsOpen Ω) {K : Set E} (hc : IsCompact K) (hs : K ⊆ Ω)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (a b : Fin d) {u f : E → ℝ} {v : Fin d → E → ℝ}
    (hu : DeGiorgi.MemW1p p u Ω) (hz : u =ᵐ[volume.restrict (Ω \ K)] 0)
    (hv : ∀ i, MemWkp 2 p (v i) Ω) (hzv : ∀ i, v i =ᵐ[volume.restrict (Ω \ K)] 0)
    (hf : MemWkp 2 p f Ω) (hzf : f =ᵐ[volume.restrict (Ω \ K)] 0) :
    HasLpWeakPartial p Ω b (differentiatedSource p Ω A ρ a u v f)
      (differentiatedSourceDeriv p Ω A ρ a b u v f) := by
  have hd {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) : ContDiffOn ℝ ∞ (∂ₑ a g) Ω :=
    (hg.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hw := hasLpWeakPartial_weakFlux hp hΩ hc hs (fun i j => hd (hA i j)) hv hzv b
  have h₁ := (HasLpWeakPartial.chosen hu b).mul hp hΩ hc hs hz (hd hρ)
  have h₂ := (HasLpWeakPartial.chosen hf.memW1p b).mul hp hΩ hc hs hzf (hd hρ)
  have h₃ := (HasLpWeakPartial.chosen (hf.chosenWeakPartial_mem a).memW1p b).mul hp hΩ hc hs
    (chosenWeakPartialOrZero_ae_zero_on hp (hΩ.sdiff hc.isClosed) sdiff_subset hzf a) hρ
  exact ((hw.sub h₁ hp).add h₂ hp).add h₃ hp

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
