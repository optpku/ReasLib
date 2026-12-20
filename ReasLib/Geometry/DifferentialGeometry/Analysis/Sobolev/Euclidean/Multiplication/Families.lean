/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.MeasureTheory.Function.LpSpace.SmoothLinearCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.HigherOrderBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant

/-! # Polynomial bounds on families of weak derivatives -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {J : Type*}
variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Sobolev regularity, support and growth for a family with a common compact support. -/
def HasWkpBound (k : ℕ) (p : ℝ≥0∞) (Ω K : Set E) (w : J → ℝ)
    (A : J → ℝ≥0∞) (f : J → E → ℝ) : Prop :=
  (∀ i, MemWkp (d := d) k p (f i) Ω) ∧
  (∀ i, f i =ᵐ[volume.restrict (Ω \ K)] (fun _ => 0)) ∧
  ENNReal.HasPolynomialBound w A (fun i => iteratedWeakSobolevNorm (d := d) k p (f i) Ω)

section

variable {k : ℕ} {p : ℝ≥0∞} {Ω K : Set (EuclideanSpace ℝ (Fin d))} {w : J → ℝ}
  {A : J → ℝ≥0∞} {f : J → EuclideanSpace ℝ (Fin d) → ℝ}

theorem HasWkpBound.of_bound (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hf : ∀ i, MemWkp (d := d) k p (f i) Ω)
    (hz : ∀ i, ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f i x = 0)
    (hb : ENNReal.HasPolynomialBound w A (fun i => iteratedWeakSobolevNorm k p (f i) Ω)) :
    HasWkpBound k p Ω K w A f := by
  refine ⟨hf, fun i => ?_, hb⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' (hΩ.measurableSet.diff hK.measurableSet)]
  exact ((ae_restrict_iff' hΩ.measurableSet).mp (hz i)).mono fun _ hx h => hx h.1 h.2

theorem HasWkpBound.of_le (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hf : ∀ i, MemWkp (d := d) k p (f i) Ω)
    (hz : ∀ i, ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f i x = 0)
    (hle : ∀ i, iteratedWeakSobolevNorm (d := d) k p (f i) Ω ≤ A i) :
    HasWkpBound k p Ω K w A f := by
  exact of_bound hΩ hK hf hz (ENNReal.HasPolynomialBound.of_le hle)

theorem HasWkpBound.mono (hf : HasWkpBound k p Ω K w A f)
    {L : Set E} (hKL : K ⊆ L) {B : J → ℝ≥0∞} (hAB : ∀ i, A i ≤ B i) :
    HasWkpBound k p Ω L w B f := by
  refine ⟨hf.1, fun i => ?_, hf.2.2.mono_envelope hAB⟩
  exact (hf.2.1 i).filter_mono (ae_mono (Measure.restrict_mono
    (show Ω \ L ⊆ Ω \ K from fun _ hx => ⟨hx.1, fun h' => hx.2 (hKL h')⟩) le_rfl))

theorem HasWkpBound.le_order {m : ℕ} (hf : HasWkpBound k p Ω K w A f) (hm : m ≤ k) :
    HasWkpBound m p Ω K w A f :=
  ⟨fun i => (hf.1 i).le_of_le hm, hf.2.1, hf.2.2.mono fun i => wkpNorm_mono_order hm (f i) Ω⟩

theorem HasWkpBound.weakPartial (hf : HasWkpBound (k + 1) p Ω K w A f)
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hK : IsClosed K)
    {l : Fin d} {g : J → E → ℝ} (hg : ∀ i, MemLp (g i) p (volume.restrict Ω))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv l (g i) (f i) Ω) :
    HasWkpBound k p Ω K w A g := by
  have h := fun i => (hf.1 i).mem_and_norm_le_of_hasWeakPartialDeriv hp hΩ
    ((hg i).locallyIntegrable hp) (hw i)
  refine ⟨fun i => (h i).1, fun i => ?_, hf.2.2.mono fun i => (h i).2⟩
  exact (hw i).ae_zero_on (hΩ.sdiff hK) Set.sdiff_subset
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (((hg i).mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).locallyIntegrable hp))
    (hf.2.1 i)

/-- Taking any block of mixed partials preserves the common bound and
the common essential support, even for a zero-dimensional domain. -/
theorem HasWkpBound.iterPartial {m k' : ℕ} (hf : HasWkpBound k p Ω K w A f)
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hK : IsClosed K)
    (δ : Fin m → Fin d) (hk : k' + m ≤ k) :
    HasWkpBound k' p Ω K w A (fun i => iterWeakPartial p m δ (f i) Ω) :=
  ⟨fun i => ((hf.1 i).le_of_le hk).iterWeakPartial_mem δ,
   fun i => iterWeakPartial_ae_zero_on hp (hΩ.sdiff hK) Set.sdiff_subset (hf.2.1 i) δ,
   hf.2.2.mono fun i => (wkpNorm_iterWeakPartial_le k' (f i) δ).trans
    (wkpNorm_mono_order hk (f i) Ω)⟩

theorem HasWkpBound.chosenPartial (hf : HasWkpBound (k + 1) p Ω K w A f)
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hK : IsClosed K) (l : Fin d) :
    HasWkpBound k p Ω K w A (fun i => chosenWeakPartialOrZero p l (f i) Ω) :=
  hf.weakPartial hp hΩ hK (fun i => chosenWeakPartialOrZero_memLp l (f i))
    (fun i => chosenWeakPartialOrZero_isWeakPartial_of_mem (hf.1 i).memW1p l)

theorem HasWkpBound.const_mul_of_ae_eq (hf : HasWkpBound k p Ω K w A f)
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (c : J → ℝ)
    {g : J → E → ℝ} (heq : ∀ i, g i =ᵐ[volume.restrict Ω] fun x => c i * f i x)
    {B : J → ℝ≥0∞} (hB : ∀ i, ENNReal.ofReal ‖c i‖ * A i ≤ B i) :
    HasWkpBound k p Ω K w B g := by
  have h := fun i => (hf.1 i).const_smul_of_ae_eq hp hΩ _ (heq i)
  refine ⟨fun i => (h i).1, fun i => ?_, ?_⟩
  · have he := (heq i).filter_mono
      (ae_mono (Measure.restrict_mono (show Ω \ K ⊆ Ω from Set.sdiff_subset) le_rfl))
    filter_upwards [he, hf.2.1 i] with x hx hx'
    rw [hx, hx', mul_zero]
  · exact (hf.2.2.scale _ hB).mono fun i => (h i).2.le

theorem HasWkpBound.congr_ae (hf : HasWkpBound k p Ω K w A f)
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) {g : J → E → ℝ}
    (heq : ∀ i, f i =ᵐ[volume.restrict Ω] g i) :
    HasWkpBound k p Ω K w A g := by
  refine ⟨fun i => (MemWkp_congr_ae hp hΩ (heq i)).mp (hf.1 i), fun i => ?_,
    hf.2.2.mono fun i => (wkpNorm_congr_ae hp hΩ (heq i)).ge⟩
  exact ((heq i).symm.filter_mono (ae_mono (Measure.restrict_mono
    (show Ω \ K ⊆ Ω from sdiff_subset) le_rfl))).trans (hf.2.1 i)

/-- Recover a uniform multiplicative constant after factoring a varying scale out of
the majorant. -/
theorem HasWkpBound.uniform_mul {c : J → ℝ} (hf : HasWkpBound k p Ω K (fun _ => 1)
    (fun i => ENNReal.ofReal (c i) * A i) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, iteratedWeakSobolevNorm k p (f i) Ω ≤
      ENNReal.ofReal (c i * C) * A i := by
  obtain ⟨C, hC, h⟩ := hf.2.2.uniform
  refine ⟨C, hC, fun i => ?_⟩
  rw [mul_comm (c i), ENNReal.ofReal_mul hC, mul_assoc]
  exact h i

theorem HasWkpBound.mul_of_eqOn (hf : HasWkpBound k p Ω K w A f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a c : E → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω) (hc : EqOn a c K) :
    HasWkpBound k p Ω K w A (fun i x => c x * f i x) := by
  obtain ⟨C, hC, h⟩ := wkpNorm_mul_le_of_eqOn_compact k hp hp' hΩ hK hKΩ ha hc
  refine ⟨fun i => (h _ (hf.1 i) (hf.2.1 i)).1, fun i => ?_,
    (hf.2.2.const_mul hC.le).mono fun i => (h _ (hf.1 i) (hf.2.1 i)).2⟩
  filter_upwards [hf.2.1 i] with x hx
  exact (congrArg (c x * ·) hx).trans (mul_zero _)

end

/-- Truncation to the common support does not introduce a boundary term. -/
theorem isClosedUnderIndicator_wkp (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsClosed K) (w : J → ℝ) (A : J → ℝ≥0∞) :
    IsClosedUnderIndicator K (HasWkpBound k p Ω K w A) := by
  intro f hf
  refine hf.const_mul_of_ae_eq hp hΩ (fun _ => 1) (fun i => ?_) (fun _ => by simp)
  have hz := (ae_restrict_iff' (hΩ.sdiff hK).measurableSet).mp (hf.2.1 i)
  filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hz] with x hx he
  by_cases hx' : x ∈ K
  · rw [Set.indicator_of_mem hx', one_mul]
  · rw [Set.indicator_of_notMem hx', one_mul, show f i x = 0 from he ⟨hx, hx'⟩]

theorem isClosedUnderSmoothLinearCombinations_wkp (k : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {w : J → ℝ} (hw : ∀ i, 1 ≤ w i) (A : J → ℝ≥0∞) :
    IsClosedUnderSmoothLinearCombinations Ω (HasWkpBound k p Ω K w A) := by
  have hz := IsClosedUnderSmoothLinearCombinations.ae_zero (U := Ω) (J := J)
    (volume.restrict (Ω \ K))
  refine ⟨⟨fun _ => MemWkp_zero_fun hp hΩ, hz.zero, ?_⟩, ?_, ?_, ?_⟩
  · apply ENNReal.HasPolynomialBound.of_le
    intro i
    rw [wkpNorm_zero_fun_zero hp hΩ]
    exact zero_le
  · intro f g hf hg
    exact ⟨fun i => MemWkp.add hp hΩ (hf.1 i) (hg.1 i), hz.add hf.2.1 hg.2.1,
      (hf.2.2.add hg.2.2 hw).mono fun i => wkpNorm_add_le hp hΩ (hf.1 i) (hg.1 i)⟩
  · intro f g hf hg
    exact ⟨fun i => MemWkp.sub hp hΩ (hf.1 i) (hg.1 i), hz.sub hf.2.1 hg.2.1,
      (hf.2.2.add hg.2.2 hw).mono fun i => wkpNorm_sub_le hp hΩ (hf.1 i) (hg.1 i)⟩
  · intro a ha f hf
    exact hf.mul_of_eqOn hp hp' hΩ hK hKΩ ha (fun _ _ => rfl)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
