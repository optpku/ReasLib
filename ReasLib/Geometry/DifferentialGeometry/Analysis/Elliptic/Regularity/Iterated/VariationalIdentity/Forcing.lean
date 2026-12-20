/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.DerivativeSource
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Families
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartHk.InteriorBound

/-! # Uniform estimates for iterated chart equations -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian.ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

local notation "n" => Module.finrank ℝ E
local notation "Ω" α:max => chartTargetEuclid (I := I) (M := M) α
local notation "S" α:max => chartCutoffSupport (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] in
/-- One differentiated source only needs two derivatives of the unknown
beyond the previous multi-index, and one derivative of the old source.
All estimates are uniform over the family. -/
theorem chartSourceStep_hasWkpBound {J : Type*}
    (g : SmoothRiemannianMetric I M) (α : M) {m k : ℕ} (δ : Fin m → Fin n) (l : Fin n)
    {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) {A : J → ℝ≥0∞} {u f : J → EuclN → ℝ}
    (hu : HasWkpBound (k + m + 2) 2 (Ω α) (S α) w A u)
    (hf : HasWkpBound (k + 1) 2 (Ω α) (S α) w A f) :
    HasWkpBound k 2 (Ω α) (S α) w A (fun j => chartSourceStep g α (u j) δ (f j) l) := by
  have ho := chartTargetEuclid_isOpen (I := I) α
  have hc := chartCutoffSupport_isCompact (I := I) α
  have hs := chartCutoffSupport_subset_target (I := I) α
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h := isClosedUnderSmoothLinearCombinations_wkp k hp (by norm_num) ho hc hs hw A
  have hgrad (i : Fin n) := hu.iterPartial (k' := k + 1) hp ho hc.isClosed
    (Fin.cons i δ) (by omega)
  have hn := differentiatedSource_of_smoothLinearCombination 2 (chartTargetEuclid_isOpen (I := I) α)
    (weightedInvGramOnEuclid_contDiffOn g α) (densityOnEuclid_contDiffOn g α) l
    (fun j => iterWeakPartial 2 m δ (u j) (Ω α))
    (fun j i => iterWeakPartial 2 (m + 1) (Fin.cons i δ) (u j) (Ω α)) f h
    (fun i => (hgrad i).le_order (Nat.le_succ k))
    (fun i => (hgrad i).chosenPartial hp ho hc.isClosed)
    (hu.iterPartial hp ho hc.isClosed δ (by omega))
    (hf.le_order (Nat.le_succ k)) (hf.chosenPartial hp ho hc.isClosed l)
  have hb := isClosedUnderIndicator_wkp k hp ho hc.isClosed w A
    (h.mul (one_div_densityOnEuclid_contDiffOn g α) hn)
  simpa only [chartSourceStep, iteratedSourceNumerator, localizeSource, div_eq_mul_inv,
    one_mul, mul_comm] using hb

/-- The forcing in the weak equation for a mixed derivative. -/
def iteratedChartSource (g : SmoothRiemannianMetric I M) (α : M) (u f : EuclN → ℝ) :
    ∀ m : ℕ, (Fin m → Fin n) → EuclN → ℝ
  | 0, _ => f
  | m + 1, δ => chartSourceStep g α u (Fin.init δ)
      (iteratedChartSource g α u f m (Fin.init δ)) (δ (Fin.last m))

omit [NeZero (Module.finrank ℝ E)] in
/-- Differentiating m times costs exactly m orders of the original source
and m+1 of the unknown. The polynomial weight is unchanged at each step. -/
theorem iteratedChartSource_hasWkpBound {J : Type*}
    (g : SmoothRiemannianMetric I M) (α : M) {m k : ℕ} (δ : Fin m → Fin n)
    {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) {A : J → ℝ≥0∞} {u f : J → EuclN → ℝ}
    (hu : HasWkpBound (k + m + 1) 2 (Ω α) (S α) w A u)
    (hf : HasWkpBound (k + m) 2 (Ω α) (S α) w A f) :
    HasWkpBound k 2 (Ω α) (S α) w A (fun j => iteratedChartSource g α (u j) (f j) m δ) := by
  induction m generalizing k with
  | zero => exact hf
  | succ m ih =>
    exact chartSourceStep_hasWkpBound g α (Fin.init δ) (δ (Fin.last m)) hw hu
      (ih (k := k + 1) (Fin.init δ) (hu.le_order (by omega)) (hf.le_order (by omega)))

omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedChartSource_estimate {J : Type*}
    (g : SmoothRiemannianMetric I M) (α : M) {m k : ℕ} (δ : Fin m → Fin n)
    {u f : J → EuclN → ℝ}
    (hu : ∀ i, MemWkp (k + m + 1) 2 (u i) (Ω α)) (hz : ∀ i, u i =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : ∀ i, MemWkp (k + m) 2 (f i) (Ω α)) (hzf : ∀ i, f i =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, MemWkp k 2 (iteratedChartSource g α (u i) (f i) m δ) (Ω α) ∧
      iteratedWeakSobolevNorm k 2 (iteratedChartSource g α (u i) (f i) m δ) (Ω α) ≤
        ENNReal.ofReal C * (iteratedWeakSobolevNorm (k + m + 1) 2 (u i) (Ω α) +
          iteratedWeakSobolevNorm (k + m) 2 (f i) (Ω α)) := by
  let A i := iteratedWeakSobolevNorm (k + m + 1) 2 (u i) (Ω α) +
    iteratedWeakSobolevNorm (k + m) 2 (f i) (Ω α)
  have h := iteratedChartSource_hasWkpBound g α (k := k) δ (A := A)
    (w := fun _ => 1) (u := u) (f := f) (fun _ => le_rfl)
    ⟨hu, hz, ENNReal.HasPolynomialBound.of_le fun _ => le_self_add⟩
    ⟨hf, hzf, ENNReal.HasPolynomialBound.of_le fun _ => le_add_self⟩
  obtain ⟨C, hC, hc⟩ := h.2.2.uniform
  exact ⟨C, hC, fun i => ⟨h.1 i, hc i⟩⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedChartSource_memWkp (g : SmoothRiemannianMetric I M) (α : M)
    {m k : ℕ} (δ : Fin m → Fin n) {u f : EuclN → ℝ}
    (hu : MemWkp (k + m + 1) 2 u (Ω α)) (hz : u =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : MemWkp (k + m) 2 f (Ω α)) (hzf : f =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    MemWkp k 2 (iteratedChartSource g α u f m δ) (Ω α) := by
  obtain ⟨_, _, h⟩ := iteratedChartSource_estimate g α (k := k) δ
    (u := fun _ : Unit => u) (f := fun _ => f) (fun _ => hu) (fun _ => hz)
    (fun _ => hf) (fun _ => hzf)
  exact (h ()).1

omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedChartSource_ae_zero (g : SmoothRiemannianMetric I M) (α : M)
    (u : EuclN → ℝ) {f : EuclN → ℝ} (hf : f =ᵐ[volume.restrict (Ω α \ S α)] 0)
    {m : ℕ} (δ : Fin m → Fin n) :
    iteratedChartSource g α u f m δ =ᵐ[volume.restrict (Ω α \ S α)] 0 := by
  cases m with
  | zero => exact hf
  | succ m => exact localizeSource_ae_zero g α _

omit [NeZero (Module.finrank ℝ E)] in
/-- Construct all mixed derivative equations directly from the original
weak equation. The regularity assumptions are made only at the final order. -/
theorem IteratedChartData.exists_derivative {g : SmoothRiemannianMetric I M} {α : M}
    {u : EuclN → ℝ} (B : IteratedChartData g α u 0) {m : ℕ} (δ : Fin m → Fin n)
    (hu : MemWkp (m + 1) 2 u (Ω α)) (hz : u =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : MemWkp m 2 B.diffChartForcing (Ω α))
    (hzf : B.diffChartForcing =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    ∃ D : IteratedChartData g α u m, D.directions = δ ∧
      D.diffChartForcing = iteratedChartSource g α u B.diffChartForcing m δ := by
  induction m with
  | zero => exact ⟨B, Subsingleton.elim _ _, rfl⟩
  | succ m ih =>
    obtain ⟨D, hδ, hD⟩ := ih (Fin.init δ) hu.le_succ hf.le_succ
    have hp : DeGiorgi.MemW1p 2 D.diffChartForcing (Ω α) := by
      rw [hD]
      exact (iteratedChartSource_memWkp g α (k := 1) (Fin.init δ)
        (hu.le_of_le (by omega)) hz (hf.le_of_le (by omega)) hzf).memW1p
    have hpz : D.diffChartForcing =ᵐ[volume.restrict (Ω α \ S α)] 0 := by
      rw [hD]
      exact iteratedChartSource_ae_zero g α u hzf _
    refine ⟨D.step (δ (Fin.last m)) hu hz hp hpz, ?_, ?_⟩
    · change Fin.snoc D.directions (δ (Fin.last m)) = δ
      rw [hδ, Fin.snoc_init_self]
    · change chartSourceStep g α u D.directions D.diffChartForcing _ = _
      rw [hδ, hD, iteratedChartSource]

/-- A single elliptic estimate controls every direction and order, for any
number of scalar or tensor components in the same chart. -/
theorem estimate_iteratedChartSource (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ChartBilinearH1ComplData g α) {u : EuclN → ℝ}
      {m : ℕ} (δ : Fin m → Fin n), B.uChart =ᵐ[volume.restrict (Ω α)] u →
      MemWkp (m + 1) 2 u (Ω α) → u =ᵐ[volume.restrict (Ω α \ S α)] 0 →
      MemWkp m 2 B.fChart (Ω α) →
      MemWkp 2 2 (iterWeakPartial 2 m δ u (Ω α)) (Ω α) ∧
      iteratedWeakSobolevNorm 2 2 (iterWeakPartial 2 m δ u (Ω α)) (Ω α) ≤
        ENNReal.ofReal C * (iteratedWeakSobolevNorm 1 2 (iterWeakPartial 2 m δ u (Ω α)) (Ω α) +
          eLpNorm (iteratedChartSource g α u B.fChart m δ) 2
            ((chartPulledWeightedMeasure g α).restrict (Ω α))) := by
  obtain ⟨C, hC, h⟩ := IteratedChartData.estimate g α
    (chartCutoffSupport_isCompact α) (chartCutoffSupport_subset_target α)
  refine ⟨C, hC, fun B {_ _} δ he hu hz hf => ?_⟩
  have hzB := (he.filter_mono (ae_mono (Measure.restrict_mono
    (show Ω α \ S α ⊆ Ω α from sdiff_subset) le_rfl))).trans hz
  have hzf := B.fChart_ae_zero_on (chartTarget_sdiff_cutoff_isOpen (I := I) α) sdiff_subset hzB
  let D := IteratedChartData.ofBase B he (B.weakPartial_ae_eq_chosen he hu.memW1p)
  obtain ⟨D', hδ, hD⟩ := D.exists_derivative δ hu hz hf hzf
  have hbase : D.diffChartForcing = B.fChart := rfl
  simpa only [hδ, hD, hbase] using h D' hu hz

/-- For a localized chart equation, order m of the forcing gives order m+2
of the solution. Neither an a priori high-order bound on the solution nor
a separate support condition on the forcing is required. -/
theorem ChartBilinearH1ComplData.gain_two {g : SmoothRiemannianMetric I M} {α : M}
    (B : ChartBilinearH1ComplData g α) {m : ℕ}
    (hz : B.uChart =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : MemWkp m 2 B.fChart (Ω α)) :
    MemWkp (m + 2) 2 B.uChart (Ω α) := by
  induction m with
  | zero =>
    obtain ⟨_, _, h⟩ := estimate_of_ae_zero_off g α
      (chartCutoffSupport_isCompact α) (chartCutoffSupport_subset_target α)
    exact (h B hz).1
  | succ m ih =>
    have hu := ih hf.le_succ
    obtain ⟨_, _, h⟩ := estimate_iteratedChartSource g α
    rw [Nat.add_comm]
    exact hu.le_succ.of_iterWeakPartial_mem fun δ => (h B δ .rfl hu hz hf).1

end Laplacian.ChartBilinearH1Compl
end Analysis
end DifferentialGeometry

end
