/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.Forcing

/-! # Explicit mixed derivatives of the chart equation -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian.ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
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


local notation "D" i:max u:max "on" α:max => chosenWeakPartialOrZero 2 i u (Ω α)
local notation "∂ₑ" i:max v:max => fun y => fderiv ℝ v y (EuclideanSpace.single i 1)

/-- The second-order source written entirely in terms of the initial data.
Each flux expands into two sums. No derivative of a quotient or indicator
appears, even when the coefficients are only smooth inside the chart. -/
def secondOrderSourceNumerator (g : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin n) (u f : EuclN → ℝ) : EuclN → ℝ :=
  weakFlux 2 (Ω α) (fun i j => ∂ₑ b (weightedInvGramOnEuclid g α i j))
    (fun i => D a (D i u on α) on α) -
    (fun y => (∂ₑ b (densityOnEuclid g α)) y * (D a u on α) y) +
    differentiatedSourceDeriv 2 (Ω α) (weightedInvGramOnEuclid g α) (densityOnEuclid g α)
      a b u (fun i => D i u on α) f

theorem density_mul_iteratedChartSource_two (g : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin n) {u f : EuclN → ℝ}
    (hu : MemWkp 3 2 u (Ω α)) (hz : u =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : MemWkp 2 2 f (Ω α)) (hzf : f =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    (fun y => densityOnEuclid g α y * iteratedChartSource g α u f 2 ![a, b] y) =ᵐ[volume.restrict (Ω α)]
      secondOrderSourceNumerator g α a b u f := by
  let F := iteratedChartSource g α u f 1 ![a]
  have hF : MemWkp 1 2 F (Ω α) := iteratedChartSource_memWkp g α ![a] hu hz hf hzf
  have hFz : F =ᵐ[volume.restrict (Ω α \ S α)] 0 := iteratedChartSource_ae_zero g α u hzf ![a]
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have ho := chartTargetEuclid_isOpen (I := I) α
  have hw := (HasLpWeakPartial.chosen hF.memW1p b).mul hp ho
    (chartCutoffSupport_isCompact (I := I) α) (chartCutoffSupport_subset_target (I := I) α)
    hFz (densityOnEuclid_contDiffOn g α)
  have he := hw.unique_of_ae (hasLpWeakPartial_differentiatedSource hp ho
    (chartCutoffSupport_isCompact (I := I) α) (chartCutoffSupport_subset_target (I := I) α)
    (weightedInvGramOnEuclid_contDiffOn g α) (densityOnEuclid_contDiffOn g α) a b hu.memW1p hz
    (fun i => hu.chosenWeakPartial_mem i)
    (fun i => chosenWeakPartialOrZero_ae_zero_on hp
      (chartTarget_sdiff_cutoff_isOpen (I := I) α) sdiff_subset hz i) hf hzf) hp ho
    (density_mul_localizeSource_ae g α (iteratedSourceNumerator_ae_zero g α ![] a hz hzf))
  refine EventuallyEq.trans (density_mul_localizeSource_ae g α
    (iteratedSourceNumerator_ae_zero g α ![a] b hz hFz)) ?_
  rw [iteratedSourceNumerator, differentiatedSource]
  filter_upwards [he] with y hy
  simp only [secondOrderSourceNumerator, Pi.add_apply, Pi.sub_apply]
  rw [← hy, add_comm (densityOnEuclid g α y * _), ← add_assoc]
  rfl

/-- The explicit mixed second-order equation is a specialization of the
arbitrary-order variational identity, valid for every localized chart equation. -/
theorem ChartBilinearH1ComplData.twice_differentiated_variational_identity
    {g : SmoothRiemannianMetric I M} {α : M} (B : ChartBilinearH1ComplData g α)
    (a b : Fin n) (hz : B.uChart =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : MemWkp 2 2 B.fChart (Ω α)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω α) :
    (∫ y in Ω α, ∑ i : Fin n, ∑ j : Fin n, weightedInvGramOnEuclid g α i j y *
      (D b (D a (D i B.uChart on α) on α) on α) y *
        fderiv ℝ ψ y (EuclideanSpace.single j 1)) +
      (∫ y in Ω α, densityOnEuclid g α y * (D b (D a B.uChart on α) on α) y * ψ y) =
      ∫ y in Ω α, secondOrderSourceNumerator g α a b B.uChart B.fChart y * ψ y := by
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)⟩
  have hu : MemWkp 3 2 B.uChart (Ω α) := (B.gain_two hz hf).le_succ
  have hzf := B.fChart_ae_zero_on (chartTarget_sdiff_cutoff_isOpen (I := I) α) sdiff_subset hz
  let D₀ := IteratedChartData.ofBase B .rfl (B.weakPartial_ae_eq_chosen .rfl hu.memW1p)
  obtain ⟨B', hδ, hB⟩ := D₀.exists_derivative ![a, b] hu hz hf hzf
  have h := B'.m_diff_variational_identity ψ hψ hc hs
  rw [hδ, hB] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [density_mul_iteratedChartSource_two g α a b hu hz hf hzf] with y hy
  exact congrArg (· * ψ y) hy

end Laplacian.ChartBilinearH1Compl
end Analysis
end DifferentialGeometry

end
