/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity


noncomputable section

open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartInvGramOnE (I := I) g α i j y = chartInvGramOnE (I := I) g α j i y := by
  exact ((chartGramMatrix_isHermitian (I := I) g α ((extChartAt I α).symm y)).inv.apply i j).symm

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartInvGramOnE_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (y₀ : E) (l : Fin (Module.finrank ℝ E))
    (j p : Fin (Module.finrank ℝ E))
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    partialDeriv l (chartInvGramOnE (I := I) g α j p) y₀ =
      -∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j a y₀ *
            chartInvGramOnE (I := I) g α b p y₀ *
            partialDeriv l (chartGramOnE (I := I) g α a b) y₀ := by
  let v := chartModelBasis E l
  let y := fun t : ℝ => y₀ + t • v
  have ht : y 0 ∈ (extChartAt I α).target := by simpa [y] using (interior_subset hy)
  have hinv := hasDerivAt_chartInvGramOnE_of_entries (g := fun _ => g) ht
    (B := fun a b => partialDeriv l (chartGramOnE (I := I) g α a b) y₀)
    (fun a b => partialDeriv.hasDerivAt_line l
      (chartGramOnE_differentiableAt_interior (I := I) g α a b hy)) j p
  have he := (partialDeriv.hasDerivAt_line l
    (chartInvGramOnE_differentiableAt_interior (I := I) g α j p hy)).unique hinv
  simp only [y, zero_smul, add_zero] at he
  rw [he, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv2_chartInvGramOnE_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (y₀ : E) (i j : Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    partialDeriv i
        (fun y' : E => partialDeriv j
          (chartInvGramOnE (I := I) g α k l) y') y₀ =
      (∑ p : Fin (Module.finrank ℝ E),
        ∑ q : Fin (Module.finrank ℝ E),
        ∑ r : Fin (Module.finrank ℝ E),
        ∑ s : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α k r y₀ *
            chartInvGramOnE (I := I) g α p s y₀ *
            chartInvGramOnE (I := I) g α q l y₀ *
            partialDeriv i (chartGramOnE (I := I) g α r s) y₀ *
            partialDeriv j (chartGramOnE (I := I) g α p q) y₀) +
      (∑ p : Fin (Module.finrank ℝ E),
        ∑ q : Fin (Module.finrank ℝ E),
        ∑ r : Fin (Module.finrank ℝ E),
        ∑ s : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α k p y₀ *
            chartInvGramOnE (I := I) g α q r y₀ *
            chartInvGramOnE (I := I) g α l s y₀ *
            partialDeriv i (chartGramOnE (I := I) g α r s) y₀ *
            partialDeriv j (chartGramOnE (I := I) g α p q) y₀) -
      (∑ p : Fin (Module.finrank ℝ E),
        ∑ q : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α k p y₀ *
            chartInvGramOnE (I := I) g α q l y₀ *
            partialDeriv i
              (fun y' : E => partialDeriv j
                (chartGramOnE (I := I) g α p q) y') y₀) := by
  -- Differentiate the first variation term by term. The two inverse factors
  -- give two quadratic terms, and the metric derivative gives the Hessian.
  let A := chartInvGramOnE (I := I) g α
  let B p q := partialDeriv j (chartGramOnE (I := I) g α p q)
  let F p q y := A k p y * A q l y * B p q y
  have hA := fun p q => chartInvGramOnE_differentiableAt_interior (I := I) g α p q hy
  have hB := fun p q => partialDeriv_chartGramOnE_differentiableAt_interior (I := I) g α j p q hy
  have hF (p q) : DifferentiableAt ℝ (F p q) y₀ := ((hA k p).mul (hA q l)).mul (hB p q)
  have h := Filter.eventually_of_mem (isOpen_interior.mem_nhds hy) fun y hy' =>
    partialDeriv_chartInvGramOnE_eq (I := I) g α y j k l hy'
  have hd : partialDeriv i (partialDeriv j (A k l)) y₀ =
      -∑ p, ∑ q, partialDeriv i (F p q) y₀ := by
    have he : partialDeriv j (A k l) =ᶠ[𝓝 y₀] fun y => -∑ p, ∑ q, F p q y := h
    refine (congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i)) (he.fderiv_eq (𝕜 := ℝ))).trans ?_
    have hrow (p) : DifferentiableAt ℝ (fun y => ∑ q, F p q y) y₀ :=
      DifferentiableAt.fun_sum (fun q _ => hF p q)
    rw [fderiv_fun_neg, fderiv_fun_sum (fun p _ => hrow p), neg_apply, sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun p _ => partialDeriv.sum (u := F p) i (fun q _ => hF p q)
  rw [hd, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [F, A, B]
  rw [partialDeriv.mul i ((hA k p).fun_mul (hA q l)) (hB p q),
    partialDeriv.mul i (hA k p) (hA q l),
    partialDeriv_chartInvGramOnE_eq g α y₀ i k p hy,
    partialDeriv_chartInvGramOnE_eq g α y₀ i q l hy]
  simp only [neg_mul, mul_neg, add_mul, neg_add, neg_neg, sub_eq_add_neg,
    Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [chartInvGramOnE_symm (I := I) g α s p y₀]
    ring
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [chartInvGramOnE_symm (I := I) g α s l y₀]
    ring

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_symm_fun
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := I) g α i j = chartGramOnE (I := I) g α j i := by
  funext y
  exact chartGramOnE_symm (I := I) g α i j y

end Operator
end Geometry
end DifferentialGeometry
