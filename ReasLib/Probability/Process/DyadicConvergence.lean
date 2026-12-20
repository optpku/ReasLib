/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Kolmogorov
public import ReasLib.Probability.Process.DyadicPartition

/-!
# Convergence in measure of right dyadic samples

For a real process satisfying the Kolmogorov increment condition on `[0, T]`,
round a fixed time `t ≤ T` up to the dyadic mesh and cap the result at `T`.
As the mesh tends to zero, the process evaluated at these times converges in
measure to `X t`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- For a real-valued process satisfying the Kolmogorov condition on `[0, T]`, the
clipped right-dyadic samples at any `t ≤ T` converge in measure to `X t`. -/
theorem IsKolmogorovProcessOnIcc.tendstoInMeasure_clippedDyadic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : NNReal → Ω → ℝ} {T α β C : ℝ≥0} {t : NNReal}
    (h : IsKolmogorovProcessOnIcc μ X T α β C) (htT : t ≤ T) :
    TendstoInMeasure μ (fun n ↦ X (TimePartition.clippedDyadicCeilPoint T n t))
      Filter.atTop (X t) := by
  have ht : t ∈ Set.Icc (0 : NNReal) T := ⟨zero_le, htT⟩
  let target : Set.Icc (0 : NNReal) T := ⟨t, ht⟩
  let s (n : ℕ) : Set.Icc (0 : NNReal) T :=
    ⟨TimePartition.clippedDyadicCeilPoint T n t,
      TimePartition.clippedDyadicCeilPoint_mem_Icc T n t⟩
  have hs : Filter.Tendsto s Filter.atTop (nhds target) := by
    apply tendsto_subtype_rng.mpr
    change Filter.Tendsto (fun n ↦ TimePartition.clippedDyadicCeilPoint T n t)
      Filter.atTop (nhds t)
    exact TimePartition.tendsto_clippedDyadicCeilPoint T ht
  change TendstoInMeasure μ (fun n ↦ X (s n).val) Filter.atTop (X target.val)
  exact h.isKolmogorovProcess.tendstoInMeasure (s := s) (t := target) hs

end ProbabilityTheory
