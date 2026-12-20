/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.MeasureTheory.Function.LpConvergence

/-!
# Almost-everywhere subsequences from L¹ convergence

Vanishing extended L¹ seminorm of the errors yields a subsequence converging
pointwise almost everywhere when the terms and limit are almost everywhere strongly measurable.
-/

open Filter

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {mu : Measure α}

/-- If each `f n` and `g` are almost everywhere strongly measurable and the extended
`L¹` seminorm of `f n - g` tends to zero, a strictly increasing subsequence of `f`
converges pointwise to `g` almost everywhere. -/
theorem exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
    [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) mu)
    (hg : AEStronglyMeasurable g mu)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) (1 : ENNReal) mu) atTop (nhds 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂mu, Tendsto (fun i => f (ns i) x) atTop (nhds (g x)) := by
  exact exists_seq_tendsto_ae_of_tendsto_eLpNorm (p := 1) one_ne_zero hf hg hfg

end MeasureTheory
