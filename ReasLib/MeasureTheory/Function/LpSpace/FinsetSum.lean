/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Almost-everywhere representatives of finite sums in Lp -/

open Filter
open scoped ENNReal

namespace MeasureTheory.Lp

/-- A finite sum of chosen representatives represents the sum of the classes. -/
public theorem coeFn_fun_finsetSum_of_aeEq
    {α E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup E] (s : Finset ι) (G : ι → Lp E p μ) {f : ι → α → E}
    (hf : ∀ a ∈ s, G a =ᵐ[μ] f a) :
    ⇑(∑ a ∈ s, G a) =ᵐ[μ] fun y => ∑ a ∈ s, f a y := by
  have h : ∀ᵐ y ∂μ, ∀ a ∈ s, G a y = f a y :=
    (Filter.eventually_all_finset s).2 hf
  exact (coeFn_fun_finsetSum s G).trans (h.mono fun _ hy => Finset.sum_congr rfl hy)

end MeasureTheory.Lp
