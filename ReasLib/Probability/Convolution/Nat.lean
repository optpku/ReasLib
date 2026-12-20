/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Convolution on the natural numbers

The mass of a singleton `{n}` under a convolution is the sum of the products
of the factors' singleton masses over all pairs of natural numbers adding
to `n`. This is the finite antidiagonal formula for the law of a sum of
independent natural-valued random variables.
-/

public section

open scoped BigOperators MeasureTheory

namespace MeasureTheory.Measure

/-- The singleton mass of a convolution on `ℕ` is the finite
antidiagonal sum of the singleton masses of its two factors. -/
theorem conv_apply_singleton_nat
    {μ ν : Measure ℕ} [SFinite μ] [SFinite ν] (n : ℕ) :
    (μ ∗ ν) ({n} : Set ℕ) =
      ∑ p ∈ Finset.antidiagonal n, μ ({p.1} : Set ℕ) * ν ({p.2} : Set ℕ) := by
  -- Proof comment: rewrite convolution as the pushforward of the product law along addition.
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton n)]
  have hpreimage :
      (fun z : ℕ × ℕ ↦ z.1 + z.2) ⁻¹' ({n} : Set ℕ) = ↑(Finset.antidiagonal n) := by
    ext z
    simp [Finset.mem_antidiagonal]
  have hsum_singleton :
      ∑ p ∈ Finset.antidiagonal n, (μ.prod ν) ({p} : Set (ℕ × ℕ)) =
        (μ.prod ν) (Finset.antidiagonal n : Set (ℕ × ℕ)) := by
    exact MeasureTheory.sum_measure_singleton
  rw [hpreimage, ← hsum_singleton]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hsingleton :
      ({p} : Set (ℕ × ℕ)) = ({p.1} : Set ℕ) ×ˢ ({p.2} : Set ℕ) := by
    ext z
    rcases z with ⟨a, b⟩
    cases p
    simp
  rw [hsingleton]
  exact Measure.prod_prod ({p.1} : Set ℕ) ({p.2} : Set ℕ)

end MeasureTheory.Measure
