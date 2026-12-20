/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Periodic complex-valued functions

The predicates `Function.IsPeriodicWithPeriod` and `Function.IsZPeriodic` describe
functions on the real line with a specified positive period and with unit period,
respectively. A periodic function is invariant under every integer multiple of
its period.

Continuous unit-periodic functions have bounded range and are closed under
pointwise addition, subtraction, multiplication, and scalar multiplication.
They are also closed under uniform limits.

## References

* Terence Tao, *Analysis II*, Chapter 5, Section 5.1.
-/

public section
namespace Function

/-- A complex-valued function on the real line with a positive period `L`. -/
def IsPeriodicWithPeriod (L : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < L ∧ Function.Periodic f L

/-- A complex-valued function on the real line with unit period. -/
def IsZPeriodic (f : ℝ → ℂ) : Prop := Function.Periodic f 1

/-- Positive `Lℤ`-periodicity, expressed using the period `L`. -/
abbrev IsLZPeriodic (L : ℝ) (f : ℝ → ℂ) : Prop := IsPeriodicWithPeriod L f

/-- Integer translates of a periodic function agree with its original values. -/
theorem periodic_int_shift {L : ℝ} {f : ℝ → ℂ} (hLper : Function.Periodic f L) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x := by
  intro x k
  have hIntPer : Function.Periodic f ((k : ℝ) * L) := by
    simpa [mul_comm] using hLper.int_mul k
  exact hIntPer x

/-- Integer translates of a function with a positive period agree with its original values. -/
theorem IsPeriodicWithPeriod.int_shift {L : ℝ} {f : ℝ → ℂ}
    (hIsPer : IsPeriodicWithPeriod L f) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x := by
  exact periodic_int_shift hIsPer.2

/-- A continuous complex-valued unit-periodic function is uniformly norm bounded. -/
theorem IsZPeriodic.exists_norm_bound {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : IsZPeriodic f) : ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  have hbounded : Bornology.IsBounded (Set.range f) :=
    Function.Periodic.isBounded_of_continuous hf_per one_ne_zero hf_cont
  rcases hbounded.exists_norm_le with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  exact hC (f x) ⟨x, rfl⟩

/-- Continuous complex-valued unit-periodic functions are closed under algebraic operations. -/
theorem IsZPeriodic.continuous_add_sub_mul_smul
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g)
    (c : ℂ) :
    (Continuous (f + g) ∧ IsZPeriodic (f + g)) ∧
    (Continuous (f - g) ∧ IsZPeriodic (f - g)) ∧
    (Continuous (f * g) ∧ IsZPeriodic (f * g)) ∧
    (Continuous (c • f) ∧ IsZPeriodic (c • f)) := by
  rcases hf with ⟨hf_cont, hf_per⟩
  rcases hg with ⟨hg_cont, hg_per⟩
  refine ⟨⟨hf_cont.add hg_cont, ?_⟩, ⟨hf_cont.sub hg_cont, ?_⟩,
    ⟨hf_cont.mul hg_cont, ?_⟩, ⟨hf_cont.const_smul c, ?_⟩⟩
  · simpa [IsZPeriodic] using hf_per.add hg_per
  · simpa [IsZPeriodic] using hf_per.sub hg_per
  · simpa [IsZPeriodic] using hf_per.mul hg_per
  · simpa [IsZPeriodic] using hf_per.smul c

/-- Uniform limits of continuous unit-periodic functions remain continuous and unit-periodic. -/
theorem IsZPeriodic.continuous_of_tendstoUniformly
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hcont : ∀ n : ℕ, Continuous (u n))
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (hlim : TendstoUniformly u f Filter.atTop) :
    Continuous f ∧ IsZPeriodic f := by
  have hContF : Continuous f := hlim.continuous (Filter.Frequently.of_forall hcont)
  have hPerF : IsZPeriodic f := by
    intro x
    apply tendsto_nhds_unique_of_eventuallyEq
      (hlim.tendsto_at (x + 1)) (hlim.tendsto_at x)
    filter_upwards [] with n
    simpa [IsZPeriodic] using hper n x
  exact ⟨hContF, hPerF⟩

end Function
end
