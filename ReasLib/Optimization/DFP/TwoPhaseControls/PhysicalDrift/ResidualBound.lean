/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.Asymptotics.UniformRemainder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Uniform bounds from a cubic residual factorization

A residual of the form `(θ.1 * r ^ 3) • Q θ r` in a real normed space is bounded
by `C * |θ.1| * |r| ^ 3` wherever the quotient norm is bounded by `C`. The same
estimate gives a joint big-O bound on the parameter set as the radius tends to
zero and transfers by eventual equality. A uniform bound on `|θ.1|` also gives
an unweighted cubic remainder estimate.
-/

public section

namespace DFP.TwoLeg.Mixed

open Filter
open scoped Topology

/-- If a residual factors as `(θ.1 * r ^ 3) • Q θ r` and the quotient `Q` is uniformly
bounded for `θ ∈ K` and `|r| < δ` with positive bound and radius, then the residual
norm is uniformly bounded by `C * |θ.1| * |r| ^ (3 : ℝ)` on that domain. -/
theorem norm_le_of_cubic_residual_factorization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ × ℝ)}
    {R Q : (ℝ × ℝ × ℝ) → ℝ → E}
    (hfactor : ∀ θ r, R θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖R θ r‖ ≤ C * |θ.1| * |r| ^ (3 : ℝ) := by
  obtain ⟨C, hC, δ, hδ, hQbound⟩ := hQ
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro θ hθ r hr
  have hboundNat : ‖R θ r‖ ≤ C * |θ.1| * |r| ^ (3 : ℕ) := by
    rw [hfactor, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    have hnonneg : 0 ≤ |θ.1| * |r| ^ (3 : ℕ) := by positivity
    calc
      (|θ.1| * |r| ^ (3 : ℕ)) * ‖Q θ r‖ ≤
          (|θ.1| * |r| ^ (3 : ℕ)) * C :=
        mul_le_mul_of_nonneg_left (hQbound θ hθ r hr) hnonneg
      _ = C * |θ.1| * |r| ^ (3 : ℕ) := by ring
  have hpow : |r| ^ (3 : ℝ) = |r| ^ (3 : ℕ) := by
    norm_num [Real.rpow_natCast]
  rw [hpow]
  exact hboundNat

/-- A residual of the form `(θ.1 * r ^ 3) • Q θ r` has a fixed-coefficient
big-O bound with weight `|θ.1| * |r| ^ 3` on `principal K ×ˢ 𝓝 0` if
`Q θ r` is uniformly bounded for `θ ∈ K` on a common positive radius about zero. -/
theorem isBigOWith_of_cubic_residual_factorization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ × ℝ)}
    {R Q : (ℝ × ℝ × ℝ) → ℝ → E}
    (hfactor : ∀ θ r, R θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C) :
    ∃ C > 0,
      Asymptotics.IsBigOWith C
        (principal K ×ˢ 𝓝 0)
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ R z.1 z.2)
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ |z.1.1| * |z.2| ^ (3 : ℝ)) := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ :=
    norm_le_of_cubic_residual_factorization hfactor hQ
  refine ⟨C, hC, ?_⟩
  rw [Asymptotics.isBigOWith_iff]
  refine Metric.eventually_prod_nhds_iff.mpr
    ⟨fun θ ↦ θ ∈ K,
      Filter.eventually_principal.mpr (fun θ hθ ↦ hθ), δ, hδ, ?_⟩
  intro θ hθ r hr
  have hr' : |r| < δ := by
    simpa only [Real.dist_0_eq_abs] using hr
  have hraw := hbound θ hθ r hr'
  simpa only [Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) (3 : ℝ)), mul_assoc] using hraw

/-- Eventual equality on `principal K ×ˢ 𝓝 0` transfers the weighted cubic big-O
bound from a normal form `N` to `R` when `N` factors as `(θ.1 * r ^ 3) • Q θ r`
and `Q` is uniformly bounded on `K` near radius zero. -/
theorem isBigOWith_of_eventuallyEq_cubic_residual_factorization
    {K : Set (ℝ × ℝ × ℝ)}
    {R N Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hmap : (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ R z.1 z.2) =ᶠ[
      principal K ×ˢ 𝓝 0]
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ N z.1 z.2))
    (hfactor : ∀ θ r, N θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C) :
    ∃ C > 0,
      Asymptotics.IsBigOWith C
        (principal K ×ˢ 𝓝 0)
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ R z.1 z.2)
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ |z.1.1| * |z.2| ^ (3 : ℝ)) := by
  obtain ⟨C, hC, hnormal⟩ :=
    isBigOWith_of_cubic_residual_factorization hfactor hQ
  refine ⟨C, hC, ?_⟩
  exact hnormal.congr' rfl hmap.symm (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- A uniform bound on `|θ.1|` over `K` absorbs the parameter weight into an
ordinary uniform cubic remainder bound for `R` when `R` agrees with the factored
normal form on a common positive radius and the quotient is uniformly bounded
near radius zero. -/
theorem uniformRemainder_of_cubic_residual_transport
    {K : Set (ℝ × ℝ × ℝ)}
    {R N Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hmap : ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → R θ r = N θ r)
    (hfactor : ∀ θ r, N θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C)
    (hθ : ∃ B > 0, ∀ θ ∈ K, |θ.1| ≤ B) :
    ∃ C > 0, Asymptotics.IsUniformRemainderOn R K C (3 : ℝ) := by
  obtain ⟨δmap, hδmap, hmap⟩ := hmap
  obtain ⟨CQ, hCQ, δQ, hδQ, hbound⟩ := norm_le_of_cubic_residual_factorization hfactor hQ
  obtain ⟨B, hB, hθ⟩ := hθ
  refine ⟨CQ * B, mul_pos hCQ hB, ?_⟩
  apply Asymptotics.IsUniformRemainderOn.of_bound (lt_min hδmap hδQ)
  intro θ hθK r hr
  have hrmap : |r| < δmap := lt_of_lt_of_le hr (min_le_left _ _)
  have hrQ : |r| < δQ := lt_of_lt_of_le hr (min_le_right _ _)
  rw [hmap θ hθK r hrmap]
  calc
    ‖N θ r‖ ≤ CQ * |θ.1| * |r| ^ (3 : ℝ) := hbound θ hθK r hrQ
    _ ≤ CQ * B * |r| ^ (3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hθ θ hθK) hCQ.le) (Real.rpow_nonneg (abs_nonneg r) _)

/-- A local cubic factorization and a bounded quotient imply the corresponding
    estimate on the same radius tube. -/
lemma localScalarCubicBound
    {R Q : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (δ : ℝ)
    (hfactor : ∀ θ r, |r| < δ → R θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C) :
    ∃ C > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖R θ r‖ ≤ C * |θ.1| * |r| ^ (3 : ℝ) := by
  obtain ⟨C, hC, hQ⟩ := hQ
  refine ⟨C, hC, ?_⟩
  intro θ hθ r hr
  rw [hfactor θ r hr, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  have hnonneg : 0 ≤ |θ.1| * |r| ^ (3 : ℕ) := by positivity
  calc
    |θ.1| * |r| ^ (3 : ℕ) * ‖Q θ r‖ ≤
        |θ.1| * |r| ^ (3 : ℕ) * C :=
      mul_le_mul_of_nonneg_left (hQ θ hθ r hr) hnonneg
    _ = C * |θ.1| * |r| ^ (3 : ℕ) := by ring
    _ = C * |θ.1| * |r| ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]

end DFP.TwoLeg.Mixed
