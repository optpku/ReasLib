/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetRealization

/-!
# Uniqueness of top coefficients of fixed graph jets

If two bounded jets are fixed by the differentiated cutoff graph transform
and agree at every lower order, the top-order bunching inequality bounds
their uniform top-coefficient distance by a strict multiple of itself.
The distance therefore vanishes. For holonomic jets, the normalized Taylor
coefficients recover the iterated Fréchet derivatives, so the graph functions
have equal derivatives at the top order at every center.
-/

public section

open scoped NNReal

universe u

namespace LocalCutoff.GraphTransform.JetTransform

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]
variable {radius slope : ℝ≥0}

/-- Two bounded order-`r` graph jets fixed by the differentiated cutoff graph transform
have zero uniform distance between their top coefficients if their lower coefficients agree
and the top-order bunching factor is strictly less than one. -/
theorem topCoeffDistance_eq_zero_of_fixed
    (r ν : ℕ) (χ : ℝ × X → ℝ) (ρ : ℝ)
    (L : X →L[ℝ] X) (N : ℝ × X → ℝ × X)
    (lower linearRate stableBound stableCenter stableFiber centerFiber : ℝ≥0)
    (hν : 2 ≤ ν) (hr_pos : 1 ≤ r) (hrν : r ≤ ν)
    (hχ_smooth : ContDiff ℝ ν χ) (hχ_support : HasCompactSupport χ)
    (hρ : ρ ≠ 0) (hN_smooth : ContDiff ℝ ν N)
    (h_center_smooth : ∀ ζ : SmallLipschitzGraph X radius slope,
      ContDiff ℝ ν (LocalCutoff.CenterProjection.map χ ρ L N ζ))
    (h_lower_pos : 0 < lower)
    (h_lower : ∀ (ζ : SmallLipschitzGraph X radius slope) u,
      (lower : ℝ) ≤ deriv (LocalCutoff.CenterProjection.map χ ρ L N ζ) u)
    (hN_zero : N 0 = 0) (hL : ‖L‖ ≤ (linearRate : ℝ))
    (h_linearRate : linearRate < 1)
    (h_stable_bound : ∀ p : ℝ × X,
      ‖(LocalCutoff.remainder χ ρ N p).2‖ ≤ (stableBound : ℝ))
    (h_stable_lipschitz : ∀ u v : ℝ, ∀ z w : X,
      ‖(LocalCutoff.remainder χ ρ N (u, z)).2 -
          (LocalCutoff.remainder χ ρ N (v, w)).2‖ ≤
        (stableCenter : ℝ) * |u - v| + (stableFiber : ℝ) * ‖z - w‖)
    (h_center_fiber : ∀ u : ℝ, ∀ z w : X,
      |(LocalCutoff.remainder χ ρ N (u, z)).1 -
          (LocalCutoff.remainder χ ρ N (u, w)).1| ≤
        (centerFiber : ℝ) * ‖z - w‖)
    (h_radius : linearRate * radius + stableBound ≤ radius)
    (h_slope : (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ ≤ slope)
    (h_rate : rate lower linearRate stableCenter stableFiber centerFiber slope < 1)
    (h_bunching : rate lower linearRate stableCenter stableFiber centerFiber slope *
      lower⁻¹ ^ r < 1)
    (J K : BoundedGraphJet X radius slope r)
    (h_lower_coeff : ∀ u (n : Fin (r + 1)), (n : ℕ) < r →
      (J.jet u).coeff n = (K.jet u).coeff n)
    (hJ_fixed :
      map r ν χ ρ L N lower linearRate stableBound stableCenter stableFiber hν hrν
        hχ_smooth hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero
        hL h_stable_bound h_stable_lipschitz h_radius h_slope J = J)
    (hK_fixed :
      map r ν χ ρ L N lower linearRate stableBound stableCenter stableFiber hν hrν
        hχ_smooth hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero
        hL h_stable_bound h_stable_lipschitz h_radius h_slope K = K) :
    coeffDistance ⟨r, Nat.lt_succ_self r⟩ J K = 0 := by
  let q : ℝ≥0 :=
    rate lower linearRate stableCenter stableFiber centerFiber slope * lower⁻¹ ^ r
  have hcontract := topCoeff_contraction r ν χ ρ L N lower linearRate stableBound
    stableCenter stableFiber centerFiber hν hr_pos hrν hχ_smooth hχ_support hρ
    hN_smooth h_center_smooth h_lower_pos h_lower hN_zero hL h_linearRate
    h_stable_bound h_stable_lipschitz h_center_fiber h_radius h_slope h_rate
    h_bunching J K h_lower_coeff
  rw [hJ_fixed, hK_fixed] at hcontract
  have hdistance_nonneg : 0 ≤ coeffDistance ⟨r, Nat.lt_succ_self r⟩ J K :=
    (norm_nonneg _).trans (norm_coeff_sub_le_coeffDistance ⟨r, Nat.lt_succ_self r⟩ J K 0)
  have hq_lt : (q : ℝ) < 1 := by
    exact_mod_cast h_bunching
  change coeffDistance ⟨r, Nat.lt_succ_self r⟩ J K ≤
    (q : ℝ) * coeffDistance ⟨r, Nat.lt_succ_self r⟩ J K at hcontract
  apply le_antisymm _ hdistance_nonneg
  by_contra! hpos
  exact (not_lt_of_ge hcontract) (mul_lt_of_lt_one_left hpos hq_lt)

/-- Two bounded order-`r` graph jets fixed by the differentiated cutoff graph transform
have equal top coefficients at every center parameter if their lower coefficients agree
and the top-order bunching factor is strictly less than one. -/
theorem topCoeff_eq_of_fixed
    (r ν : ℕ) (χ : ℝ × X → ℝ) (ρ : ℝ)
    (L : X →L[ℝ] X) (N : ℝ × X → ℝ × X)
    (lower linearRate stableBound stableCenter stableFiber centerFiber : ℝ≥0)
    (hν : 2 ≤ ν) (hr_pos : 1 ≤ r) (hrν : r ≤ ν)
    (hχ_smooth : ContDiff ℝ ν χ) (hχ_support : HasCompactSupport χ)
    (hρ : ρ ≠ 0) (hN_smooth : ContDiff ℝ ν N)
    (h_center_smooth : ∀ ζ : SmallLipschitzGraph X radius slope,
      ContDiff ℝ ν (LocalCutoff.CenterProjection.map χ ρ L N ζ))
    (h_lower_pos : 0 < lower)
    (h_lower : ∀ (ζ : SmallLipschitzGraph X radius slope) u,
      (lower : ℝ) ≤ deriv (LocalCutoff.CenterProjection.map χ ρ L N ζ) u)
    (hN_zero : N 0 = 0) (hL : ‖L‖ ≤ (linearRate : ℝ))
    (h_linearRate : linearRate < 1)
    (h_stable_bound : ∀ p : ℝ × X,
      ‖(LocalCutoff.remainder χ ρ N p).2‖ ≤ (stableBound : ℝ))
    (h_stable_lipschitz : ∀ u v : ℝ, ∀ z w : X,
      ‖(LocalCutoff.remainder χ ρ N (u, z)).2 -
          (LocalCutoff.remainder χ ρ N (v, w)).2‖ ≤
        (stableCenter : ℝ) * |u - v| + (stableFiber : ℝ) * ‖z - w‖)
    (h_center_fiber : ∀ u : ℝ, ∀ z w : X,
      |(LocalCutoff.remainder χ ρ N (u, z)).1 -
          (LocalCutoff.remainder χ ρ N (u, w)).1| ≤
        (centerFiber : ℝ) * ‖z - w‖)
    (h_radius : linearRate * radius + stableBound ≤ radius)
    (h_slope : (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ ≤ slope)
    (h_rate : rate lower linearRate stableCenter stableFiber centerFiber slope < 1)
    (h_bunching : rate lower linearRate stableCenter stableFiber centerFiber slope *
      lower⁻¹ ^ r < 1)
    (J K : BoundedGraphJet X radius slope r)
    (h_lower_coeff : ∀ v (n : Fin (r + 1)), (n : ℕ) < r →
      (J.jet v).coeff n = (K.jet v).coeff n)
    (hJ_fixed :
      map r ν χ ρ L N lower linearRate stableBound stableCenter stableFiber hν hrν
        hχ_smooth hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero
        hL h_stable_bound h_stable_lipschitz h_radius h_slope J = J)
    (hK_fixed :
      map r ν χ ρ L N lower linearRate stableBound stableCenter stableFiber hν hrν
        hχ_smooth hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero
        hL h_stable_bound h_stable_lipschitz h_radius h_slope K = K)
    (u : ℝ) :
    (J.jet u).coeff ⟨r, Nat.lt_succ_self r⟩ =
      (K.jet u).coeff ⟨r, Nat.lt_succ_self r⟩ := by
  have hzero := topCoeffDistance_eq_zero_of_fixed r ν χ ρ L N lower
    linearRate stableBound stableCenter stableFiber centerFiber hν hr_pos hrν hχ_smooth
    hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero hL h_linearRate
    h_stable_bound h_stable_lipschitz h_center_fiber h_radius h_slope h_rate h_bunching
    J K h_lower_coeff hJ_fixed hK_fixed
  have hle := norm_coeff_sub_le_coeffDistance ⟨r, Nat.lt_succ_self r⟩ J K u
  have hnorm : ‖(J.jet u).coeff ⟨r, Nat.lt_succ_self r⟩ -
      (K.jet u).coeff ⟨r, Nat.lt_succ_self r⟩‖ = 0 :=
    le_antisymm (hle.trans_eq hzero) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Two holonomic bounded order-`r` graph jets fixed by the differentiated cutoff graph
transform have equal order-`r` iterated Fréchet derivatives of their graph functions at
every center parameter if their lower coefficients agree and the contraction rate and
top-order bunching factor are both strictly less than one. -/
theorem iteratedFDeriv_eq_of_holonomic_fixed
    (r ν : ℕ) (χ : ℝ × X → ℝ) (ρ : ℝ)
    (L : X →L[ℝ] X) (N : ℝ × X → ℝ × X)
    (lower linearRate stableBound stableCenter stableFiber centerFiber : ℝ≥0)
    (hν : 2 ≤ ν) (hr_pos : 1 ≤ r) (hrν : r ≤ ν)
    (hχ_smooth : ContDiff ℝ ν χ) (hχ_support : HasCompactSupport χ)
    (hρ : ρ ≠ 0) (hN_smooth : ContDiff ℝ ν N)
    (h_center_smooth : ∀ ζ : SmallLipschitzGraph X radius slope,
      ContDiff ℝ ν (LocalCutoff.CenterProjection.map χ ρ L N ζ))
    (h_lower_pos : 0 < lower)
    (h_lower : ∀ (ζ : SmallLipschitzGraph X radius slope) u,
      (lower : ℝ) ≤ deriv (LocalCutoff.CenterProjection.map χ ρ L N ζ) u)
    (hN_zero : N 0 = 0) (hL : ‖L‖ ≤ (linearRate : ℝ))
    (h_linearRate : linearRate < 1)
    (h_stable_bound : ∀ p : ℝ × X,
      ‖(LocalCutoff.remainder χ ρ N p).2‖ ≤ (stableBound : ℝ))
    (h_stable_lipschitz : ∀ u v : ℝ, ∀ z w : X,
      ‖(LocalCutoff.remainder χ ρ N (u, z)).2 -
          (LocalCutoff.remainder χ ρ N (v, w)).2‖ ≤
        (stableCenter : ℝ) * |u - v| + (stableFiber : ℝ) * ‖z - w‖)
    (h_center_fiber : ∀ u : ℝ, ∀ z w : X,
      |(LocalCutoff.remainder χ ρ N (u, z)).1 -
          (LocalCutoff.remainder χ ρ N (u, w)).1| ≤
        (centerFiber : ℝ) * ‖z - w‖)
    (h_radius : linearRate * radius + stableBound ≤ radius)
    (h_slope : (stableCenter + (linearRate + stableFiber) * slope) * lower⁻¹ ≤ slope)
    (h_rate : rate lower linearRate stableCenter stableFiber centerFiber slope < 1)
    (h_bunching : rate lower linearRate stableCenter stableFiber centerFiber slope *
      lower⁻¹ ^ r < 1)
    (J K : BoundedGraphJet X radius slope r)
    (h_lower_coeff : ∀ v (n : Fin (r + 1)), (n : ℕ) < r →
      (J.jet v).coeff n = (K.jet v).coeff n)
    (hJ_fixed :
      map r ν χ ρ L N lower linearRate stableBound stableCenter stableFiber hν hrν
        hχ_smooth hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero
        hL h_stable_bound h_stable_lipschitz h_radius h_slope J = J)
    (hK_fixed :
      map r ν χ ρ L N lower linearRate stableBound stableCenter stableFiber hν hrν
        hχ_smooth hχ_support hρ hN_smooth h_center_smooth h_lower_pos h_lower hN_zero
        hL h_stable_bound h_stable_lipschitz h_radius h_slope K = K)
    (hJ_holonomic : LocalCutoff.GraphTransform.IsHolonomic r J)
    (hK_holonomic : LocalCutoff.GraphTransform.IsHolonomic r K)
    (u : ℝ) :
    iteratedFDeriv ℝ r (J.graph : ℝ → X) u =
      iteratedFDeriv ℝ r (K.graph : ℝ → X) u := by
  have htop := topCoeff_eq_of_fixed r ν χ ρ L N lower linearRate stableBound
    stableCenter stableFiber centerFiber hν hr_pos hrν hχ_smooth hχ_support hρ
    hN_smooth h_center_smooth h_lower_pos h_lower hN_zero hL h_linearRate
    h_stable_bound h_stable_lipschitz h_center_fiber h_radius h_slope h_rate h_bunching
    J K h_lower_coeff hJ_fixed hK_fixed u
  have hJ_top := LocalCutoff.GraphTransform.holonomic_topCoeff_eq_iteratedFDeriv
    r J hJ_holonomic u
  have hK_top := LocalCutoff.GraphTransform.holonomic_topCoeff_eq_iteratedFDeriv
    r K hK_holonomic u
  have hscaled := congrArg
    (fun A ↦ ((r.factorial : ℕ) : ℝ) • A) htop
  rw [hJ_top, hK_top] at hscaled
  have hfactorial : ((r.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero r)
  simpa [smul_smul, hfactorial] using hscaled

end LocalCutoff.GraphTransform.JetTransform
