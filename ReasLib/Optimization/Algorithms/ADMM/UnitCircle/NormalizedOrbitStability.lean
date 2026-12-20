/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.CoordinateEnergy
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.FeedbackBounds
public import ReasLib.Optimization.Algorithms.ADMM.InitializedOrbitStability
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.DiscountedCoercivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Initialization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Discounted square summability of normalized ADMM orbits

For positive multiplier and coercivity parameters, balanced lag moments
and a unit-circle coercivity bound imply discounted stability. If the
normalized point and normal signals satisfy the subgradient graphs of
closed proper convex functions containing the zero subgradient pair, both
state histories starting at time one are discounted square summable for
discounts sufficiently close to one from below.
-/

public section

open Filter ADMM.ConvergenceProof
open scoped ENNReal Topology

namespace ADMM.UnitCircle.Causal

/-- With positive penalty and coercivity parameters, balanced lag moments,
and unit-circle coercivity, the two shifted state histories of a normalized
reduced ADMM orbit are both discounted square summable for strict discounts
sufficiently close to one. The two objectives are closed, proper, and convex,
with zero as a subgradient at zero, and the actual normals are subgradients
at the actual block points. The initial states are arbitrary. -/
theorem eventually_squareSummable_normalized_states {m ℓ : ℕ} (c : LagWeights ℓ)
    {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ)
    (hbalance : BalancedMoments c) (hcircle : HasCoercivityBound c γ κ)
    (η w : ℕ → Fin m → ℝ) (φ : Fin 2 → (Fin m → ℝ) → EReal)
    (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0)
    (hgraph : ∀ b k, IsSubgradientAt (φ b)
      (Initialized.actualNormal γ η w b k) (Initialized.actualPoint η w b k)) :
    ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ),
      Initialized.SquareSummable α (fun k ↦ η (k + 1)) ∧
      Initialized.SquareSummable α (fun k ↦ w (k + 1)) := by
  obtain ⟨c₀, δ, hc₀, hδ, hQ⟩ :=
    supplySymbol_discounted_coercivity c hγ hκ hbalance hcircle
  have hα0 : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ), 0 < α :=
    (show ∀ᶠ α : ℝ in 𝓝 (1 : ℝ), 0 < α from
      lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hα1 : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ), α < 1 := self_mem_nhdsWithin
  have hclose : ∀ᶠ α : ℝ in 𝓝[<] (1 : ℝ), 1 - δ < α :=
    (show ∀ᶠ α : ℝ in 𝓝 (1 : ℝ), 1 - δ < α from
      lt_mem_nhds (show 1 - δ < (1 : ℝ) by linarith)).filter_mono nhdsWithin_le_nhds
  have hcorr := (Supply.eventually_discountCorrection_small c).filter_mono
    (show 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
  filter_upwards [hα0, hα1, hclose, hcorr] with α ha0 ha1 hac hco
  obtain ⟨C, hC, hestimate⟩ := exists_discountedInput_norm_bound c hφ hzero ha0 ha1 hc₀ (hQ α hac ha1) hco
  let ηE : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (η k)
  let wE : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (w k)
  let q : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 (η k + (w k - w (k - 1)))
  have hfirst : ∀ k, IsSubgradientAt (φ 0)
      (WithLp.ofLp (ηE k - γ • wE k - q (k + 1))) (WithLp.ofLp (q (k + 1))) := by
    intro k
    simpa [ηE, wE, q, Initialized.actualPoint, Initialized.actualNormal,
      generatedPosition, generatedNormal] using hgraph 0 k
  have hsecond : ∀ k, IsSubgradientAt (φ 1)
      (WithLp.ofLp (q (k + 1) + γ • wE k - ηE (k + 1)))
      (WithLp.ofLp (ηE (k + 1))) := by
    intro k
    have hn : WithLp.ofLp (q (k + 1) + γ • wE k - ηE (k + 1)) =
        Initialized.actualNormal γ η w 1 k := by
      simp [ηE, wE, q, Initialized.actualNormal, generatedNormal]
      module
    have hp : WithLp.ofLp (ηE (k + 1)) = Initialized.actualPoint η w 1 k := by
      simp [ηE, Initialized.actualPoint, generatedPosition]
    rw [hn, hp]
    exact hgraph 1 k
  have hrec : ∀ k, wE (k + 1) = wE k + q (k + 1) - ηE (k + 1) := by
    intro k
    apply WithLp.ofLp_injective
    simp [ηE, wE, q]
    module
  have hs := initialized_discounted_state_memℓp hφ hzero ha0 ha1 γ q ηE wE
    hfirst hsecond hrec hC hestimate
  have hη : Memℓp (fun k ↦ α ^ (k + 1) • ηE (k + 1)) 2 := by
    simpa [discountedOutputs] using hs.1.mono'
      (fun k ↦ norm_le_pi_norm (discountedOutputs α q ηE k) 1)
  constructor
  · simpa only [ηE, WithLp.ofLp_toLp] using
      squareSummable_of_discounted_succ_memℓp ha0 ηE hη
  · simpa only [wE, WithLp.ofLp_toLp] using
      squareSummable_of_discounted_succ_memℓp ha0 wE hs.2

end ADMM.UnitCircle.Causal
