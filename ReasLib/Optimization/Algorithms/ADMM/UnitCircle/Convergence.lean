/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ReducedTrajectory
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Coercivity
public import ReasLib.Analysis.Convex.ClosedProperFunction
public import ReasLib.Optimization.Algorithms.ADMM.ReducedNormalization
import ReasLib.Optimization.Algorithms.ADMM.ReducedTrajectoryConvergence
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.NormalizedOrbitStability
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.ResidualBound
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.MeritSummability
import Mathlib.Tactic.NormNum

/-!
# Reduced ADMM convergence from unit-circle coercivity

For relaxation in `(1, 2)`, balanced lag weights with a positive coercivity
margin imply convergence of the reduced state from arbitrary initial values
when the objectives are closed proper convex and a reduced KKT triple exists.
Normalization around a KKT triple allows the discounted state bounds to yield
square summability of the primal residual, which gives the full reduced
convergence limits.

The affine-tilted objective differences also tend to zero along the generated
positions when the tilt is taken at any fixed reduced KKT triple.
-/

@[expose] public section

namespace ADMM.UnitCircle

open ConvergenceProof FiniteMemory

/-- At lag length at least one and relaxation in `(1, 2)`, balanced lag weights with a
strictly positive common unit-circle coercivity margin imply the full reduced convergence
limits for closed proper convex objectives admitting a reduced KKT triple, for every initial state. -/
def ReducedConvergenceCriterion : Prop :=
  ∀ (ℓ : ℕ) (c : LagWeights ℓ) {γ : ℝ},
    1 ≤ ℓ → 1 < γ → γ < 2 → BalancedMoments c → HasPositiveCoercivity c γ →
    ∀ {m : ℕ} (f g : (Fin m → ℝ) → EReal),
    IsClosedProperConvex f → IsClosedProperConvex g →
    (∃ q v u, ReducedIsKKT f g q v u) →
    ∀ z : ReducedTrajectory f g γ, ReducedTrajectory.HasConvergenceLimits z

/-- A positive unit-circle coercivity margin for balanced lag weights gives the
joint reduced ADMM convergence limits from any initial state. -/
theorem reducedConvergence_of_coercivity : ReducedConvergenceCriterion := by
  intro ℓ c γ _hℓ hγone _hγtwo hbalance hcoercive m f g hf hg hKKT z
  have hγ : 0 < γ := lt_trans (by norm_num) hγone
  obtain ⟨κ, hκ, hcircle⟩ := hcoercive
  apply ReducedTrajectory.hasConvergenceLimits_of_residual_sq_summable hγ hf hg hKKT z
  obtain ⟨qStar, vStar, uStar, hstar⟩ := hKKT
  let η : ℕ → Fin m → ℝ := fun k ↦ -(z.v k - vStar)
  let w : ℕ → Fin m → ℝ := fun k ↦ γ⁻¹ • (z.u k - uStar)
  let φOld := reducedNormalizedObjectives f g qStar vStar uStar
  let φ : Fin 2 → (Fin m → ℝ) → EReal :=
    fun b ↦ if b = 0 then φOld .F else φOld .J
  have hd := reduced_normalized_data hf hg hstar.2.1 hstar.2.2
  have hn := reduced_normalized_graph hγ.ne' hf hg z.q z.v z.u
    qStar vStar uStar hstar.1 z.recurrence z.first z.second
  have hφ : ∀ b, IsClosedProperConvex (φ b) := by
    intro b
    by_cases hb : b = 0
    · simpa only [φ, φOld, ite_eq_left hb] using hd.1 .F
    · simpa only [φ, φOld, ite_eq_right hb] using hd.1 .J
  have hz : ∀ b, IsSubgradientAt (φ b) 0 0 := by
    intro b
    by_cases hb : b = 0
    · simpa only [φ, φOld, ite_eq_left hb] using hd.2 .F
    · simpa only [φ, φOld, ite_eq_right hb] using hd.2 .J
  have hgeneration : ∀ b k, IsSubgradientAt (φ b)
      (Initialized.actualNormal γ η w b k) (Initialized.actualPoint η w b k) := by
    intro b k
    by_cases hb : b = 0
    · simpa only [φ, φOld, η, w, Initialized.actualNormal, Initialized.actualPoint,
        ite_eq_left hb] using hn .F k
    · simpa only [φ, φOld, η, w, Initialized.actualNormal, Initialized.actualPoint,
        ite_eq_right hb] using hn .J k
  have hstate := Causal.eventually_squareSummable_normalized_states c hγ hκ
    hbalance hcircle η w φ hφ hz hgeneration
  have hr := Initialized.residual_summable_of_discounted_state c hγ hκ
    hbalance hcircle η w φ hz hgeneration hstate
  apply hr.congr
  intro k
  rw [show w (k + 1) - w k = z.q (k + 1) + z.v (k + 1) from
    scaled_multiplier_difference hγ.ne' z.q z.v z.u uStar z.recurrence k]

open Filter
open scoped Topology

/-- For closed proper convex objectives and any fixed reduced KKT triple, balanced
lag weights, positive relaxation and a positive unit-circle coercivity margin
force the two affine-tilted objective values along the generated positions to
converge to zero. The fixed KKT anchor may differ from the trajectory limit. -/
theorem tiltedValues_tendsto_zero_of_coercivity {m ℓ : ℕ} {γ κ : ℝ}
    {f g : (Fin m → ℝ) → EReal} (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    {qStar vStar uStar : Fin m → ℝ} (hstar : ReducedIsKKT f g qStar vStar uStar)
    (z : ReducedTrajectory f g γ) (c : LagWeights ℓ) (hγ : 0 < γ) (hκ : 0 < κ)
    (hbalance : BalancedMoments c) (hcircle : HasCoercivityBound c γ κ) :
    ∀ b, Tendsto (fun k ↦ reducedNormalizedObjectives f g qStar vStar uStar b
      (generatedPosition (fun j ↦ -(z.v j - vStar))
        (fun j ↦ γ⁻¹ • (z.u j - uStar)) b k)) atTop (𝓝 0) := by
  let η : ℕ → Fin m → ℝ := fun k ↦ -(z.v k - vStar)
  let w : ℕ → Fin m → ℝ := fun k ↦ γ⁻¹ • (z.u k - uStar)
  let φOld := reducedNormalizedObjectives f g qStar vStar uStar
  let φ : Fin 2 → (Fin m → ℝ) → EReal := fun b ↦ if b = 0 then φOld .F else φOld .J
  have hd := reduced_normalized_data hf hg hstar.2.1 hstar.2.2
  have hn := reduced_normalized_graph hγ.ne' hf hg z.q z.v z.u
    qStar vStar uStar hstar.1 z.recurrence z.first z.second
  have hφ : ∀ b, IsClosedProperConvex (φ b) := by
    intro b
    by_cases hb : b = 0
    · simpa only [φ, φOld, ite_eq_left hb] using hd.1 .F
    · simpa only [φ, φOld, ite_eq_right hb] using hd.1 .J
  have hz : ∀ b, IsSubgradientAt (φ b) 0 0 := by
    intro b
    by_cases hb : b = 0
    · simpa only [φ, φOld, ite_eq_left hb] using hd.2 .F
    · simpa only [φ, φOld, ite_eq_right hb] using hd.2 .J
  have hgen : ∀ b k, IsSubgradientAt (φ b)
      (Initialized.actualNormal γ η w b k) (Initialized.actualPoint η w b k) := by
    intro b k
    by_cases hb : b = 0
    · simpa only [φ, φOld, η, w, Initialized.actualNormal, Initialized.actualPoint,
        ite_eq_left hb] using hn .F k
    · simpa only [φ, φOld, η, w, Initialized.actualNormal, Initialized.actualPoint,
        ite_eq_right hb] using hn .J k
  have hv := Initialized.normalized_erealValue_tendsto_zero c hγ hκ hbalance hcircle
    η w φ hφ hz hgen
  intro b
  cases b with
  | F =>
    have hzF : φ 0 0 = 0 := normalizedObjective_zero hstar.2.1
    have hvF := hv 0
    rw [hzF] at hvF
    simpa only [sub_zero, φ, φOld, Initialized.actualPoint, ite_true, η, w] using hvF
  | J =>
    have hOne : (1 : Fin 2) ≠ 0 := by decide
    have hzJ : φ 1 0 = 0 := by
      simpa only [φ, φOld, ite_eq_right hOne, reducedNormalizedObjectives, neg_zero] using
        normalizedObjective_zero hstar.2.2
    have hvJ := hv 1
    rw [hzJ] at hvJ
    simpa only [sub_zero, φ, φOld, Initialized.actualPoint, ite_eq_right hOne, η, w] using hvJ

end ADMM.UnitCircle
