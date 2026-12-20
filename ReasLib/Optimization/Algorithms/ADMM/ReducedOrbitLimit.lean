/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM.SubgradientGraph
public import ReasLib.Optimization.Algorithms.ADMM.ReducedTrajectory
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Module

/-!
# Limits of reduced ADMM orbits

For convergent reduced iterates, the multiplier recurrence with nonzero relaxation forces
primal feasibility at the limit. Closedness of the subgradient graphs gives stationarity for
both blocks of the extended-real convex objective.

The individual objective values converge along the orbit, including at domain boundary points.
At a KKT limit the residual vanishes and each objective's gap above its supporting affine
function tends to zero.
-/

public section

open Filter

namespace ADMM.ConvergenceProof

/-- A convergent reduced ADMM trajectory satisfies feasibility and both
stationarity conditions at its limit. The proof uses the multiplier recurrence
and closed subgradient graphs, so no continuity claim about extended-real
objectives is needed. -/
theorem reduced_limit_stationary {m : ℕ} {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    {q v u : ℕ → Fin m → ℝ} {qBar vBar uBar : Fin m → ℝ}
    {γ : ℝ} (hγ : γ ≠ 0)
    (hrec : ∀ k, u (k + 1) = u k + γ • (q (k + 1) + v (k + 1)))
    (hfirst : ∀ k, IsSubgradientAt f (-v k - u k - q (k + 1)) (q (k + 1)))
    (hsecond : ∀ k, IsSubgradientAt g (-q (k + 1) - u k - v (k + 1)) (v (k + 1)))
    (hq : Tendsto q atTop (nhds qBar)) (hv : Tendsto v atTop (nhds vBar))
    (hu : Tendsto u atTop (nhds uBar)) :
    qBar + vBar = 0 ∧ IsSubgradientAt f (-uBar) qBar ∧
      IsSubgradientAt g (-uBar) vBar := by
  have hqs : Tendsto (fun k ↦ q (k + 1)) atTop (nhds qBar) :=
    hq.comp (tendsto_add_atTop_nat 1)
  have hvs : Tendsto (fun k ↦ v (k + 1)) atTop (nhds vBar) :=
    hv.comp (tendsto_add_atTop_nat 1)
  have hus : Tendsto (fun k ↦ u (k + 1)) atTop (nhds uBar) :=
    hu.comp (tendsto_add_atTop_nat 1)
  have hrecLimit : Tendsto (fun k ↦ u (k + 1)) atTop
      (nhds (uBar + γ • (qBar + vBar))) := by
    exact (hu.add ((hqs.add hvs).const_smul γ)).congr
      (fun k ↦ (hrec k).symm)
  have hzero : γ • (qBar + vBar) = 0 := by
    have heq := tendsto_nhds_unique hrecLimit hus
    exact add_left_cancel (show uBar + γ • (qBar + vBar) = uBar + 0 by simpa using heq)
  have hfeas : qBar + vBar = 0 := (smul_eq_zero.mp hzero).resolve_left hγ
  have hnormFirst : -vBar - uBar - qBar = -uBar := by
    have hvBar : vBar = -qBar := eq_neg_of_add_eq_zero_right hfeas
    rw [hvBar]
    module
  have hnormSecond : -qBar - uBar - vBar = -uBar := by
    have hvBar : vBar = -qBar := eq_neg_of_add_eq_zero_right hfeas
    rw [hvBar]
    module
  refine ⟨hfeas, ?_, ?_⟩
  · have h := subgradient_of_tendsto hf hfirst hqs ((hv.neg.sub hu).sub hqs)
    rwa [hnormFirst] at h
  · have h := subgradient_of_tendsto hg hsecond hvs ((hqs.neg.sub hu).sub hvs)
    rwa [hnormSecond] at h

/-- Along a convergent reduced orbit, the individual objective values converge
at the generated points, including when the limit is a domain boundary. -/
theorem reduced_objectives_tendsto {m : ℕ} {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    {q v u : ℕ → Fin m → ℝ} {qBar vBar uBar : Fin m → ℝ}
    (hfirst : ∀ k, IsSubgradientAt f (-v k - u k - q (k + 1)) (q (k + 1)))
    (hsecond : ∀ k, IsSubgradientAt g (-q (k + 1) - u k - v (k + 1)) (v (k + 1)))
    (hq : Tendsto q atTop (nhds qBar)) (hv : Tendsto v atTop (nhds vBar))
    (hu : Tendsto u atTop (nhds uBar)) :
    Tendsto (fun k ↦ f (q k)) atTop (nhds (f qBar)) ∧
      Tendsto (fun k ↦ g (v k)) atTop (nhds (g vBar)) := by
  have hqs : Tendsto (fun k ↦ q (k + 1)) atTop (nhds qBar) :=
    hq.comp (tendsto_add_atTop_nat 1)
  have hvs : Tendsto (fun k ↦ v (k + 1)) atTop (nhds vBar) :=
    hv.comp (tendsto_add_atTop_nat 1)
  have hfirstLimit := subgradient_of_tendsto hf hfirst hqs ((hv.neg.sub hu).sub hqs)
  have hsecondLimit := subgradient_of_tendsto hg hsecond hvs ((hqs.neg.sub hu).sub hvs)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).1
    exact subgradient_ereal_value_tendsto hfirst hfirstLimit hqs ((hv.neg.sub hu).sub hqs)
  · apply (tendsto_add_atTop_iff_nat 1).1
    exact subgradient_ereal_value_tendsto hsecond hsecondLimit hvs ((hqs.neg.sub hu).sub hvs)

/-- For convergent reduced ADMM sequences satisfying both subgradient update laws,
the extended-real gaps above the two supporting planes at the feasible limit tend
to zero when the negated limiting multiplier supports both objectives. -/
theorem reduced_orbit_tilted_values_tendsto_zero {m : ℕ} {f g : (Fin m → ℝ) → EReal}
    {q v u : ℕ → Fin m → ℝ} {qBar vBar uBar : Fin m → ℝ}
    (hfirst : ∀ k, IsSubgradientAt f (-v k - u k - q (k + 1)) (q (k + 1)))
    (hsecond : ∀ k, IsSubgradientAt g (-q (k + 1) - u k - v (k + 1)) (v (k + 1)))
    (hfeas : qBar + vBar = 0)
    (hfBar : IsSubgradientAt f (-uBar) qBar) (hgBar : IsSubgradientAt g (-uBar) vBar)
    (hq : Tendsto q atTop (nhds qBar)) (hv : Tendsto v atTop (nhds vBar))
    (hu : Tendsto u atTop (nhds uBar)) :
    Tendsto (fun k ↦ f (q k) - f qBar +
      ((dotProduct uBar (q k - qBar) : ℝ) : EReal)) atTop (nhds 0) ∧
    Tendsto (fun k ↦ g (v k) - g vBar +
      ((dotProduct uBar (v k - vBar) : ℝ) : EReal)) atTop (nhds 0) := by
  have hqs : Tendsto (fun k ↦ q (k + 1)) atTop (nhds qBar) :=
    hq.comp (tendsto_add_atTop_nat 1)
  have hvs : Tendsto (fun k ↦ v (k + 1)) atTop (nhds vBar) :=
    hv.comp (tendsto_add_atTop_nat 1)
  have hvBar : vBar = -qBar := eq_neg_of_add_eq_zero_right hfeas
  have hnormalF : -vBar - uBar - qBar = -uBar := by
    rw [hvBar]
    module
  have hnormalG : -qBar - uBar - vBar = -uBar := by
    rw [hvBar]
    module
  have hF := tiltedERealValue_tendsto_zero hfBar hfirst hqs
    (by simpa only [hnormalF] using (hv.neg.sub hu).sub hqs)
  have hG := tiltedERealValue_tendsto_zero hgBar hsecond hvs
    (by simpa only [hnormalG] using (hqs.neg.sub hu).sub hvs)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [neg_dotProduct, EReal.coe_neg, sub_eq_add_neg, neg_neg] using hF
  · apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [neg_dotProduct, EReal.coe_neg, sub_eq_add_neg, neg_neg] using hG

end ADMM.ConvergenceProof

namespace ADMM.FiniteMemory.ReducedTrajectory

/-- For any reduced KKT limit, the two individual tilted objective values
tend to zero. The assertion includes extended-real objectives at domain
boundaries and does not assume objective continuity. -/
theorem tilted_values_tendsto_zero {m : ℕ} {γ : ℝ}
    {f g : (Fin m → ℝ) → EReal}
    (z : ReducedTrajectory f g γ)
    {qBar vBar uBar : Fin m → ℝ}
    (hKKT : ReducedIsKKT f g qBar vBar uBar)
    (hState : Tendsto (fun k ↦ (z.q k, z.v k, z.u k)) atTop
      (nhds (qBar, vBar, uBar))) :
    Tendsto (fun k ↦ f (z.q k) - f qBar +
      ((dotProduct uBar (z.q k - qBar) : ℝ) : EReal)) atTop (nhds 0) ∧
    Tendsto (fun k ↦ g (z.v k) - g vBar +
      ((dotProduct uBar (z.v k - vBar) : ℝ) : EReal)) atTop (nhds 0) := by
  obtain ⟨hfeas, hfBar, hgBar⟩ := hKKT
  exact ADMM.ConvergenceProof.reduced_orbit_tilted_values_tendsto_zero
    z.first z.second hfeas hfBar hgBar
    hState.fst_nhds hState.snd_nhds.fst_nhds hState.snd_nhds.snd_nhds

/-- A reduced KKT state limit forces the constraint residual to vanish. -/
theorem residual_tendsto_zero {m : ℕ} {γ : ℝ}
    {f g : (Fin m → ℝ) → EReal} (z : ReducedTrajectory f g γ)
    {qBar vBar uBar : Fin m → ℝ}
    (hKKT : ReducedIsKKT f g qBar vBar uBar)
    (hState : Tendsto (fun k ↦ (z.q k, z.v k, z.u k)) atTop
      (nhds (qBar, vBar, uBar))) :
    Tendsto (fun k ↦ z.q k + z.v k) atTop (nhds 0) := by
  simpa only [hKKT.1] using hState.fst_nhds.add hState.snd_nhds.fst_nhds

end ADMM.FiniteMemory.ReducedTrajectory
