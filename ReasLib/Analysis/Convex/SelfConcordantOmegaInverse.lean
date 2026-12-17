/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, §5.2.
-/

module

public import ReasLib.Analysis.Convex.SelfConcordantAuxiliary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The nonnegative branch of the self-concordant auxiliary function

The inverse used in path following must take values in the nonnegative
half-line, since the function on the larger interval (-1,∞) is not injective.
-/

@[expose] public section

namespace SelfConcordantAuxiliaryFunction

/-- On the nonnegative half-line the auxiliary function is strictly increasing. -/
theorem strictMonoOn_omega : StrictMonoOn (fun x : ℝ ↦ x - Real.log (1 + x)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  have hy : 0 < y := hx'.trans_lt hxy
  have hlt : 1 < (1 + y) / (1 + x) := (one_lt_div (by positivity)).mpr (by linarith)
  have h := Real.log_lt_sub_one_of_pos (by positivity) hlt.ne'
  rw [Real.log_div (by positivity) (by positivity)] at h
  have hle : (1 + y) / (1 + x) ≤ 1 + (y - x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hx' (sub_nonneg.mpr hxy.le)]
  dsimp only
  linarith

/-- The range of the nonnegative branch contains every nonnegative real. -/
theorem exists_omega_eq {s : ℝ} (hs : 0 ≤ s) :
    ∃ x : Set.Ici (0 : ℝ), x.val - Real.log (1 + x.val) = s := by
  let b := 4 * (s + 1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hu : s ≤ b - Real.log (1 + b) := by
    apply le_trans _ (omegaIntermediateLowerBoundRaw hb)
    rw [le_div_iff₀ (by positivity)]
    unfold b
    nlinarith [sq_nonneg s]
  have hc : ContinuousOn (fun x : ℝ ↦ x - Real.log (1 + x)) (Set.Icc 0 b) := by
    refine continuousOn_id.sub ((continuousOn_const.add continuousOn_id).log ?_)
    intro x hx
    change 1 + x ≠ 0
    linarith [hx.1]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb hc
    (show s ∈ Set.Icc ((0 : ℝ) - Real.log (1 + 0)) (b - Real.log (1 + b)) from
      ⟨by simpa using hs, hu⟩)
  exact ⟨⟨x,hx.1⟩, he⟩

end SelfConcordantAuxiliaryFunction

/-- The inverse of ω restricted to the nonnegative half-line, extended by zero
to negative inputs. -/
noncomputable def selfConcordantOmegaInverse (s : ℝ) : Set.Ioi (-1 : ℝ) :=
  if hs : 0 ≤ s then
    let x := (SelfConcordantAuxiliaryFunction.exists_omega_eq hs).choose
    ⟨x.val, lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) x.2⟩
  else ⟨0, by norm_num⟩

theorem selfConcordantOmegaInverse_nonneg (s : ℝ) :
    0 ≤ (selfConcordantOmegaInverse s : ℝ) := by
  unfold selfConcordantOmegaInverse
  split
  · rename_i hs
    exact (SelfConcordantAuxiliaryFunction.exists_omega_eq hs).choose.2
  · exact le_rfl

/-- Inversion on the full nonnegative range of ω. -/
theorem selfConcordantOmega_inverse {s : ℝ} (hs : 0 ≤ s) :
    selfConcordantOmega (selfConcordantOmegaInverse s) = s := by
  rw [selfConcordantOmegaInverse, dif_pos hs]
  exact (SelfConcordantAuxiliaryFunction.exists_omega_eq hs).choose_spec

/-- An upper bound on ω at a nonnegative argument bounds that argument. -/
theorem le_selfConcordantOmegaInverse {x s : ℝ} (hx : 0 ≤ x)
    (h : x - Real.log (1 + x) ≤ s) :
    x ≤ (selfConcordantOmegaInverse s : ℝ) := by
  have hs : 0 ≤ s := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]
  by_contra! hlt
  have hbad := SelfConcordantAuxiliaryFunction.strictMonoOn_omega
    (selfConcordantOmegaInverse_nonneg s) hx hlt
  exact hbad.not_ge (h.trans_eq (selfConcordantOmega_inverse hs).symm)
