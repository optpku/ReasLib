/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Extending a formal Taylor series by one order

An order-n formal Taylor witness extends through order n + 1 if a continuous
multilinear coefficient of degree n + 1, curried in its first argument, is the
Fréchet derivative of the degree-n coefficient everywhere. Updating that one
coefficient preserves all lower coefficients and gives Cⁿ⁺¹ regularity of the
original function.
-/

public section

open scoped ContDiff

universe u uE uF

namespace HasFTaylorSeriesUpTo

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/- ReasLib/Analysis/Calculus/FiniteTaylorJet/UpdateTop.lean: From project
DFP-ReasBook-4-32-1; supporting fact for the finite-smooth invariant graph,
replacing only the top formal Taylor term while retaining a predecessor Taylor series. -/
/-- Given an order-`n` Taylor witness `p` for `f`, a continuous successor coefficient `a`
whose `curryLeft` differentiates the predecessor coefficient `fun y ↦ p y n` extends
that witness through order `n + 1`, changing only the coefficient at `n + 1`. -/
theorem update_succ_top
    {n : ℕ} {f : E → F}
    {p : E → FormalMultilinearSeries 𝕜 E F}
    (hp : HasFTaylorSeriesUpTo n f p)
    (a : E → (E [×(n + 1)]→L[𝕜] F)) (ha : Continuous a)
    (hderiv : ∀ x, HasFDerivAt (fun y ↦ p y n) ((a x).curryLeft) x) :
    HasFTaylorSeriesUpTo (n + 1) f
      (fun x ↦ Function.update (p x) (n + 1) (a x)) := by
  let q : E → FormalMultilinearSeries 𝕜 E F :=
    fun x ↦ Function.update (p x) (n + 1) (a x)
  have hq_of_ne (x : E) (m : ℕ) (hm : m ≠ n + 1) : q x m = p x m := by
    exact Function.update_of_ne (β := fun k : ℕ ↦ E [×k]→L[𝕜] F) hm (a x) (p x)
  have hq_top (x : E) : q x n.succ = a x := by
    exact Function.update_self (β := fun k : ℕ ↦ E [×k]→L[𝕜] F) (n + 1) (a x) (p x)
  have hzero : ∀ x, (q x 0).curry0 = f x := by
    intro x
    have hzero_ne : (0 : ℕ) ≠ n + 1 := by omega
    exact (congrArg (fun c : E [×0]→L[𝕜] F ↦ c.curry0) (hq_of_ne x 0 hzero_ne)).trans
      (hp.zero_eq x)
  have hderiv_below : ∀ (m : ℕ), m < n + 1 → ∀ x,
      HasFDerivAt (fun y ↦ q y m) (q x m.succ).curryLeft x := by
    intro m hm x
    by_cases htop : m = n
    · subst m
      have hq_prev : (fun y ↦ q y n) = fun y ↦ p y n := by
        funext y
        exact hq_of_ne y n (by omega)
      rw [hq_prev, hq_top x]
      exact hderiv x
    · have hbelow : m < n := by omega
      have hbelow_cast : (m : ℕ∞ω) < n := by exact_mod_cast hbelow
      have hp_deriv := hp.fderiv m hbelow_cast x
      have hq_m : (fun y ↦ q y m) = fun y ↦ p y m := by
        funext y
        exact hq_of_ne y m (by omega)
      have hq_succ : q x m.succ = p x m.succ :=
        hq_of_ne x m.succ (by omega)
      rw [hq_m, hq_succ]
      exact hp_deriv
  have hcont : ∀ (m : ℕ), m ≤ n + 1 → Continuous (q · m) := by
    intro m hm
    by_cases htop : m = n + 1
    · subst m
      have hq_m : (q · (n + 1)) = a := by
        funext x
        exact hq_top x
      rw [hq_m]
      exact ha
    · have hbelow : m ≤ n := by omega
      have hbelow_cast : (m : ℕ∞ω) ≤ n := by exact_mod_cast hbelow
      have hp_cont := hp.cont m hbelow_cast
      have hq_m : (q · m) = (p · m) := by
        funext y
        exact hq_of_ne y m htop
      rw [hq_m]
      exact hp_cont
  have hseries : HasFTaylorSeriesUpTo (n + 1) f q := by
    have hcont_cast : ∀ (m : ℕ), (m : ℕ∞ω) ≤ n + 1 → Continuous (q · m) := by
      intro m hm
      have hm_nat : m ≤ n + 1 := by exact_mod_cast hm
      exact hcont m hm_nat
    refine ⟨hzero, ?_, hcont_cast⟩
    intro m hm x
    have hm_nat : m < n + 1 := by exact_mod_cast hm
    exact hderiv_below m hm_nat x
  simpa only [q] using hseries

/-- An order-`n` Taylor witness `p` for `f` and a continuous successor coefficient `a`
whose `curryLeft` differentiates `fun y ↦ p y n` give `C^(n + 1)` regularity of the
same function `f`. -/
theorem contDiff_update_succ_top
    {n : ℕ} {f : E → F}
    {p : E → FormalMultilinearSeries 𝕜 E F}
    (hp : HasFTaylorSeriesUpTo n f p)
    (a : E → (E [×(n + 1)]→L[𝕜] F)) (ha : Continuous a)
    (hderiv : ∀ x, HasFDerivAt (fun y ↦ p y n) ((a x).curryLeft) x) :
    ContDiff 𝕜 (n + 1) f := by
  exact (update_succ_top hp a ha hderiv).contDiff

end HasFTaylorSeriesUpTo
