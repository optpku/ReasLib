/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.UpdateTop

/-!
# Smoothness from a holonomic top Taylor section

For a real curve of class $C^{r-1}$ with $r ≥ 1$, a continuous field of
order-$r$ multilinear maps supplies the next Taylor coefficient if its left
currying gives the Fréchet derivative of the canonical order-$(r - 1)$
coefficient at every point. The resulting Taylor series proves that the
curve is of class $C^r$.
-/

public section

namespace LocalCutoff.GraphTransform

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a positive natural order `r`, a real curve `ζ` of class `C^(r - 1)` is
`C^r` if it has a continuous top Taylor coefficient `a` whose left currying is
the Fréchet derivative of the canonical order-`(r - 1)` Taylor coefficient at
every point. -/
theorem contDiff_succ_of_holonomic_topSection
    {r : ℕ} {ζ : ℝ → X}
    (hr : 1 ≤ r)
    (hprev : ContDiff ℝ (r - 1) ζ)
    (a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X))
    (ha : Continuous a)
    (hderiv : ∀ u, HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
      ((a u).curryLeft) u) :
    ContDiff ℝ r ζ := by
  have horder_prev : (r : WithTop ENat) - 1 = ((r - 1 : ℕ) : WithTop ENat) := by
    calc
      (r : WithTop ENat) - 1 = (((r : ENat) - (1 : ENat)) : WithTop ENat) :=
        (WithTop.coe_sub (a := (r : ENat)) (b := (1 : ENat))).symm
      _ = ((r - 1 : ℕ) : WithTop ENat) :=
        congrArg (fun n : ENat ↦ (n : WithTop ENat)) (ENat.natCast_sub r 1).symm
  have hprev_nat : ContDiff ℝ (r - 1 : ℕ) ζ := horder_prev ▸ hprev
  have hupdated := HasFTaylorSeriesUpTo.contDiff_update_succ_top
    (n := r - 1) hprev_nat.ftaylorSeries a ha hderiv
  have horder : ((r - 1 : ℕ) : WithTop ENat) + 1 = (r : WithTop ENat) := by
    calc
      ((r - 1 : ℕ) : WithTop ENat) + 1 =
          ((((r - 1 : ℕ) : ENat) + (1 : ENat)) : WithTop ENat) :=
        (WithTop.coe_add ((r - 1 : ℕ) : ENat) 1).symm
      _ = ((r - 1 + 1 : ℕ) : WithTop ENat) :=
        congrArg (fun n : ENat ↦ (n : WithTop ENat)) (ENat.natCast_add (r - 1) 1).symm
      _ = (r : WithTop ENat) :=
        congrArg (fun n : ℕ ↦ (n : WithTop ENat)) (Nat.sub_add_cancel hr)
  simpa only [horder] using hupdated

end LocalCutoff.GraphTransform
