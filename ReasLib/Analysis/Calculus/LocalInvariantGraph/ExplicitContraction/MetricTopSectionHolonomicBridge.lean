/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricPicardCertificate
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricInvariantGraph
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionHolonomicAssembly
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionDerivativeBridge
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionAnalyticBasics
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.FaaDiBrunoAdapter
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.Continuity
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.RadiusEnvelope
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

public section

noncomputable section

open scoped NNReal Topology
open Filter Set

universe u

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Packaging: from the scalar top-section core to the holonomic export.

Given a continuous derivative-value field `v` with `∀ u, HasDerivAt (iteratedDeriv m ζ) (v u) u`
(the *metric top-section core* at order `m`), the multilinear curry-packaging of
`MetricTopSectionHolonomicAssembly` produces the exact holonomic obligation at order `r = m + 1`.
This step is unconditional and does not depend on how the core `v` is constructed. -/

/-- Package a scalar top-section core into the holonomic top-section witness at order `m + 1`.
`a u := (topSectionValue m (v u)).curryLeft`-style witness with the continuity and the curried
Fréchet derivative equation for `y ↦ (ftaylorSeries ℝ ζ y) m`. -/
theorem topSection_of_scalar_core
    (ζ : ℝ → X) (m : ℕ) (v : ℝ → X)
    (hv : Continuous v)
    (hderiv : ∀ u, HasDerivAt (iteratedDeriv m ζ) (v u) u) :
    ∃ a : ℝ → (ℝ [×(m + 1)]→L[ℝ] X),
      Continuous a ∧
        ∀ u, HasFDerivAt (fun y ↦ (ftaylorSeries ℝ ζ y) m) ((a u).curryLeft) u := by
  refine ⟨fun u ↦ topSectionValue m (v u), continuous_topSectionValue m v hv, ?_⟩
  intro u
  exact hasFDerivAt_iteratedFDeriv_of_hasDerivAt m ζ v u (hderiv u)

/-! ## Conditional export: the holonomic top section from the metric top-section core.

`MetricTopSectionDerivativeBridge` supplies the entire orderwise reduction — the per-order
finite-smoothness induction (`contDiff_le_of_core`) and the single-order curry packaging
(`topSectionWitness_at_of_core`) — from the *metric top-section core*
`MetricTopSectionCore d ζ` (a continuous derivative-value field witnessing the pointwise
`HasDerivAt` of every scalar top iterated derivative at orders `< d.nu`).  Consequently the
frozen `topSection` obligation follows unconditionally *from the core*.

The core itself — constructing that continuous derivative-value field from bunching and the
fixed-point equation alone — is the sole remaining analytic content of Claim 1 and is isolated
as the hypothesis `hcore` below. -/

/-- **Conditional export.**  Given the metric top-section core, the frozen holonomic
`topSection` obligation holds at every order `1 ≤ r ≤ d.nu`.  This wires the core through the
cycle-safe `MetricTopSectionDerivativeBridge` reduction; the only outstanding obligation of
Claim 1 is the construction of `hcore`. -/
theorem metricFixedGraph_topSection_of_core
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hcore : MetricTopSectionCore d ζ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
        Continuous a ∧
          ∀ u, HasFDerivAt (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
            ((a u).curryLeft) u := by
  intro r hr hrν
  exact topSectionWitness_at_of_core d ζ hcore hr hrν

end LocalInvariantGraph
