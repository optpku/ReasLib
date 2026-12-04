/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

-- Continuity of multilinear top-section values and finite-order regularity from derivative sections.
-- The constructions use the canonical iterated-derivative packaging and holonomic successor
-- criterion to connect scalar derivative data with multilinear top-section witnesses.
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionHolonomicAssembly
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.FixedGraphContext
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricPicardCertificate
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.HolonomicTopSection
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.Bilinear
public section

noncomputable section

open scoped NNReal Topology
open Filter Set

universe u

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Continuity of the multilinear top section.

The section value `topSectionValue m v = (smulRight 1 (piFieldEquiv v)).uncurryLeft` is built from
`v` by continuous (in fact linear) constructions, so `u ↦ topSectionValue m (v u)` is continuous as
soon as `v` is. -/

/-- Continuity of `u ↦ topSectionValue m (v u)` follows from continuity of `v` through the
continuous linear constructions `piFieldEquiv`, `smulRight`, and `uncurryLeft`. -/
theorem continuous_topJetSectionValue (m : ℕ) (v : ℝ → X) (hv : Continuous v) :
    Continuous (fun u ↦ topSectionValue m (v u)) :=
  continuous_topSectionValue m v hv

/-! ## Derivative sections and finite-order regularity. -/

/-- For every order `m` below `d.nu`, the graph has a continuous derivative-value section
whose values are the derivatives of its `m`-fold iterated derivative, assuming `C^m` regularity. -/
def MetricTopSectionCore (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) : Prop :=
  ∀ m : ℕ, m < d.nu → ContDiff ℝ m (ζ : ℝ → X) →
    ∃ v : ℝ → X, Continuous v ∧
      ∀ u, HasDerivAt (iteratedDeriv m (ζ : ℝ → X)) (v u) u

/-- Convert a continuous section of derivatives of order `r - 1` into a continuous multilinear
section satisfying the holonomic derivative condition at order `r`. -/
theorem topSectionWitness_of_core
    (ζ : ℝ → X)
    {r : ℕ} (hr : 1 ≤ r)
    (v : ℝ → X) (hv : Continuous v)
    (hderiv : ∀ u, HasDerivAt (iteratedDeriv (r - 1) ζ) (v u) u) :
    ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
      Continuous a ∧
        ∀ u, HasFDerivAt (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
          ((a u).curryLeft) u := by
  refine ⟨fun u ↦ topSectionValue (r - 1) (v u), continuous_topJetSectionValue (r - 1) v hv, ?_⟩
  intro u
  exact hasFDerivAt_iteratedFDeriv_of_hasDerivAt (r - 1) ζ v u (hderiv u)

/-- If derivative sections exist at every order below `d.nu`, then the graph is `C^r` for every
`r ≤ d.nu`, by induction using the holonomic successor criterion. -/
theorem contDiff_le_of_core
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hcore : MetricTopSectionCore d ζ) :
    ∀ r : ℕ, r ≤ d.nu → ContDiff ℝ r (ζ : ℝ → X) := by
  intro r
  induction r with
  | zero => intro _; exact contDiff_zero.mpr ζ.1.continuous
  | succ r ih =>
      intro hrν
      have hr_le : r ≤ d.nu := (Nat.le_succ r).trans hrν
      have hr_lt : r < d.nu := Nat.lt_of_succ_le hrν
      have hprev : ContDiff ℝ r (ζ : ℝ → X) := ih hr_le
      obtain ⟨v, hv, hderiv⟩ := hcore r hr_lt hprev
      have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      -- The predecessor order is definitionally equal to `r`.
      have hderiv' : ∀ u, HasDerivAt (iteratedDeriv ((r + 1) - 1) (ζ : ℝ → X)) (v u) u := hderiv
      have hprev' : ContDiff ℝ ((r + 1) - 1) (ζ : ℝ → X) := hprev
      obtain ⟨a, ha, hderivF⟩ := topSectionWitness_of_core (ζ : ℝ → X) hr1 v hv hderiv'
      exact LocalCutoff.GraphTransform.contDiff_succ_of_holonomic_topSection hr1 hprev' a ha hderivF

/-- For `1 ≤ r ≤ d.nu`, produce the continuous multilinear section and holonomic derivative
condition at order `r` from the derivative-section property. -/
theorem topSectionWitness_at_of_core
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hcore : MetricTopSectionCore d ζ)
    {r : ℕ} (hr : 1 ≤ r) (hrν : r ≤ d.nu) :
    ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
      Continuous a ∧
        ∀ u, HasFDerivAt (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
          ((a u).curryLeft) u := by
  have hr_lt : r - 1 < d.nu :=
    lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hr) Nat.zero_lt_one) hrν
  have hprev : ContDiff ℝ (r - 1) (ζ : ℝ → X) :=
    contDiff_le_of_core d ζ hcore (r - 1) (le_trans (Nat.sub_le r 1) hrν)
  obtain ⟨v, hv, hderiv⟩ := hcore (r - 1) hr_lt hprev
  exact topSectionWitness_of_core (ζ : ℝ → X) hr v hv hderiv

/-- A metric top-section core gives `C^r` regularity for every `r ≤ d.nu`. At each positive
order in this range it also gives a continuous multilinear section whose left currying is the
Fréchet derivative of the order-`(r - 1)` Taylor coefficient. -/
theorem contDiff_and_topSection_of_core
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hcore : MetricTopSectionCore d ζ) :
    ∀ r : ℕ, r ≤ d.nu →
      ContDiff ℝ r (ζ : ℝ → X) ∧
        (1 ≤ r → ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
          Continuous a ∧
            ∀ u, HasFDerivAt
              (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
              ((a u).curryLeft) u) := by
  intro r hrν
  exact ⟨contDiff_le_of_core d ζ hcore r hrν,
    fun hr ↦ topSectionWitness_at_of_core d ζ hcore hr hrν⟩

/-- An orderwise family of fixed-graph jet contexts supplies the continuous derivative-value
sections required by `MetricTopSectionCore`. -/
theorem metricTopSectionCore_of_fixedGraphJetContexts
    [CompleteSpace X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (contexts : ∀ m : ℕ, m < d.nu →
      ContDiff ℝ m (ζ : ℝ → X) →
        LocalCutoff.GraphTransform.FixedGraphJetContext (m + 1) (ζ : ℝ → X)) :
    MetricTopSectionCore d ζ := by
  intro m hm hprev
  let context := contexts m hm hprev
  have hcont : ContDiff ℝ 1 (iteratedDeriv m (ζ : ℝ → X)) := by
    simpa only [Nat.add_sub_cancel] using context.predecessor_iteratedDeriv_contDiff_one
  rw [contDiff_one_iff_deriv] at hcont
  refine ⟨deriv (iteratedDeriv m (ζ : ℝ → X)), hcont.2, ?_⟩
  intro u
  exact (hcont.1 u).hasDerivAt

end LocalInvariantGraph
