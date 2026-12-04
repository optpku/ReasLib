/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricPicardCertificate
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricOrderOneHolonomicity
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricOrderTwoHolonomicity
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricHigherOrderHolonomicity
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionHolonomicBridge
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.HolonomicTopSection
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.HolonomicTopSectionCertificate
import all ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricPicardCertificate

/-!
# Finite smoothness of metric graph-transform fixed points

A holonomic certificate supplies, at each positive order through $ν$,
a continuous multilinear Taylor coefficient whose left currying
differentiates the preceding coefficient. These witnesses give global
$C^ν$ regularity by the successor criterion for Taylor jets.

For a fixed small Lipschitz graph in a complete finite-dimensional
fiber, the metric bunching inequalities produce the certificate by
induction. The first-order, second-order, and higher-order steps
construct the corresponding holonomic top sections.
-/

public section

noncomputable section

open scoped NNReal Topology
open Filter Set

universe u

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A graph has a holonomic certificate if at every positive order `r ≤ d.nu` it has a
continuous multilinear top section whose left currying is the Fréchet derivative of the
order-`(r - 1)` Taylor coefficient at every real center. -/
structure MetricFixedGraphHolonomicCertificate
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) : Prop where
  topSection : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
      Continuous a ∧
        ∀ u, HasFDerivAt
          (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
          ((a u).curryLeft) u

/-- For a small Lipschitz graph in a complete real normed space, holonomic fixed top-section
certificates at every order `1 ≤ r ≤ d.nu` give a metric fixed-graph holonomicity certificate.
At each order the bounded continuous fixed section supplies the continuous witness, and its
derivative law identifies the Fréchet derivative of the order-`(r - 1)` Taylor coefficient. -/
theorem MetricFixedGraphHolonomicCertificate.ofFixedTopSections
    [CompleteSpace X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificates : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.HolonomicFixedTopSectionCertificate r (ζ : ℝ → X)) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  refine ⟨fun r hr hrν ↦ ?_⟩
  let certificate := certificates r hr hrν
  exact ⟨fun u ↦ certificate.fixedSection u,
    certificate.fixedSection.continuous, certificate.fixedSection_derivative⟩

/-- In a complete real normed space, a family of fixed-graph jet contexts at orders `m + 1`
for `m < d.nu`, available whenever the graph is `C^m`, supplies a holonomic certificate.
Its continuous multilinear top sections witness the derivative of the preceding Taylor
coefficient at every positive order through `d.nu`. -/
theorem MetricFixedGraphHolonomicCertificate.of_fixedGraphJetContexts
    [CompleteSpace X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (contexts : ∀ m : ℕ, m < d.nu →
      ContDiff ℝ m (ζ : ℝ → X) →
        LocalCutoff.GraphTransform.FixedGraphJetContext (m + 1) (ζ : ℝ → X)) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  have hcore : MetricTopSectionCore d ζ :=
    metricTopSectionCore_of_fixedGraphJetContexts d ζ contexts
  exact ⟨fun r hr hrν ↦ topSectionWitness_at_of_core d ζ hcore hr hrν⟩

/-- The top-section witness supplied by a holonomic certificate at a specified
positive order within the declared smoothness range. -/
def metricFixedGraphHolonomicCertificate_topSection
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (certificate : MetricFixedGraphHolonomicCertificate d ζ)
    (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) :
    ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
      Continuous a ∧
        ∀ u, HasFDerivAt
          (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
          ((a u).curryLeft) u :=
  certificate.topSection r hr hrν

/-- A small Lipschitz graph in a complete finite-dimensional real normed space is globally
`C^d.nu` if it has a holonomic certificate. The continuous top sections give the derivative
data for the smoothness successor criterion at each positive order. -/
theorem metricFixedGraph_contDiff_of_holonomicCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (certificate : MetricFixedGraphHolonomicCertificate d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  have hall : ∀ r : ℕ, r ≤ d.nu → ContDiff ℝ r (ζ : ℝ → X) := by
    intro r hrν
    induction r with
    | zero =>
        exact contDiff_zero.mpr ζ.1.continuous
    | succ r hprevious =>
        -- The holonomic top section supplies the derivative needed for the successor criterion.
        have hr_pos : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
        have hr_le : r ≤ d.nu := (Nat.le_succ r).trans hrν
        have hprev : ContDiff ℝ ((r + 1) - 1) (ζ : ℝ → X) := by
          have hprev' : ContDiff ℝ ((r : WithTop ℕ∞) + 1 - 1) (ζ : ℝ → X) := by
            rw [withTopNatCast_add_sub_one r]
            exact hprevious hr_le
          exact hprev'
        obtain ⟨a, ha, hderiv⟩ := certificate.topSection (r + 1) hr_pos hrν
        exact LocalCutoff.GraphTransform.contDiff_succ_of_holonomic_topSection
          hr_pos hprev a ha hderiv
  exact hall d.nu le_rfl

/-- A small Lipschitz graph in a complete finite-dimensional real normed space is globally
`C^d.nu` when its `C^m` regularity supplies a fixed-graph jet context at order `m + 1`
for every `m < d.nu`. These contexts carry the predecessor derivative and contraction data. -/
theorem metricFixedGraph_contDiff_of_jetContexts
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (contexts : ∀ m : ℕ, m < d.nu →
      ContDiff ℝ m (ζ : ℝ → X) →
        LocalCutoff.GraphTransform.FixedGraphJetContext (m + 1) (ζ : ℝ → X)) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact metricFixedGraph_contDiff_of_holonomicCertificate d ζ
    (MetricFixedGraphHolonomicCertificate.of_fixedGraphJetContexts d ζ contexts)

/-- In a complete finite-dimensional real normed space, a graph fixed by the metric
transform admits a holonomic certificate if the metric bunching inequality holds at every
positive order through `d.nu`. Its continuous top sections supply the derivative data for
the finite-jet smoothness successor criterion. -/
theorem metricFixedGraph_holonomicCertificate_of_bunching
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hfixed : d.transform ζ = ζ) : MetricFixedGraphHolonomicCertificate d ζ := by
  -- Build regularity and its holonomic witness together, so the source theorem at order `r`
  -- receives the already established `C^(r - 1)` graph as in the paper's induction.
  have hregular : ∀ r : ℕ, r ≤ d.nu →
      ContDiff ℝ r (ζ : ℝ → X) ∧
        (1 ≤ r → ∃ a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X),
          Continuous a ∧
            ∀ u, HasFDerivAt
              (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
              ((a u).curryLeft) u) := by
    intro r hrν
    induction r with
    | zero =>
        constructor
        · exact contDiff_zero.mpr ζ.1.continuous
        · intro hr
          omega
    | succ m hprevious =>
        have hmν : m ≤ d.nu := (Nat.le_succ m).trans hrν
        have hpreviousResult := hprevious hmν
        have hprev : ContDiff ℝ m (ζ : ℝ → X) := hpreviousResult.1
        have hr_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        by_cases hm_zero : m = 0
        · subst m
          have h1_pos : 1 ≤ 1 := le_rfl
          have h1_raw := h_bunching 1 h1_pos hrν
          have h1 :
              (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
                  (d.lower : ℝ)⁻¹ < 1 := by
            simpa only [pow_one] using h1_raw
          have hderiv : ∀ u : ℝ, HasDerivAt (iteratedDeriv 0 (ζ : ℝ → X))
              ((metricOrderOneFixedSlope d ζ h1).1 u) u := by
            intro u
            simpa only [iteratedDeriv_zero] using
              metricFixedGraph_hasDerivAt_orderOne d ζ hfixed h1 u
          have hcontinuous : Continuous ((metricOrderOneFixedSlope d ζ h1).1) :=
            (metricOrderOneFixedSlope d ζ h1).1.continuous
          have hwitness := topSection_of_scalar_core (ζ : ℝ → X) 0
            ((metricOrderOneFixedSlope d ζ h1).1) hcontinuous hderiv
          obtain ⟨a, ha, htop⟩ := hwitness
          have hprev_zero : ContDiff ℝ (1 - 1) (ζ : ℝ → X) := by
            have horder_zero : (0 : WithTop ℕ∞) + 1 - 1 = 0 := by
              simpa only [Nat.cast_zero] using (withTopNatCast_add_sub_one 0)
            have hprev_zero' :
                ContDiff ℝ ((0 : WithTop ℕ∞) + 1 - 1) (ζ : ℝ → X) := by
              rw [horder_zero]
              exact hprev
            simpa only [Nat.cast_zero, zero_add] using hprev_zero'
          have hcontDiffOne : ContDiff ℝ 1 (ζ : ℝ → X) :=
            LocalCutoff.GraphTransform.contDiff_succ_of_holonomic_topSection
              h1_pos hprev_zero a ha htop
          exact ⟨hcontDiffOne, fun _ ↦ ⟨a, ha, htop⟩⟩
        · have hr_two : 2 ≤ m + 1 := by
            omega
          have hscalarDerivative :
              ∃ v : ℝ → X, Continuous v ∧
                ∀ u, HasDerivAt (iteratedDeriv m (ζ : ℝ → X)) (v u) u := by
            by_cases hm_one : m = 1
            · subst m
              have h1_pos : 1 ≤ (1 : ℕ) := le_rfl
              have h2_pos : 1 ≤ (2 : ℕ) := by norm_num
              have h1ν : 1 ≤ d.nu := by omega
              have h2ν : 2 ≤ d.nu := by omega
              have h_bunching_one_raw := h_bunching 1 h1_pos h1ν
              have h_bunching_one :
                  (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
                      (d.lower : ℝ)⁻¹ < 1 := by
                simpa only [pow_one] using h_bunching_one_raw
              have h_bunching_two := h_bunching 2 h2_pos h2ν
              exact metricFixedGraph_orderTwoDerivativeSection
                d ζ hfixed hprev h_bunching_one h_bunching_two
            · have hm_two : 2 ≤ m := by omega
              let h_bunching_m := h_bunching (m + 1) hr_pos hrν
              exact metricFixedGraph_higherOrderDerivativeSection
                d ζ hfixed hm_two hrν hprev h_bunching_m
          obtain ⟨v, hv, hderiv⟩ := hscalarDerivative
          have hwitness := topSection_of_scalar_core (ζ : ℝ → X) m v hv hderiv
          obtain ⟨a, ha, htop⟩ := hwitness
          have hprev_successor : ContDiff ℝ ((m + 1) - 1) (ζ : ℝ → X) := by
            have hprev_successor' :
                ContDiff ℝ ((m : WithTop ℕ∞) + 1 - 1) (ζ : ℝ → X) := by
              rw [withTopNatCast_add_sub_one m]
              exact hprev
            exact hprev_successor'
          have hcontDiffSuccessor : ContDiff ℝ (m + 1) (ζ : ℝ → X) :=
            LocalCutoff.GraphTransform.contDiff_succ_of_holonomic_topSection
              hr_pos hprev_successor a ha htop
          have htopSuccessor :
              ∃ a : ℝ → (ℝ [×((m + 1) - 1 + 1)]→L[ℝ] X),
                Continuous a ∧
                  ∀ u, HasFDerivAt
                    (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) ((m + 1) - 1))
                    ((a u).curryLeft) u := by
            simpa only [Nat.add_sub_cancel] using ⟨a, ha, htop⟩
          simpa only [Nat.succ_eq_add_one] using
            ⟨hcontDiffSuccessor, fun _ ↦ htopSuccessor⟩
  refine ⟨?_⟩
  intro r hr hrν
  exact (hregular r hrν).2 hr

/-- In a complete finite-dimensional real normed space, a graph fixed by the metric
transform is globally `C^d.nu` if the metric bunching inequality holds at every positive
order through `d.nu`. -/
theorem metricFixedGraph_contDiff_of_bunching
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hfixed : d.transform ζ = ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  have certificate := metricFixedGraph_holonomicCertificate_of_bunching d h_bunching ζ hfixed
  exact metricFixedGraph_contDiff_of_holonomicCertificate d ζ certificate

end LocalInvariantGraph
