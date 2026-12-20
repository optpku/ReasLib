/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricFiniteSmooth
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.HolonomicTopSectionCertificate

public section

noncomputable section

open scoped NNReal Topology

universe u

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-!
# Structured finite-smooth certificates for metric graph transforms

At each positive order up to the declared order, a structured certificate stores a
continuous top section and its predecessor derivative equation. The section can be
used directly in bounded fixed-section constructions or supplied as a witness to
the existential holonomicity criterion.
-/

/-- A finite-smooth metric certificate consists of quantitative bunching and one holonomic
top-section certificate for every positive order up to the declared order. -/
structure MetricFiniteSmoothCertificate
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) : Type u where
  bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
      (d.lower : ℝ)⁻¹ ^ r < 1
  topSection : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r

/-!
A bounded-section operator certificate records a pointwise contraction estimate,
a bounded fixed section, and a holonomic top section at a single order. The operator
is an explicit input.
-/

/-- A top-section operator certificate records a strict contraction on bounded continuous
sections, a bounded fixed section, and a holonomic top section specified independently. -/
structure MetricTopSectionOperatorCertificate
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (r : ℕ) : Type u where
  operator :
    (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
  contractionFactor : ℝ≥0
  contractionFactor_lt_one : contractionFactor < 1
  dist_apply_le : ∀ f g u,
    dist (operator f u) (operator g u) ≤ contractionFactor * dist f g
  fixedSection : BoundedContinuousFunction ℝ
    ((ℝ [×(r - 1 + 1)]→L[ℝ] X))
  fixedSection_is_fixed : operator fixedSection = fixedSection
  fixedSection_holonomic :
    LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r

/-- A bounded-section contraction, a supplied bounded fixed section, and an independent
holonomic top section give a metric operator certificate. -/
noncomputable def metricTopSectionOperatorCertificate_of_boundedSectionContraction
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    {T : (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))}
    (data : LocalCutoff.GraphTransform.BoundedSectionContractionCertificate T)
    (fixedSection : BoundedContinuousFunction ℝ
      ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : T fixedSection = fixedSection)
    (holonomic : LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r) :
    MetricTopSectionOperatorCertificate d ζ r :=
  { operator := T
    contractionFactor := data.contractionFactor
    contractionFactor_lt_one := data.contractionFactor_lt_one
    dist_apply_le := data.dist_apply_le
    fixedSection := fixedSection
    fixedSection_is_fixed := hfixed
    fixedSection_holonomic := holonomic }

/-- Bounded top-section operator data, a supplied bounded fixed section, and independent
holonomic predecessor data give a metric operator certificate at order `r`. -/
noncomputable def MetricTopSectionOperatorCertificate.ofBoundedTopSectionData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    (data : LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
      (X := X) (r - 1 + 1))
    (fixedSection : BoundedContinuousFunction ℝ
      ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : data.operator fixedSection = fixedSection)
    (predecessor : LocalCutoff.GraphTransform.HolonomicTopSectionData
      (ζ : ℝ → X) r) :
    MetricTopSectionOperatorCertificate d ζ r :=
  metricTopSectionOperatorCertificate_of_boundedSectionContraction
    data.toSectionContractionCertificate
    fixedSection hfixed predecessor

/-!
A holonomic fixed-section certificate supplies the metric contraction fields
directly. Its fixed section, evaluated pointwise, supplies the holonomic value and
the associated predecessor derivative equation.
-/

/-- A holonomic fixed-section certificate gives a metric operator certificate whose
holonomic value is the supplied bounded fixed section evaluated pointwise. -/
noncomputable def metricTopSectionOperatorCertificate_of_holonomicFixedTopSection
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    (certificate :
      LocalCutoff.GraphTransform.HolonomicFixedTopSectionCertificate r (ζ : ℝ → X)) :
    MetricTopSectionOperatorCertificate d ζ r :=
  { operator := certificate.data.operator
    contractionFactor := certificate.data.contractionFactor
    contractionFactor_lt_one := certificate.data.contractionFactor_lt_one
    dist_apply_le := certificate.data.dist_apply_le
    fixedSection := certificate.fixedSection
    fixedSection_is_fixed := certificate.fixedSection_is_fixed
    fixedSection_holonomic :=
      { value := fun u ↦ certificate.fixedSection u
        continuous_value := certificate.fixedSection.continuous
        derivative := certificate.fixedSection_derivative } }

/-- Every bounded section fixed by the operator equals the recorded fixed section,
by the strict pointwise contraction estimate. -/
theorem MetricTopSectionOperatorCertificate.fixedSection_unique
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    (certificate : MetricTopSectionOperatorCertificate d ζ r)
    (a : BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (ha : certificate.operator a = a) :
    a = certificate.fixedSection := by
  have hcontract : ContractingWith certificate.contractionFactor certificate.operator :=
    BoundedContinuousFunction.contractingWith_of_dist_apply_le_mul
      certificate.contractionFactor_lt_one certificate.dist_apply_le
  exact hcontract.fixedPoint_unique' ha certificate.fixedSection_is_fixed

/-- A family of metric operator certificates at all positive orders through `d.nu`
supplies existential holonomicity via the holonomic sections already stored in the certificates. -/
theorem metricFixedGraph_holonomicCertificate_of_operatorCertificates
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (operators : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      MetricTopSectionOperatorCertificate d ζ r) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  refine ⟨fun r hr hrν ↦ ?_⟩
  let certificate := operators r hr hrν
  exact ⟨certificate.fixedSection_holonomic.value,
    certificate.fixedSection_holonomic.continuous_value,
    certificate.fixedSection_holonomic.derivative⟩

/-- Quantitative bunching and metric operator certificates at all positive orders through
`d.nu` give a finite-smooth certificate storing the operators' supplied holonomic sections. -/
noncomputable def metricFiniteSmoothCertificate_of_operatorCertificates
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (operators : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      MetricTopSectionOperatorCertificate d ζ r) :
    MetricFiniteSmoothCertificate d ζ :=
  { bunching := h_bunching
    topSection := fun r hr hrν ↦ (operators r hr hrν).fixedSection_holonomic }

/-- The stored continuous top sections and derivative equations witness existential
holonomicity at every positive order through `d.nu`. -/
theorem MetricFiniteSmoothCertificate.toHolonomicCertificate
    [CompleteSpace X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricFiniteSmoothCertificate d ζ) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  refine ⟨fun r hr hrν ↦ ?_⟩
  let c := certificate.topSection r hr hrν
  exact ⟨c.value, c.continuous_value, c.derivative⟩

/-- Quantitative bunching and existential holonomicity give a finite-smooth certificate
by choosing a continuous top-section witness with its predecessor derivative equation at each order. -/
noncomputable def MetricFiniteSmoothCertificate.ofHolonomicCertificate
    [CompleteSpace X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (certificate : MetricFixedGraphHolonomicCertificate d ζ) :
    MetricFiniteSmoothCertificate d ζ :=
  { bunching := h_bunching
    topSection := fun r hr hrν ↦
      let witness := Classical.choose (certificate.topSection r hr hrν)
      { value := witness
        continuous_value := (Classical.choose_spec (certificate.topSection r hr hrν)).1
        derivative := (Classical.choose_spec (certificate.topSection r hr hrν)).2 } }

/-- A structured finite-smooth certificate gives the graph global `C^d.nu` regularity
via the existential holonomicity criterion. -/
theorem metricFixedGraph_contDiff_of_finiteSmoothCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricFiniteSmoothCertificate d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact metricFixedGraph_contDiff_of_holonomicCertificate d ζ
    certificate.toHolonomicCertificate

/-- Metric bunching and operator certificates at every positive order through `d.nu`
give global `C^d.nu` regularity of the graph. -/
theorem metricFixedGraph_contDiff_of_operatorCertificates
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (operators : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      MetricTopSectionOperatorCertificate d ζ r) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact metricFixedGraph_contDiff_of_finiteSmoothCertificate
    (metricFiniteSmoothCertificate_of_operatorCertificates h_bunching operators)

/-- Metric bunching and holonomic fixed-section certificates at all positive orders
through `d.nu` give global `C^d.nu` regularity of the graph. -/
theorem metricFixedGraph_contDiff_of_holonomicFixedTopSectionCertificates
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (certificates : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.HolonomicFixedTopSectionCertificate r (ζ : ℝ → X)) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  apply metricFixedGraph_contDiff_of_operatorCertificates h_bunching
  intro r hr hrν
  exact metricTopSectionOperatorCertificate_of_holonomicFixedTopSection
    (certificates r hr hrν)

/-- Metric bunching and predecessor derivative equations for the canonical fixed sections
of the bounded operators at all positive orders through `d.nu` give global `C^d.nu` regularity. -/
theorem metricFixedGraph_contDiff_of_canonicalTopSectionOperators
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (operators : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
        (X := X) (r - 1 + 1))
    (hderiv : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu, ∀ u,
      HasFDerivAt
        (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
        ((LocalCutoff.GraphTransform.canonicalFixedTopSection
          (operators r hr hrν) u).curryLeft) u) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  apply metricFixedGraph_contDiff_of_holonomicFixedTopSectionCertificates h_bunching
  intro r hr hrν
  exact LocalCutoff.GraphTransform.canonicalHolonomicFixedTopSectionCertificate
    (operators r hr hrν) (hderiv r hr hrν)

/-- A finite-smooth certificate gives global `C^d.nu` regularity and identifies every
stored top section with the corresponding iterated Fréchet derivative at every center. -/
theorem metricFixedGraph_contDiff_and_topSections_eq_iteratedFDeriv
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricFiniteSmoothCertificate d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) ∧
      ∀ (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) (u : ℝ),
        (certificate.topSection r hr hrν).value u =
          iteratedFDeriv ℝ (r - 1 + 1) (ζ : ℝ → X) u := by
  have hcont := metricFixedGraph_contDiff_of_finiteSmoothCertificate certificate
  refine ⟨hcont, ?_⟩
  intro r hr hrν u
  have hprevOrder : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ (d.nu : WithTop ℕ∞) := by
    exact_mod_cast (Nat.sub_le r 1).trans hrν
  have hprev : ContDiff ℝ (r - 1) (ζ : ℝ → X) := hcont.of_le hprevOrder
  exact ((certificate.topSection r hr hrν).contDiff_succ_and_eq_iteratedFDeriv hr hprev).2 u

/-- At order `r`, a metric contraction package stores the operator and its contraction
certificate, a supplied bounded fixed section, and independent holonomic predecessor data. -/
structure MetricContractionAndHolonomicData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (r : ℕ) : Type u where
  operator :
    (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
  contraction :
    LocalCutoff.GraphTransform.BoundedSectionContractionCertificate operator
  fixedSection : BoundedContinuousFunction ℝ
    ((ℝ [×(r - 1 + 1)]→L[ℝ] X))
  fixedSection_is_fixed : operator fixedSection = fixedSection
  predecessor : LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r

/-- A bounded top-section operator and its contraction estimate, a supplied fixed section
with its fixedness proof, and independent holonomic predecessor data form a metric
contraction package at order `r`. -/
noncomputable def MetricContractionAndHolonomicData.ofBoundedTopSectionData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    (data : LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
      (X := X) (r - 1 + 1))
    (fixedSection : BoundedContinuousFunction ℝ
      ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : data.operator fixedSection = fixedSection)
    (predecessor : LocalCutoff.GraphTransform.HolonomicTopSectionData
      (ζ : ℝ → X) r) :
    MetricContractionAndHolonomicData d ζ r :=
  { operator := data.operator
    contraction := data.toSectionContractionCertificate
    fixedSection := fixedSection
    fixedSection_is_fixed := hfixed
    predecessor := predecessor }

/-- Convert a contraction package into a metric operator certificate using its
supplied contraction, fixed section, fixedness, and holonomic predecessor data. -/
noncomputable def MetricContractionAndHolonomicData.toOperatorCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    (data : MetricContractionAndHolonomicData d ζ r) :
    MetricTopSectionOperatorCertificate d ζ r :=
  metricTopSectionOperatorCertificate_of_boundedSectionContraction data.contraction
    data.fixedSection data.fixedSection_is_fixed data.predecessor

/-- If the real coercion of the order-`r` metric bunching factor is below one, then the
nonnegative factor is below one. -/
theorem metricTopSectionBunchingFactor_lt_one_of_real
    {d : MetricGraphTransformData X} {r : ℕ}
    (h_bunching : (metricReservedTopFactor d r : ℝ) < 1) :
    metricReservedTopFactor d r < 1 :=
  NNReal.coe_lt_coe.mp (by simpa only [NNReal.coe_one] using h_bunching)

/-- The real bunching bound on the graph-transform rate times the inverse lower bound to
the power `r` implies that the nonnegative order-`r` factor is below one. -/
theorem metricTopSectionBunchingFactor_lt_one_of_bunching
    {d : MetricGraphTransformData X} {r : ℕ}
    (h_bunching :
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1) :
    metricReservedTopFactor d r < 1 :=
  metricTopSectionBunchingFactor_lt_one_of_real (by
    rw [metricReservedTopFactor_coe]
    exact h_bunching)

/-- A strict real bunching bound and a pointwise distance estimate in terms of the
supremum distance of the input sections give a bounded-section contraction certificate
with the order-`r` metric factor. -/
noncomputable def boundedSectionContractionCertificate_of_metricBunching
    [CompleteSpace X]
    {d : MetricGraphTransformData X}
    {r : ℕ}
    {T : (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))}
    (h_bunching : (metricReservedTopFactor d r : ℝ) < 1)
    (hpoint : ∀ f g u,
      dist (T f u) (T g u) ≤ (metricReservedTopFactor d r : ℝ) * dist f g) :
  LocalCutoff.GraphTransform.BoundedSectionContractionCertificate T :=
  LocalCutoff.GraphTransform.BoundedSectionContractionCertificate.of_dist_apply_le_mul
    (metricReservedTopFactor d r) (metricTopSectionBunchingFactor_lt_one_of_real h_bunching) hpoint

/-- A strict metric bunching bound and pointwise distance estimate, together with a
supplied bounded fixed section and independent holonomic predecessor data, give an
order-`r` metric top-section operator certificate. -/
noncomputable def metricTopSectionOperatorCertificate_of_metricBunching
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {r : ℕ}
    {T : (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))}
    (h_bunching : (metricReservedTopFactor d r : ℝ) < 1)
    (hpoint : ∀ f g u,
      dist (T f u) (T g u) ≤ (metricReservedTopFactor d r : ℝ) * dist f g)
    (fixedSection : BoundedContinuousFunction ℝ
      ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : T fixedSection = fixedSection)
    (data : LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r) :
    MetricTopSectionOperatorCertificate d ζ r :=
  metricTopSectionOperatorCertificate_of_boundedSectionContraction
    (boundedSectionContractionCertificate_of_metricBunching h_bunching hpoint)
    fixedSection hfixed data

/-- At order one, a strict metric bunching bound and pointwise estimate, a bounded
fixed section, and order-one holonomic data give a metric top-section operator certificate. -/
noncomputable def metricTopSectionOperatorCertificate_of_orderOneData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    {T : (BoundedContinuousFunction ℝ ((ℝ [×1]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×1]→L[ℝ] X)))}
    (h_bunching : (metricReservedTopFactor d 1 : ℝ) < 1)
    (hpoint : ∀ f g u,
      dist (T f u) (T g u) ≤ (metricReservedTopFactor d 1 : ℝ) * dist f g)
    (fixedSection : BoundedContinuousFunction ℝ ((ℝ [×1]→L[ℝ] X)))
    (hfixed : T fixedSection = fixedSection)
    (data : OrderOneHolonomicSectionData (ζ : ℝ → X)) :
    MetricTopSectionOperatorCertificate d ζ 1 :=
  metricTopSectionOperatorCertificate_of_metricBunching h_bunching hpoint fixedSection hfixed
    (holonomicTopSectionData_of_orderOne data)

/-- Real bunching bounds and contraction packages at every positive order through
`d.nu` give a finite-smooth certificate storing the packages’ holonomic predecessor data. -/
noncomputable def metricFiniteSmoothCertificate_of_contraction_and_data
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (packages : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      MetricContractionAndHolonomicData d ζ r) :
    MetricFiniteSmoothCertificate d ζ :=
  metricFiniteSmoothCertificate_of_operatorCertificates h_bunching
    (fun r hr hrν ↦ (packages r hr hrν).toOperatorCertificate)

/-- The predecessor data in the contraction packages at every positive order through
`d.nu` give a holonomic certificate for the graph. -/
theorem metricFixedGraph_holonomicCertificate_of_contraction_and_data
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (packages : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      MetricContractionAndHolonomicData d ζ r) :
    MetricFixedGraphHolonomicCertificate d ζ :=
  metricFixedGraph_holonomicCertificate_of_operatorCertificates
    (fun r hr hrν ↦ (packages r hr hrν).toOperatorCertificate)

/-- Real bunching bounds and contraction packages at every positive order through
`d.nu` give the graph global `ContDiff ℝ d.nu` regularity. -/
theorem metricFixedGraph_contDiff_of_contraction_and_data
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (packages : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      MetricContractionAndHolonomicData d ζ r) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact metricFixedGraph_contDiff_of_finiteSmoothCertificate
    (metricFiniteSmoothCertificate_of_contraction_and_data h_bunching packages)

/-- Real bunching bounds and the bounded top-section operators, fixed sections, and
independent holonomic predecessor data at each positive order through `d.nu` give a
finite-smooth certificate storing the supplied predecessor data. -/
noncomputable def MetricFiniteSmoothCertificate.ofBoundedTopSectionData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (data : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
        (X := X) (r - 1 + 1))
    (fixedSection : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      (data r hr hrν).operator (fixedSection r hr hrν) = fixedSection r hr hrν)
    (predecessor : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r) :
    MetricFiniteSmoothCertificate d ζ :=
  metricFiniteSmoothCertificate_of_contraction_and_data h_bunching
    (fun r hr hrν ↦ MetricContractionAndHolonomicData.ofBoundedTopSectionData
      (data r hr hrν) (fixedSection r hr hrν) (hfixed r hr hrν)
      (predecessor r hr hrν))

/-- Real bunching bounds and bounded top-section operators with supplied fixed sections and
independent holonomic predecessor data at every positive order through `d.nu` give
global `ContDiff ℝ d.nu` regularity of the graph. -/
theorem metricFixedGraph_contDiff_of_boundedTopSectionData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1)
    (data : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
        (X := X) (r - 1 + 1))
    (fixedSection : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      (data r hr hrν).operator (fixedSection r hr hrν) = fixedSection r hr hrν)
    (predecessor : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact metricFixedGraph_contDiff_of_finiteSmoothCertificate
    (MetricFiniteSmoothCertificate.ofBoundedTopSectionData h_bunching data fixedSection hfixed
      predecessor)

/-- Bounded top-section operators with supplied fixed sections and independent holonomic
predecessor data through order `d.nu` give an orderwise holonomic certificate for the
graph, using the continuous sections and derivative equations in the predecessor data. -/
theorem metricFixedGraph_holonomicCertificate_of_boundedTopSectionData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (data : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
        (X := X) (r - 1 + 1))
    (fixedSection : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
    (hfixed : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      (data r hr hrν).operator (fixedSection r hr hrν) = fixedSection r hr hrν)
    (predecessor : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
      LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  apply metricFixedGraph_holonomicCertificate_of_contraction_and_data
  intro r hr hrν
  exact MetricContractionAndHolonomicData.ofBoundedTopSectionData
    (data r hr hrν) (fixedSection r hr hrν) (hfixed r hr hrν)
    (predecessor r hr hrν)

/-- An orderwise metric certificate records the strict real bunching inequality and a
contraction package for each positive order through `d.nu`. Each package supplies a
bounded fixed section and independent holonomic predecessor data. -/
structure MetricOrderwiseCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) : Type u where
  bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
      (d.lower : ℝ)⁻¹ ^ r < 1
  orderData : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    MetricContractionAndHolonomicData d ζ r

/-- The bunching bounds and contraction packages give a finite-smooth certificate whose top
sections are taken from the supplied holonomic predecessor data. -/
noncomputable def MetricOrderwiseCertificate.toFiniteSmoothCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricOrderwiseCertificate d ζ) :
    MetricFiniteSmoothCertificate d ζ :=
  metricFiniteSmoothCertificate_of_contraction_and_data certificate.bunching certificate.orderData

/-- The orderwise contraction packages yield a holonomic certificate for the fixed graph
independently of the bunching inequalities. -/
theorem MetricOrderwiseCertificate.toHolonomicCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricOrderwiseCertificate d ζ) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  exact metricFixedGraph_holonomicCertificate_of_contraction_and_data certificate.orderData

/-- An orderwise metric certificate gives global `ContDiff ℝ d.nu` regularity of the fixed graph. -/
theorem MetricOrderwiseCertificate.contDiff
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricOrderwiseCertificate d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact metricFixedGraph_contDiff_of_finiteSmoothCertificate
    certificate.toFiniteSmoothCertificate

/-- An orderwise metric certificate gives global smoothness through `d.nu` and identifies
each top section stored by its finite-smooth certificate, at every real center, with
the corresponding iterated Fréchet derivative of the fixed graph. -/
theorem MetricOrderwiseCertificate.contDiff_and_topSections_eq_iteratedFDeriv
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricOrderwiseCertificate d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) ∧
      ∀ (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) (u : ℝ),
        (certificate.toFiniteSmoothCertificate.topSection r hr hrν).value u =
          iteratedFDeriv ℝ (r - 1 + 1) (ζ : ℝ → X) u := by
  exact metricFixedGraph_contDiff_and_topSections_eq_iteratedFDeriv
    certificate.toFiniteSmoothCertificate

/-- At each positive order through `d.nu`, a metric top-section assembly supplies a
bunching bound, an operator on bounded continuous sections with a pointwise distance
estimate, and a bounded fixed section whose left curry gives the Fréchet derivative
of the predecessor Taylor coefficient. -/
structure MetricTopSectionAssembly
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) : Type u where
  bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
      (d.lower : ℝ)⁻¹ ^ r < 1
  candidateOperator : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))) →
      (BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X)))
  pointwiseContraction : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
    ∀ f g u,
      dist ((candidateOperator r hr hrν) f u) ((candidateOperator r hr hrν) g u) ≤
        (metricReservedTopFactor d r : ℝ) * dist f g
  fixedSection : ∀ r : ℕ, ∀ _hr : 1 ≤ r, ∀ _hrν : r ≤ d.nu,
    BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))
  fixedSection_is_fixed : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu,
    (candidateOperator r hr hrν) (fixedSection r hr hrν) = fixedSection r hr hrν
  predecessorDerivative : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu, ∀ u,
    HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
      ((fixedSection r hr hrν u).curryLeft) u

/-- The bunching bound at an admissible order makes the prescribed nonnegative metric
factor strictly less than one. -/
theorem MetricTopSectionAssembly.factor_lt_one
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ)
    (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) :
    metricReservedTopFactor d r < 1 := by
  exact metricTopSectionBunchingFactor_lt_one_of_bunching
    (assembly.bunching r hr hrν)

/-- At an admissible order, the candidate and its pointwise estimate give bounded
top-section operator data with the prescribed strict metric contraction factor. -/
noncomputable def MetricTopSectionAssembly.candidateOperatorData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ)
    (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) :
    LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
      (X := X) (r - 1 + 1) :=
  { operator := assembly.candidateOperator r hr hrν
    contractionFactor := metricReservedTopFactor d r
    contractionFactor_lt_one := assembly.factor_lt_one r hr hrν
    dist_apply_le := assembly.pointwiseContraction r hr hrν }

/-- The supplied bounded fixed section is continuous and its predecessor derivative
equation makes it a holonomic top section at the given order. -/
noncomputable def MetricTopSectionAssembly.predecessorData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ)
    (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) :
    LocalCutoff.GraphTransform.HolonomicTopSectionData (ζ : ℝ → X) r :=
  { value := fun u ↦ assembly.fixedSection r hr hrν u
    continuous_value := (assembly.fixedSection r hr hrν).continuous
    derivative := assembly.predecessorDerivative r hr hrν }

/-- At each admissible order, the candidate operator, its bounded fixed section and
fixedness proof, and the predecessor derivative data give metric contraction and
holonomicity data. -/
noncomputable def MetricTopSectionAssembly.orderData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d.nu → MetricContractionAndHolonomicData d ζ r :=
  fun r hr hrν ↦ MetricContractionAndHolonomicData.ofBoundedTopSectionData
    (assembly.candidateOperatorData r hr hrν)
    (assembly.fixedSection r hr hrν)
    (assembly.fixedSection_is_fixed r hr hrν)
    (assembly.predecessorData r hr hrν)

/-- At each admissible order, the supplied operator and fixed section give a metric
operator certificate with the prescribed contraction factor and predecessor data. -/
noncomputable def MetricTopSectionAssembly.operatorCertificates
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d.nu → MetricTopSectionOperatorCertificate d ζ r :=
  fun r hr hrν ↦ MetricTopSectionOperatorCertificate.ofBoundedTopSectionData
    (assembly.candidateOperatorData r hr hrν)
    (assembly.fixedSection r hr hrν)
    (assembly.fixedSection_is_fixed r hr hrν)
    (assembly.predecessorData r hr hrν)

/-- The bunching bounds and the contraction and holonomicity data at each admissible
order form an orderwise metric certificate. -/
noncomputable def MetricTopSectionAssembly.toOrderwiseCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    MetricOrderwiseCertificate d ζ :=
  { bunching := assembly.bunching
    orderData := assembly.orderData }

/-- The orderwise certificate of an assembly gives a finite-smooth certificate whose
top sections come from the supplied bounded fixed sections. -/
noncomputable def MetricTopSectionAssembly.toFiniteSmoothCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    MetricFiniteSmoothCertificate d ζ :=
  assembly.toOrderwiseCertificate.toFiniteSmoothCertificate

/-- Evaluating a top section stored by the finite-smooth conversion gives the
supplied bounded fixed section at the same order and center. -/
theorem MetricTopSectionAssembly.toFiniteSmoothCertificate_topSection_value
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ)
    (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) (x : ℝ) :
    (assembly.toFiniteSmoothCertificate.topSection r hr hrν).value x =
      assembly.fixedSection r hr hrν x := by
  rfl

/-- The orderwise holonomic data give a holonomic certificate for the fixed graph
independently of the bunching conclusion. -/
theorem MetricTopSectionAssembly.toHolonomicCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  exact assembly.toOrderwiseCertificate.toHolonomicCertificate

/-- The supplied contraction and holonomic data with the bunching bounds yield
global `ContDiff ℝ d.nu` regularity of the fixed graph. -/
theorem MetricTopSectionAssembly.contDiff
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact assembly.toOrderwiseCertificate.contDiff

/-- A metric top-section assembly gives global smoothness through `d.nu` and
identifies each supplied fixed section at every real center with the corresponding
iterated Fréchet derivative of the fixed graph. -/
theorem MetricTopSectionAssembly.contDiff_and_fixedSection_eq_iteratedFDeriv
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (assembly : MetricTopSectionAssembly d ζ) :
    ContDiff ℝ d.nu (ζ : ℝ → X) ∧
      ∀ (r : ℕ) (hr : 1 ≤ r) (hrν : r ≤ d.nu) (u : ℝ),
        assembly.fixedSection r hr hrν u =
          iteratedFDeriv ℝ (r - 1 + 1) (ζ : ℝ → X) u := by
  have hcont : ContDiff ℝ d.nu (ζ : ℝ → X) := assembly.contDiff
  refine ⟨hcont, ?_⟩
  intro r hr hrν u
  have hprevNat : r - 1 ≤ d.nu := (Nat.sub_le r 1).trans hrν
  have hprevOrder : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ (d.nu : WithTop ℕ∞) := by
    exact_mod_cast hprevNat
  have hprev : ContDiff ℝ (r - 1) (ζ : ℝ → X) := hcont.of_le hprevOrder
  exact (assembly.predecessorData r hr hrν).contDiff_succ_and_eq_iteratedFDeriv
    hr hprev |>.2 u

/-- At each positive order through `d.nu`, a bounded top-section contraction selects
a canonical fixed section. The certificate separately supplies the derivative equation
identifying that section with the derivative of the predecessor Taylor coefficient. -/
structure MetricCanonicalOrderwiseCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) : Type u where
  operators : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
    LocalCutoff.GraphTransform.BoundedTopSectionOperatorData
      (X := X) (r - 1 + 1)
  predecessorDerivative : ∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ hrν : r ≤ d.nu, ∀ u,
    HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) (r - 1))
      ((LocalCutoff.GraphTransform.canonicalFixedTopSection
        (operators r hr hrν) u).curryLeft) u

/-- The canonical fixed sections and their predecessor derivative equations give metric
contraction and holonomicity data at each positive order through `d.nu`. -/
noncomputable def MetricCanonicalOrderwiseCertificate.orderData
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricCanonicalOrderwiseCertificate d ζ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d.nu → MetricContractionAndHolonomicData d ζ r :=
  fun r hr hrν ↦
    let data := certificate.operators r hr hrν
    let fixed := LocalCutoff.GraphTransform.canonicalFixedTopSection data
    { operator := data.operator
      contraction :=
        { contractionFactor := data.contractionFactor
          contractionFactor_lt_one := data.contractionFactor_lt_one
          dist_apply_le := data.dist_apply_le }
      fixedSection := fixed
      fixedSection_is_fixed :=
        LocalCutoff.GraphTransform.canonicalFixedTopSection_is_fixed data
      predecessor :=
        { value := fun u ↦ fixed u
          continuous_value := fixed.continuous
          derivative := certificate.predecessorDerivative r hr hrν }
    }

/-- The canonical fixed section and its predecessor derivative equation give a
holonomic fixed top-section certificate for graph-jet realization at each required order. -/
noncomputable def MetricCanonicalOrderwiseCertificate.holonomicTopSectionCertificates
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricCanonicalOrderwiseCertificate d ζ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      LocalCutoff.GraphTransform.HolonomicFixedTopSectionCertificate r (ζ : ℝ → X) :=
  fun r hr hrν ↦ LocalCutoff.GraphTransform.canonicalHolonomicFixedTopSectionCertificate
    (certificate.operators r hr hrν)
    (certificate.predecessorDerivative r hr hrν)

/-- The canonical fixed sections and their predecessor derivative equations give a
holonomic certificate for the metric fixed graph. -/
theorem MetricCanonicalOrderwiseCertificate.toHolonomicCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricCanonicalOrderwiseCertificate d ζ) :
    MetricFixedGraphHolonomicCertificate d ζ := by
  exact metricFixedGraph_holonomicCertificate_of_contraction_and_data certificate.orderData

/-- Adding the strict real bunching inequality at each required order to the canonical
contraction and predecessor data gives an orderwise metric certificate. -/
noncomputable def MetricCanonicalOrderwiseCertificate.toOrderwiseCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricCanonicalOrderwiseCertificate d ζ)
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1) :
    MetricOrderwiseCertificate d ζ :=
  { bunching := h_bunching
    orderData := certificate.orderData }

/-- Canonical orderwise contractions and predecessor derivative equations, together with
the strict real bunching inequalities through `d.nu`, give global `ContDiff ℝ d.nu`
regularity of the metric fixed graph. -/
theorem MetricCanonicalOrderwiseCertificate.contDiff
    [CompleteSpace X] [FiniteDimensional ℝ X]
    {d : MetricGraphTransformData X}
    {ζ : SmallLipschitzGraph X d.radius d.slope}
    (certificate : MetricCanonicalOrderwiseCertificate d ζ)
    (h_bunching : ∀ r : ℕ, 1 ≤ r → r ≤ d.nu →
      (metricGraphTransformRate d.lower d.linearRate d.epsilon d.slope : ℝ) *
        (d.lower : ℝ)⁻¹ ^ r < 1) :
    ContDiff ℝ d.nu (ζ : ℝ → X) := by
  exact certificate.toOrderwiseCertificate h_bunching |>.contDiff

end LocalInvariantGraph
