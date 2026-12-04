/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order
import ReasLib.Topology.Continuity

/-!
# Continuity in pseudometric spaces

The epsilon-delta definitions of continuity at a point, continuity everywhere, and
uniform continuity agree with the corresponding Mathlib predicates. Continuity can
also be characterized by openness of preimages of open sets.

A complex-valued function is continuous at a point exactly when its real and
imaginary parts are. A continuous real-valued function on a nonempty compact
pseudometric space attains its minimum and maximum.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 5.
-/

universe u v

variable {X : Type u} [PseudoMetricSpace X]
variable {Y : Type v} [PseudoMetricSpace Y]

public section

/-- Epsilon-delta continuity of a function at a point in pseudo-metric spaces. -/
def metricContinuousAt (f : X → Y) (c : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, dist x c < δ → dist (f x) (f c) < ε

/-- Epsilon-delta continuity at a point is equivalent to `ContinuousAt`. -/

theorem metricContinuousAt_iff_continuousAt (f : X → Y) (c : X) :
    metricContinuousAt (X := X) (Y := Y) f c ↔ ContinuousAt f c := by
  simpa [metricContinuousAt] using
    (Metric.continuousAt_iff (f := f) (a := c)).symm

/-- Global epsilon-delta continuity is a predicate on functions in pseudo-metric spaces. -/
def metricContinuous (f : X → Y) : Prop :=
  ∀ c : X, metricContinuousAt (X := X) (Y := Y) f c

/-- Global epsilon-delta continuity is equivalent to `Continuous`. -/

theorem metricContinuous_iff_continuous (f : X → Y) :
    metricContinuous (X := X) (Y := Y) f ↔ Continuous f := by
  constructor
  · intro h
    refine (continuous_iff_continuousAt).2 ?_
    intro c
    exact (metricContinuousAt_iff_continuousAt (f := f) (c := c)).1 (h c)
  · intro h c
    have hc : ContinuousAt f c := (continuous_iff_continuousAt).1 h c
    exact (metricContinuousAt_iff_continuousAt (f := f) (c := c)).2 hc

/-- Continuity of a complex-valued map is equivalent to continuity of its real
and imaginary coordinate functions. -/
theorem continuousAt_complex_iff_real_im {X : Type u} [PseudoMetricSpace X]
    {f : X → ℂ} {c : X} :
    ContinuousAt f c ↔
      ContinuousAt (fun x => Complex.re (f x)) c ∧
      ContinuousAt (fun x => Complex.im (f x)) c := by
  constructor
  · intro h
    constructor
    · -- compose with the continuous real part
      change ContinuousAt (Complex.re ∘ f) c
      exact Complex.continuous_re.continuousAt.comp (x := c) h
    · -- compose with the continuous imaginary part
      change ContinuousAt (Complex.im ∘ f) c
      exact Complex.continuous_im.continuousAt.comp (x := c) h
  · rintro ⟨hre, him⟩
    -- combine the real and imaginary parts into a product
    have hprod :
        ContinuousAt (fun x => (Complex.re (f x), Complex.im (f x))) c :=
      hre.prodMk him
    have :
        ContinuousAt
          (fun x =>
            Complex.equivRealProdCLM.symm (Complex.re (f x), Complex.im (f x))) c :=
      (Complex.equivRealProdCLM.symm.continuousAt.comp (x := c) hprod)
    simpa [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using this

/-- A continuous real-valued function on a nonempty compact pseudo-metric space
attains both its minimum and maximum. -/
theorem continuous_on_compact_real_extrema {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x_min x_max : X, ∀ x : X, f x_min ≤ f x ∧ f x ≤ f x_max := by
  classical
  have hcompact :
      IsCompact (f '' (Set.univ : Set X)) :=
    isCompact_univ.image hf
  have hnonempty : (f '' (Set.univ : Set X)).Nonempty := by
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    exact ⟨f x0, ⟨x0, trivial, rfl⟩⟩
  obtain ⟨ymax, hymax⟩ := hcompact.exists_isGreatest hnonempty
  obtain ⟨ymin, hymin⟩ := hcompact.exists_isLeast hnonempty
  rcases hymax.1 with ⟨x_max, -, rfl⟩
  rcases hymin.1 with ⟨x_min, -, rfl⟩
  refine ⟨x_min, x_max, ?_⟩
  intro x
  have hx : f x ∈ f '' (Set.univ : Set X) := ⟨x, trivial, rfl⟩
  constructor
  · exact hymin.2 hx
  · exact hymax.2 hx

/-- A function is continuous exactly when preimages of open sets are open. -/
theorem continuous_iff_preimage_open {f : X → Y} :
    Continuous f ↔ ∀ U : Set Y, IsOpen U → IsOpen (f ⁻¹' U) := by
  constructor
  · intro hf U hU
    exact hU.preimage hf
  · intro hU
    refine (continuous_iff_continuousAt).2 ?_
    intro c
    refine (continuousAt_iff_exists_open_subset_preimage (f := f) (c := c)).2 ?_
    intro U hUopen hfc
    refine ⟨f ⁻¹' U, hU U hUopen, ?_, subset_rfl⟩
    simpa using hfc

/-- Epsilon-delta uniform continuity of a function between pseudo-metric spaces. -/
def metricUniformContinuous (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃p q : X⦄, dist p q < δ → dist (f p) (f q) < ε

/-- Epsilon-delta uniform continuity is equivalent to `UniformContinuous`. -/

theorem metricUniformContinuous_iff_uniformContinuous (f : X → Y) :
    metricUniformContinuous (X := X) (Y := Y) f ↔ UniformContinuous f := by
  simpa [metricUniformContinuous] using
    (Metric.uniformContinuous_iff (f := f)).symm

end
