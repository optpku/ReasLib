/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MapWithInput
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance

/-!
# Translation kernels and convolution

The translation kernel of an s-finite measure assigns to `x` the law obtained by
adding `x` on the left. It is Markov for a probability measure. Applying the kernel
to an initial measure gives convolution, and translations of invariant measures
remain invariant.

The row at `x` of the `n`-step kernel is a translate of the corresponding law
starting at zero. On additive commutative groups, singleton masses can be read off
at the displacement `y - x`, so diagonal singleton masses are determined by the
return law at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 8, 14, 17 and 18.
-/

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The translation kernel of an s-finite measure `μ` sends `x` to the pushforward of
`μ` by `y ↦ x + y`, equivalently to the convolution `δ_x ∗ μ`. -/
@[expose] noncomputable def translate (μ : Measure E) [SFinite μ] : Kernel E E :=
  (Kernel.const E μ).mapWithInput (· + ·)

/-- At `x`, the translation kernel is the convolution of the Dirac mass at `x` with `μ`. -/
theorem translate_apply (μ : Measure E) [SFinite μ] (x : E) :
    translate μ x = Measure.dirac x ∗ μ := by
  rw [translate, mapWithInput_apply _ measurable_add, Kernel.const_apply]
  exact (Measure.dirac_conv x μ).symm

/-- For an s-finite measure on a measurable additive commutative group, the translation kernel
at `x` assigns to `{y}` the original measure's mass at the displacement `y - x`. -/
theorem translate_apply_singleton {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G]
    (μ : Measure G) [SFinite μ] (x y : G) :
    translate μ x {y} = μ {y - x} := by
  have htranslate : Measurable (fun z : G ↦ x + z) := measurable_const.add measurable_id
  have hpreimage : (fun z : G ↦ x + z) ⁻¹' ({y} : Set G) = {y - x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [eq_sub_iff_add_eq, add_comm z x]
  rw [translate_apply, Measure.dirac_conv, Measure.map_apply htranslate (measurableSet_singleton y),
    hpreimage]

/-- Applying the translation kernel of an s-finite measure `ν` to an s-finite measure `μ`
gives the convolution `μ ∗ ν`. -/
theorem translate_comp_measure (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    translate ν ∘ₘ μ = μ ∗ ν := by
  unfold translate mapWithInput
  change ((Kernel.id ×ₖ Kernel.const E ν).map (fun p : E × E ↦ p.1 + p.2)) ∘ₘ μ =
    (μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)
  rw [← Measure.map_comp μ (Kernel.id ×ₖ Kernel.const E ν) measurable_add,
    ← Measure.compProd_eq_comp_prod μ (Kernel.const E ν),
    Measure.compProd_const]

/-- Left translation of an s-finite measure invariant under the translation kernel of
an s-finite step measure preserves invariance under that kernel. -/
theorem Invariant.map_add_translate {μ ν : Measure E} [SFinite μ] [SFinite ν]
    (hμ : Invariant (translate ν) μ) (a : E) :
    Invariant (translate ν) (μ.map (fun x ↦ a + x)) := by
  have hconv : μ ∗ ν = μ := by
    rw [← translate_comp_measure]
    exact hμ.def
  change translate ν ∘ₘ (μ.map fun x ↦ a + x) = μ.map (fun x ↦ a + x)
  rw [← Measure.dirac_conv, translate_comp_measure, Measure.conv_assoc, hconv]

/-- Composing the constant kernel with s-finite value `μ` and the translation kernel of an
s-finite measure `ν` gives the constant kernel with value `μ ∗ ν`. -/
theorem translate_comp_const (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    translate ν ∘ₖ Kernel.const E μ = Kernel.const E (μ ∗ ν) := by
  rw [Kernel.comp_const, translate_comp_measure]

/-- Translating a probability measure yields a Markov kernel, since measurable pushforward
preserves probability. -/
instance isMarkovKernel_translate (μ : Measure E) [IsProbabilityMeasure μ] :
    IsMarkovKernel (translate μ) := by
  rw [translate, mapWithInput]
  exact Kernel.IsMarkovKernel.map _ measurable_add


omit [MeasurableAdd₂ E] in
private theorem translate_pow_isSFiniteKernel (μ : Measure E) [SFinite μ] (n : ℕ) :
    IsSFiniteKernel (translate μ ^ n) := by
  induction n with
  | zero =>
    change IsSFiniteKernel (Kernel.id : Kernel E E)
    infer_instance
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
    have htranslate : IsSFiniteKernel (translate μ) := by
      unfold translate
      infer_instance
    exact @IsSFiniteKernel.comp E E E _ _ _ (translate μ) htranslate (translate μ ^ n) ih

omit [MeasurableAdd₂ E] in
private theorem translate_pow_sFinite (μ : Measure E) [SFinite μ] (n : ℕ) (x : E) :
    SFinite ((translate μ ^ n) x) :=
  @IsSFiniteKernel.sfinite E E _ _ (translate μ ^ n) (translate_pow_isSFiniteKernel μ n) x

/-- The `n`-step row of a translation kernel at `x` is the convolution of the Dirac mass at
`x` with its `n`-step row at zero. -/
theorem translate_pow_apply_eq_dirac_conv_zero (μ : Measure E) [SFinite μ] (n : ℕ) (x : E) :
    (translate μ ^ n) x = Measure.dirac x ∗ (translate μ ^ n) 0 := by
  induction n generalizing x with
  | zero =>
    change Measure.dirac x = Measure.dirac x ∗ Measure.dirac (0 : E)
    simp
  | succ n ih =>
    have hstep (y : E) : (translate μ ^ (n + 1)) y = (translate μ ^ n) y ∗ μ := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
      exact @translate_comp_measure E _ _ _ ((translate μ ^ n) y) μ
        (translate_pow_sFinite μ n y) inferInstance
    rw [hstep x, hstep 0, ih x]
    exact @Measure.conv_assoc E _ _ _ _ _ _ (translate_pow_sFinite μ n 0) inferInstance

/-- The `n`-step origin law followed by one translation step is its convolution
with the step measure. -/
theorem translate_pow_succ_apply_zero (μ : Measure E) [SFinite μ] (n : ℕ) :
    (translate μ ^ (n + 1)) 0 = (translate μ ^ n) 0 ∗ μ := by
  rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
  exact @translate_comp_measure E _ _ _ ((translate μ ^ n) 0) μ
    (translate_pow_sFinite μ n 0) inferInstance

/-- The `n`-step translation kernel at `x` assigns to `{y}` the origin law's
mass at the displacement `y - x`. -/
theorem translate_pow_apply_singleton {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G]
    (μ : Measure G) [SFinite μ] (n : ℕ) (x y : G) :
    (translate μ ^ n) x {y} = (translate μ ^ n) 0 {y - x} := by
  rw [translate_pow_apply_eq_dirac_conv_zero μ n x]
  have hfinite := translate_pow_sFinite μ n (0 : G)
  rw [← @translate_apply G _ _ _ _ hfinite x]
  exact @translate_apply_singleton G _ _ _ _ ((translate μ ^ n) 0) hfinite x y

/-- On a measurable additive commutative group, every diagonal singleton mass of the
`n`-step translation kernel equals its diagonal mass at zero. -/
theorem translate_pow_apply_self_eq_zero {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G]
    (μ : Measure G) [SFinite μ] (n : ℕ) (x : G) :
    (translate μ ^ n) x {x} = (translate μ ^ n) 0 {0} := by
  rw [translate_pow_apply_eq_dirac_conv_zero μ n x]
  have hfinite := translate_pow_sFinite μ n (0 : G)
  rw [← @translate_apply G _ _ _ _ hfinite x]
  simpa only [sub_self] using
    (@translate_apply_singleton G _ _ _ _ ((translate μ ^ n) 0) hfinite x x)

end ProbabilityTheory.Kernel
