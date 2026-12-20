/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MeasurableLIntegral
public import ReasLib.Probability.Kernel.SubMarkov
public import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Products with rowwise finite kernels

The product of two rowwise finite kernels first samples the first coordinate,
then uses the base point and that coordinate to choose the second row. Its mass
on a measurable set is the integral of the section masses. The resulting rows
are σ-finite, and the construction preserves the sub-Markov and Markov properties.
For s-finite factors it agrees with the usual kernel composition product.

A finite base measure and a rowwise finite kernel likewise determine a unique
σ-finite joint measure with the prescribed rectangle formula. This measure can be
written as a bind of the base measure and the family of section measures, and its
nonnegative integral is the iterated row integral.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u v w

variable {Ω₀ : Type u} {Ω₁ : Type v} {Ω₂ : Type w}
variable [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The measurable-set content used to build the product measure
`transitionKernelProduct κ₁ κ₂ ω₀` on `Ω₁ × Ω₂` at a fixed base point `ω₀`. -/
private noncomputable def productContent
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂) (ω₀ : Ω₀)
    (s : Set (Ω₁ × Ω₂)) (_hs : MeasurableSet s) : ℝ≥0∞ :=
  ∫⁻ ω₁, κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' s) ∂κ₁ ω₀

-- Proof sketch: for the empty measurable set, every section `Prod.mk ω₁ ⁻¹' ∅` is empty, so the
-- inner kernel values vanish and the outer `lintegral` is zero.
/-- The content defining the product transition measure sends the empty set to `0`. -/
private theorem productContent_empty
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂) (ω₀ : Ω₀) :
    productContent κ₁ κ₂ ω₀ ∅ MeasurableSet.empty = 0 := by
  -- Proof comment: every fiber section of `∅` is empty, so the defining integrand vanishes.
  simp [productContent]

-- Proof sketch: apply monotone convergence to the disjoint measurable sections
-- `Prod.mk ω₁ ⁻¹' f i`, use countable additivity of each measure `κ₂ (ω₀, ω₁)`, and exchange the
-- resulting sum with the outer `lintegral`.
/-- The content defining the product transition measure is countably additive on pairwise disjoint
measurable unions. -/
private theorem productContent_iUnion
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂) (ω₀ : Ω₀)
    (hκ₂ : IsFiniteTransitionKernel κ₂)
    ⦃f : ℕ → Set (Ω₁ × Ω₂)⦄ (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    productContent κ₁ κ₂ ω₀ (⋃ i, f i) (MeasurableSet.iUnion hf) =
      ∑' i, productContent κ₁ κ₂ ω₀ (f i) (hf i) := by
  -- Proof comment: apply countable additivity on each finite row `Kernel.sectR κ₂ ω₀ ω₁`.
  have hmeas :
      ∀ i, Measurable fun ω₁ ↦ κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' f i) := by
    intro i
    simpa using
      (Kernel.measurable_kernel_prodMk_left_of_finite
        (κ := Kernel.sectR κ₂ ω₀) (t := f i) (ht := hf i)
        (hκs := fun ω₁ ↦ hκ₂ (ω₀, ω₁)))
  have hsum :
      ∀ ω₁, κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' ⋃ i, f i) =
        ∑' i, κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' f i) := by
    intro ω₁
    have hpreDisj :
        Pairwise fun i j ↦ Disjoint (Prod.mk ω₁ ⁻¹' f i) (Prod.mk ω₁ ⁻¹' f j) := by
      intro i j hij
      exact (hd hij).preimage (Prod.mk ω₁)
    have hpreMeas : ∀ i, MeasurableSet (Prod.mk ω₁ ⁻¹' f i) := by
      intro i
      exact measurable_prodMk_left (hf i)
    rw [Set.preimage_iUnion, measure_iUnion hpreDisj hpreMeas]
  -- Proof comment: after the rowwise measure identity, exchange `tsum` with the outer integral.
  simp_rw [productContent, hsum]
  rw [lintegral_tsum fun i ↦ (hmeas i).aemeasurable]

/-- The measure on `Ω₁ × Ω₂` obtained by integrating the fibers of `κ₂` against the row measure
`κ₁ ω₀`. -/
private noncomputable def productMeasure
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₂ : IsFiniteTransitionKernel κ₂) (ω₀ : Ω₀) : Measure (Ω₁ × Ω₂) :=
  Measure.ofMeasurable
    (productContent κ₁ κ₂ ω₀)
    (productContent_empty κ₁ κ₂ ω₀)
    (productContent_iUnion κ₁ κ₂ ω₀ hκ₂)

-- Proof sketch: unfold `productMeasure` and apply
-- `Measure.ofMeasurable_apply` to recover the defining iterated integral on measurable sets.
/-- On measurable subsets, the product row measure integrates section masses against the first
kernel's row measure. -/
private theorem productMeasure_apply
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₂ : IsFiniteTransitionKernel κ₂) (ω₀ : Ω₀)
    {s : Set (Ω₁ × Ω₂)} (hs : MeasurableSet s) :
    productMeasure κ₁ κ₂ hκ₂ ω₀ s =
      ∫⁻ ω₁, κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' s) ∂κ₁ ω₀ := by
  -- Proof comment: `Measure.ofMeasurable_apply` recovers the defining content on measurable sets.
  rw [productMeasure, Measure.ofMeasurable_apply s hs, productContent]

-- For each measurable set, the section masses are jointly measurable. Integrating them against
-- the rowwise finite first kernel gives measurable dependence on the base point.
/-- The family of product measures depends measurably on the base point `ω₀`. -/
private theorem measurable_productMeasure
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₁ : IsFiniteTransitionKernel κ₁) (hκ₂ : IsFiniteTransitionKernel κ₂) :
    Measurable (productMeasure κ₁ κ₂ hκ₂) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let t : Set ((Ω₀ × Ω₁) × Ω₂) := {q | (q.1.2, q.2) ∈ s}
  have ht : MeasurableSet t := by
    dsimp [t]
    exact (measurable_fst.snd.prodMk measurable_snd) hs
  have hsection :
      Measurable fun p : Ω₀ × Ω₁ ↦ κ₂ p (Prod.mk p ⁻¹' t) := by
    exact Kernel.measurable_kernel_prodMk_left_of_finite
      (κ := κ₂) ht (fun p ↦ hκ₂ p)
  have hsection' :
      Measurable fun p : Ω₀ × Ω₁ ↦ κ₂ p (Prod.mk p.2 ⁻¹' s) := by
    exact hsection
  have happly :
      (fun b ↦ (productMeasure κ₁ κ₂ hκ₂ b) s) =
        fun b ↦ ∫⁻ ω₁, κ₂ (b, ω₁) (Prod.mk ω₁ ⁻¹' s) ∂κ₁ b := by
    funext b
    exact productMeasure_apply κ₁ κ₂ hκ₂ b hs
  rw [happly]
  exact Kernel.measurable_lintegral_prod_right_of_rowwise_finite κ₁ hκ₁ hsection'

/-- The product of `κ₁ : Kernel Ω₀ Ω₁` and `κ₂ : Kernel (Ω₀ × Ω₁) Ω₂` obtained by
integrating section masses of `κ₂` against each row of `κ₁`. It is zero if either factor
fails to be rowwise finite. -/
noncomputable def transitionKernelProduct
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂) : Kernel Ω₀ (Ω₁ × Ω₂) :=
  @dite (Kernel Ω₀ (Ω₁ × Ω₂)) (IsFiniteTransitionKernel κ₁ ∧ IsFiniteTransitionKernel κ₂)
    (Classical.propDecidable _)
    (fun h ↦ ⟨productMeasure κ₁ κ₂ h.2, measurable_productMeasure κ₁ κ₂ h.1 h.2⟩)
    (fun _ ↦ 0)

/-- The product kernel is zero when the two factors are not both rowwise finite. -/
theorem transitionKernelProduct_of_not_rowwise_finite
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (h : ¬ (IsFiniteTransitionKernel κ₁ ∧ IsFiniteTransitionKernel κ₂)) :
    transitionKernelProduct κ₁ κ₂ = 0 := by
  simp [transitionKernelProduct, h]

-- Proof sketch: this is the corresponding measurable-set formula for the kernel obtained by
-- packaging `productMeasure` into a `Kernel`.
/-- For two rowwise finite factors, the product kernel evaluates a measurable set by integrating
its section masses under `κ₂` against the row measure of `κ₁`. -/
theorem transitionKernelProduct_apply
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₁ : IsFiniteTransitionKernel κ₁) (hκ₂ : IsFiniteTransitionKernel κ₂) (ω₀ : Ω₀)
    {s : Set (Ω₁ × Ω₂)} (hs : MeasurableSet s) :
    transitionKernelProduct κ₁ κ₂ ω₀ s =
      ∫⁻ ω₁, κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' s) ∂κ₁ ω₀ := by
  -- Proof comment: under the finite-row hypotheses, `transitionKernelProduct` is the
  -- `productMeasure` branch of its defining `if`.
  simp [transitionKernelProduct, hκ₁, hκ₂, productMeasure_apply, hs]

-- Proof sketch: `Kernel.prodMkLeft Ω₀ κ` has fiber `(ω₀, ω₁) ↦ κ ω₁`, so rowwise finiteness is
-- inherited immediately from the corresponding fiber of `κ`.
/-- Viewing a kernel `κ : Ω₁ → Ω₂` as a kernel on `Ω₀ × Ω₁` independent of `Ω₀` preserves rowwise
finiteness. -/
private theorem isFiniteTransitionKernel_prodMkLeft
    (κ : Kernel Ω₁ Ω₂) (hκ : IsFiniteTransitionKernel κ) :
    IsFiniteTransitionKernel (Kernel.prodMkLeft Ω₀ κ) := by
  intro ω
  simpa [Kernel.prodMkLeft_apply] using hκ ω.2

/-- If both factors are rowwise finite and s-finite, the product kernel agrees with the
composition-product `κ₁ ⊗ₖ κ₂`. -/
theorem transitionKernelProduct_eq_compProd
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    (hκ₁ : IsFiniteTransitionKernel κ₁) (hκ₂ : IsFiniteTransitionKernel κ₂) :
    transitionKernelProduct κ₁ κ₂ = κ₁ ⊗ₖ κ₂ := by
  ext ω₀ s hs
  -- Proof comment: both kernels have the same measurable-set evaluation formula.
  rw [transitionKernelProduct_apply κ₁ κ₂ hκ₁ hκ₂ ω₀ hs, Kernel.compProd_apply hs]

/-- Each truncation slice `{ω₁ | κ₂ (ω₀, ω₁) Set.univ < n + 1} ×ˢ Set.univ` has finite
product-kernel mass when both factors are rowwise finite. -/
private theorem transitionKernelProduct_coverSlice_lt_top
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₁ : IsFiniteTransitionKernel κ₁) (hκ₂ : IsFiniteTransitionKernel κ₂)
    (ω₀ : Ω₀) (n : ℕ) :
    transitionKernelProduct κ₁ κ₂ ω₀
      ({ω₁ | κ₂ (ω₀, ω₁) Set.univ < n + 1} ×ˢ Set.univ) < ∞ := by
  let B : Set Ω₁ := {ω₁ | κ₂ (ω₀, ω₁) Set.univ < n + 1}
  have hBMeas : MeasurableSet B := by
    refine measurableSet_lt ?_ measurable_const
    simpa [B] using Kernel.measurable_coe (Kernel.sectR κ₂ ω₀) MeasurableSet.univ
  have hpointwise :
      ∀ ω₁,
        κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' (B ×ˢ Set.univ)) ≤
          B.indicator (fun _ ↦ (n + 1 : ℝ≥0∞)) ω₁ := by
    intro ω₁
    by_cases hω₁ : ω₁ ∈ B
    · rw [Set.mk_preimage_prod_right hω₁, Set.indicator_of_mem hω₁]
      exact le_of_lt hω₁
    · rw [Set.mk_preimage_prod_right_eq_empty hω₁, measure_empty, Set.indicator_of_notMem hω₁]
  have hBFinite : κ₁ ω₀ B < ∞ := by
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ B)) (hκ₁ ω₀).measure_univ_lt_top
  have hbound :
      transitionKernelProduct κ₁ κ₂ ω₀ (B ×ˢ Set.univ) ≤ (n + 1 : ℝ≥0∞) * κ₁ ω₀ B := by
    rw [transitionKernelProduct_apply κ₁ κ₂ hκ₁ hκ₂ ω₀ (hBMeas.prod MeasurableSet.univ)]
    calc
      ∫⁻ ω₁, κ₂ (ω₀, ω₁) (Prod.mk ω₁ ⁻¹' (B ×ˢ Set.univ)) ∂κ₁ ω₀
          ≤ ∫⁻ ω₁, B.indicator (fun _ ↦ (n + 1 : ℝ≥0∞)) ω₁ ∂κ₁ ω₀ := by
            exact lintegral_mono fun ω₁ ↦ hpointwise ω₁
      _ = (n + 1 : ℝ≥0∞) * κ₁ ω₀ B := by
        simpa using
          (lintegral_indicator_const_comp (μ := κ₁ ω₀) measurable_id hBMeas
            (n + 1 : ℝ≥0∞))
  -- Proof comment: the truncation bound reduces the mass to a finite constant multiple.
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top (by simp) hBFinite)

-- At each base point, the finite rows of the second factor give a countable cover by truncation
-- slices of finite product measure.
/-- The product of rowwise finite kernels `κ₁ : Kernel Ω₀ Ω₁` and `κ₂ : Kernel (Ω₀ × Ω₁) Ω₂`
is a rowwise σ-finite kernel from `Ω₀` to `Ω₁ × Ω₂`. -/
theorem transitionKernelProduct_isSigmaFiniteTransitionKernel
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₁ : IsFiniteTransitionKernel κ₁) (hκ₂ : IsFiniteTransitionKernel κ₂) :
    IsSigmaFiniteTransitionKernel (transitionKernelProduct κ₁ κ₂) := by
  intro ω₀
  let cover : Set (Set (Ω₁ × Ω₂)) := Set.range fun n : ℕ =>
    {ω₁ | κ₂ (ω₀, ω₁) Set.univ < n + 1} ×ˢ Set.univ
  have hcount : cover.Countable := Set.countable_range _
  have hfinite :
      ∀ s ∈ cover, transitionKernelProduct κ₁ κ₂ ω₀ s < ∞ := by
    intro s hs
    rcases hs with ⟨n, rfl⟩
    exact transitionKernelProduct_coverSlice_lt_top κ₁ κ₂ hκ₁ hκ₂ ω₀ n
  have hcover : ⋃₀ cover = Set.univ := by
    ext p
    constructor
    · intro _
      simp
    · intro _
      have hpFinite : κ₂ (ω₀, p.1) Set.univ < ∞ := (hκ₂ (ω₀, p.1)).measure_univ_lt_top
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hpFinite.ne
      refine Set.mem_sUnion.2 ?_
      refine ⟨{ω₁ | κ₂ (ω₀, ω₁) Set.univ < n + 1} ×ˢ Set.univ, ⟨n, rfl⟩, ?_⟩
      exact ⟨lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n), by simp⟩
  exact Measure.sigmaFinite_of_countable hcount hfinite hcover

-- Proof sketch: evaluate the product kernel on `univ`; the inner total masses are at most `1`
-- almost everywhere, so the iterated integral is bounded by the total mass of `κ₁`, which is also
-- at most `1`.
/-- The product of two sub-Markov kernels is sub-Markov. -/
theorem transitionKernelProduct_isSubMarkovKernel
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    (hκ₁ : IsSubMarkovKernel κ₁) (hκ₂ : IsSubMarkovKernel κ₂) :
    IsSubMarkovKernel (transitionKernelProduct κ₁ κ₂) := by
  intro ω₀
  rw [transitionKernelProduct_apply κ₁ κ₂ hκ₁.isFiniteTransitionKernel
    hκ₂.isFiniteTransitionKernel ω₀ MeasurableSet.univ]
  simp only [Set.preimage_univ]
  calc
    (∫⁻ ω₁, κ₂ (ω₀, ω₁) Set.univ ∂κ₁ ω₀) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂κ₁ ω₀ :=
      lintegral_mono fun ω₁ ↦ hκ₂.measure_univ_le_one (ω₀, ω₁)
    _ = κ₁ ω₀ Set.univ := lintegral_one
    _ ≤ 1 := hκ₁.measure_univ_le_one ω₀

/-- The product of two Markov kernels is Markov. -/
instance transitionKernelProduct_isMarkovKernel
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel (Ω₀ × Ω₁) Ω₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (transitionKernelProduct κ₁ κ₂) := by
  let hκ₁Finite : IsFiniteTransitionKernel κ₁ :=
    (isSubMarkovKernel_of_isMarkovKernel κ₁).isFiniteTransitionKernel
  let hκ₂Finite : IsFiniteTransitionKernel κ₂ :=
    (isSubMarkovKernel_of_isMarkovKernel κ₂).isFiniteTransitionKernel
  simpa [transitionKernelProduct_eq_compProd κ₁ κ₂ hκ₁Finite hκ₂Finite] using
    (inferInstance : IsMarkovKernel (κ₁ ⊗ₖ κ₂))

-- Proof sketch: specialize `transitionKernelProduct_apply` to `Kernel.prodMkLeft Ω₀ κ₂`, then use
-- `Kernel.sectR_prodMkLeft` or the defining formula of `prodMkLeft` to remove the dummy `Ω₀`
-- coordinate from the inner kernel.
/-- For rowwise finite factors, lifting the second factor along the second projection gives a
product whose measurable-set formula uses section masses of the unlifted kernel `κ₂`. -/
theorem transitionKernelProduct_prodMkLeft_apply
    (κ₁ : Kernel Ω₀ Ω₁) (κ₂ : Kernel Ω₁ Ω₂)
    (hκ₁ : IsFiniteTransitionKernel κ₁) (hκ₂ : IsFiniteTransitionKernel κ₂) (ω₀ : Ω₀)
    {s : Set (Ω₁ × Ω₂)} (hs : MeasurableSet s) :
    transitionKernelProduct κ₁ (Kernel.prodMkLeft Ω₀ κ₂) ω₀ s =
      ∫⁻ ω₁, κ₂ ω₁ (Prod.mk ω₁ ⁻¹' s) ∂κ₁ ω₀ := by
  -- Proof comment: `Kernel.prodMkLeft` makes the inner kernel independent of `Ω₀`.
  simpa [Kernel.prodMkLeft_apply'] using
    transitionKernelProduct_apply κ₁ (Kernel.prodMkLeft Ω₀ κ₂) hκ₁
      (isFiniteTransitionKernel_prodMkLeft (Ω₀ := Ω₀) κ₂ hκ₂) ω₀ hs

namespace Kernel

/-- The measure obtained by pushing the kernel row `κ ω₁` forward along
`ω₂ ↦ (ω₁, ω₂)` into the product space. -/
@[expose] noncomputable def sectionPairMeasure
    (κ : Kernel Ω₁ Ω₂) (ω₁ : Ω₁) : Measure (Ω₁ × Ω₂) :=
  (κ ω₁).map (Prod.mk ω₁)

/-- The family of row measures pushed forward into the product space is measurable
when each kernel row is finite. -/
theorem measurable_sectionPairMeasure
    (κ : Kernel Ω₁ Ω₂) (hκ : IsFiniteTransitionKernel κ) :
    Measurable (sectionPairMeasure κ) := by
  -- Evaluating the pushforward on a measurable set gives the mass of its section.
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [sectionPairMeasure, Measure.map_apply measurable_prodMk_left hs]
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs hκ

end Kernel

end ProbabilityTheory

namespace MeasureTheory.Measure

open ProbabilityTheory

variable {Ω₁ : Type v} {Ω₂ : Type w}
variable [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Any measure satisfying the rectangle formula is finite on the
truncation rectangles `{ω₁ | κ ω₁ Set.univ < n + 1} ×ˢ Set.univ`. -/
private theorem rectangleFormula_coverSlice_ltTop
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)
    {ν : Measure (Ω₁ × Ω₂)}
    (hrect : ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
      MeasurableSet A₁ → MeasurableSet A₂ →
        ν (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ)
    (n : ℕ) :
    ν ({ω₁ | κ ω₁ Set.univ < n + 1} ×ˢ (Set.univ : Set Ω₂)) < ∞ := by
  let B : Set Ω₁ := {ω₁ | κ ω₁ Set.univ < n + 1}
  have hBMeas : MeasurableSet B := by
    -- Proof comment: the truncation slice is measurable because `ω₁ ↦ κ ω₁ univ` is measurable.
    refine measurableSet_lt ?_ measurable_const
    simpa [B] using Kernel.measurable_coe κ MeasurableSet.univ
  have hpointwise :
      ∀ ω₁,
        B.indicator (fun ω₁ ↦ κ ω₁ Set.univ) ω₁ ≤
          B.indicator (fun _ ↦ (n + 1 : ℝ≥0∞)) ω₁ := by
    intro ω₁
    by_cases hω₁ : ω₁ ∈ B
    · simp only [Set.indicator_of_mem hω₁]
      exact le_of_lt hω₁
    · simp only [Set.indicator_of_notMem hω₁, le_refl]
  have hbound :
      ν (B ×ˢ Set.univ) ≤ (n + 1 : ℝ≥0∞) * μ B := by
    rw [hrect B Set.univ hBMeas MeasurableSet.univ, ← lintegral_indicator hBMeas]
    calc
      ∫⁻ ω₁, B.indicator (fun ω₁ ↦ κ ω₁ Set.univ) ω₁ ∂μ
          ≤ ∫⁻ ω₁, B.indicator (fun _ ↦ (n + 1 : ℝ≥0∞)) ω₁ ∂μ := by
            exact lintegral_mono fun ω₁ ↦ hpointwise ω₁
      _ = (n + 1 : ℝ≥0∞) * μ B := by
        simpa using
          (lintegral_indicator_const_comp (μ := μ) measurable_id hBMeas
            (n + 1 : ℝ≥0∞))
  -- Proof comment: the rectangle mass is bounded by a finite constant multiple of the finite
  -- measure `μ B`.
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top (by simp) (measure_lt_top μ B))

/-- The truncation rectangles
`{ω₁ | κ ω₁ Set.univ < n + 1} ×ˢ Set.univ` form a countable cover of `Ω₁ × Ω₂`. -/
private theorem transitionKernelRectangleCover_spanning
    (κ : Kernel Ω₁ Ω₂) (hκ : IsFiniteTransitionKernel κ) :
    (⋃ n : ℕ, ({ω₁ | κ ω₁ Set.univ < n + 1} ×ˢ (Set.univ : Set Ω₂))) = Set.univ := by
  ext p
  constructor
  · intro _
    simp
  · intro _
    have hpFinite : κ p.1 Set.univ < ∞ := (hκ p.1).measure_univ_lt_top
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hpFinite.ne
    -- Proof comment: every row mass is finite, so it lands below some integer truncation level.
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    exact ⟨lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n), by simp⟩

/-- For a finite measure and a rowwise finite kernel, the rectangle formula uniquely
determines the product measure. -/
private theorem eq_of_agree_on_product_rectangles
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)
    (hκ : IsFiniteTransitionKernel κ) {ν₁ ν₂ : Measure (Ω₁ × Ω₂)}
    (h₁ : ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
      MeasurableSet A₁ → MeasurableSet A₂ →
        ν₁ (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ)
    (h₂ : ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
      MeasurableSet A₁ → MeasurableSet A₂ →
        ν₂ (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ) :
    ν₁ = ν₂ := by
  let C : Set (Set (Ω₁ × Ω₂)) :=
    Set.image2 (· ×ˢ ·) {A₁ : Set Ω₁ | MeasurableSet A₁} {A₂ : Set Ω₂ | MeasurableSet A₂}
  let B : ℕ → Set (Ω₁ × Ω₂) :=
    fun n ↦ {ω₁ | κ ω₁ Set.univ < n + 1} ×ˢ (Set.univ : Set Ω₂)
  have hB_mem : ∀ n, B n ∈ C := by
    intro n
    have hSliceMeas : MeasurableSet {ω₁ | κ ω₁ Set.univ < n + 1} := by
      -- Proof comment: the generating cover uses measurable truncation slices.
      refine measurableSet_lt ?_ measurable_const
      exact Kernel.measurable_coe κ MeasurableSet.univ
    exact ⟨_, hSliceMeas, _, MeasurableSet.univ, rfl⟩
  have hB_finite : ∀ n, ν₁ (B n) < ∞ := by
    -- Proof comment: each covering rectangle has finite mass by the truncation estimate.
    intro n
    simpa [B] using rectangleFormula_coverSlice_ltTop μ κ h₁ n
  have hB_spanning : ⋃ n, B n = Set.univ := by
    -- Proof comment: the rowwise finiteness cover from `κ` spans the whole product space.
    simpa [B] using transitionKernelRectangleCover_spanning κ hκ
  let hfiniteRectangles : ν₁.FiniteSpanningSetsIn C := .mk B hB_mem hB_finite hB_spanning
  -- Proof comment: equality on the generating π-system of rectangles extends to all measurable
  -- sets once one measure has a finite spanning family inside that generator.
  exact hfiniteRectangles.ext generateFrom_prod.symm isPiSystem_prod <| by
    rintro s ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    rw [h₁ A₁ A₂ hA₁ hA₂, h₂ A₁ A₂ hA₁ hA₂]

/-- A finite measure `μ` and a rowwise finite kernel `κ` determine a unique
σ-finite measure on the product space whose value on measurable rectangles is
`∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ`. -/
theorem existsUnique_sigmaFinite_compProd_of_rowwiseFinite
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂) (hκ : IsFiniteTransitionKernel κ) :
    ∃! ν : Measure (Ω₁ × Ω₂),
      SigmaFinite ν ∧
        ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
          MeasurableSet A₁ → MeasurableSet A₂ →
            ν (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ := by
  let κμ : Kernel Unit Ω₁ := Kernel.const Unit μ
  let κ' : Kernel (Unit × Ω₁) Ω₂ := Kernel.prodMkLeft Unit κ
  let ν : Measure (Ω₁ × Ω₂) := transitionKernelProduct κμ κ' ()
  have hconst : IsFiniteTransitionKernel κμ := by
    -- Proof comment: the constant kernel is finite because `μ` is a finite measure.
    simpa [κμ] using
      (isFiniteTransitionKernel_of_isFiniteKernel (Kernel.const Unit μ) :
        IsFiniteTransitionKernel (Kernel.const Unit μ))
  have hprodMkLeft : IsFiniteTransitionKernel κ' := by
    -- Proof comment: `κ'` is just `κ` with a dummy `Unit` coordinate added to the source.
    simpa [κ'] using ProbabilityTheory.isFiniteTransitionKernel_prodMkLeft (Ω₀ := Unit) κ hκ
  have hν_sigma : SigmaFinite ν := by
    -- Proof comment: The specialized product kernel is rowwise σ-finite.
    simpa [ν, κμ, κ'] using
      transitionKernelProduct_isSigmaFiniteTransitionKernel κμ κ' hconst hprodMkLeft ()
  have hν_rect :
      ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
        MeasurableSet A₁ → MeasurableSet A₂ →
          ν (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ := by
    intro A₁ A₂ hA₁ hA₂
    -- Proof comment: on rectangles, the specialized product kernel reduces to the textbook
    -- iterated-integral formula.
    simp only [ν, κ']
    rw [transitionKernelProduct_prodMkLeft_apply κμ κ hconst hκ () (hA₁.prod hA₂)]
    rw [Kernel.const_apply]
    rw [← lintegral_indicator hA₁]
    refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
    intro ω₁
    by_cases hω₁ : ω₁ ∈ A₁
    · simp [hω₁]
    · simp [hω₁]
  refine ⟨ν, ?_, ?_⟩
  · exact ⟨hν_sigma, hν_rect⟩
  · intro ν' hν'
    rcases hν' with ⟨_, hν'_rect⟩
    -- Proof comment: the competitor's sigma-finiteness is redundant because the rectangle formula
    -- already forces the same finite spanning cover used in the uniqueness argument.
    exact (eq_of_agree_on_product_rectangles μ κ hκ hν_rect hν'_rect).symm

/-- The product measure associated to a finite measure `μ` and a rowwise finite kernel `κ`,
chosen as the unique σ-finite measure with the restricted lower-integral formula on rectangles. -/
@[expose] noncomputable def rowwiseFiniteCompProd
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)
    (hκ : IsFiniteTransitionKernel κ) : Measure (Ω₁ × Ω₂) :=
  Classical.choose <|
    existsUnique_sigmaFinite_compProd_of_rowwiseFinite μ κ hκ

/-- The chosen product of a finite measure and a rowwise finite kernel is σ-finite and has
the restricted lower-integral formula on measurable rectangles. -/
private theorem rowwiseFiniteCompProd_spec
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)
    (hκ : IsFiniteTransitionKernel κ) :
    SigmaFinite (rowwiseFiniteCompProd μ κ hκ) ∧
      ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
        MeasurableSet A₁ → MeasurableSet A₂ →
          rowwiseFiniteCompProd μ κ hκ (A₁ ×ˢ A₂) =
            ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ :=
  (Classical.choose_spec <|
    existsUnique_sigmaFinite_compProd_of_rowwiseFinite μ κ hκ).1

/-- The product measure of a finite measure and a rowwise finite kernel is σ-finite. -/
instance sigmaFinite_rowwiseFiniteCompProd
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)
    (hκ : IsFiniteTransitionKernel κ) :
    SigmaFinite (rowwiseFiniteCompProd μ κ hκ) :=
  (rowwiseFiniteCompProd_spec μ κ hκ).1

/-- The product of a finite measure and a rowwise finite kernel evaluates a measurable
rectangle by integrating the second-factor mass against the base measure restricted to the first factor. -/
theorem rowwiseFiniteCompProd_apply_prod
    (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)
    (hκ : IsFiniteTransitionKernel κ)
    (A₁ : Set Ω₁) (A₂ : Set Ω₂)
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    rowwiseFiniteCompProd μ κ hκ (A₁ ×ˢ A₂) =
      ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ :=
  (rowwiseFiniteCompProd_spec μ κ hκ).2 A₁ A₂ hA₁ hA₂

variable (μ : Measure Ω₁) [IsFiniteMeasure μ] (κ : Kernel Ω₁ Ω₂)

/-- The joint measure of a finite measure and a rowwise finite kernel equals the row at
`()` of the product of the constant kernel for `μ` and the lift of `κ` to `Unit × Ω₁`. -/
theorem rowwiseFiniteCompProd_eq_transitionKernelProduct
    (hκ : IsFiniteTransitionKernel κ) :
    rowwiseFiniteCompProd μ κ hκ =
      transitionKernelProduct (Kernel.const Unit μ) (Kernel.prodMkLeft Unit κ) () := by
  let ν : Measure (Ω₁ × Ω₂) :=
    transitionKernelProduct (Kernel.const Unit μ) (Kernel.prodMkLeft Unit κ) ()
  have hconst : IsFiniteTransitionKernel (Kernel.const Unit μ) :=
    isFiniteTransitionKernel_of_isFiniteKernel (Kernel.const Unit μ)
  have hprodMkLeft : IsFiniteTransitionKernel (Kernel.prodMkLeft Unit κ) :=
    ProbabilityTheory.isFiniteTransitionKernel_prodMkLeft (Ω₀ := Unit) κ hκ
  have hν :
      SigmaFinite ν ∧
        ∀ A₁ : Set Ω₁, ∀ A₂ : Set Ω₂,
          MeasurableSet A₁ → MeasurableSet A₂ →
            ν (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, κ ω₁ A₂ ∂μ := by
    refine ⟨?_, ?_⟩
    · exact transitionKernelProduct_isSigmaFiniteTransitionKernel
        (Kernel.const Unit μ) (Kernel.prodMkLeft Unit κ) hconst hprodMkLeft ()
    · intro A₁ A₂ hA₁ hA₂
      -- On rectangles the section formula reduces to the restricted lower integral.
      rw [transitionKernelProduct_prodMkLeft_apply
        (Kernel.const Unit μ) κ hconst hκ () (hA₁.prod hA₂)]
      rw [Kernel.const_apply, ← lintegral_indicator hA₁]
      refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
      intro ω₁
      by_cases hω₁ : ω₁ ∈ A₁ <;> simp [hω₁]
  -- Sigma-finiteness and the rectangle formula identify the joint measure uniquely.
  simpa only [rowwiseFiniteCompProd, ν] using
    ((Classical.choose_spec (existsUnique_sigmaFinite_compProd_of_rowwiseFinite μ κ hκ)).2
      ν hν).symm

/-- The product kernel built from a finite base measure and a rowwise finite kernel, evaluated
at `()`, is the bind of the base measure with the family of pushed-forward row measures. -/
theorem transitionKernelProduct_const_eq_bind
    (hκ : IsFiniteTransitionKernel κ) :
    transitionKernelProduct (Kernel.const Unit μ) (Kernel.prodMkLeft Unit κ) () =
      μ.bind (Kernel.sectionPairMeasure κ) := by
  have hconst : IsFiniteTransitionKernel (Kernel.const Unit μ) :=
    isFiniteTransitionKernel_of_isFiniteKernel (Kernel.const Unit μ)
  ext s hs
  -- Both measures evaluate a measurable set by the same section integral.
  rw [transitionKernelProduct_prodMkLeft_apply (Kernel.const Unit μ) κ hconst hκ () hs,
    Measure.bind_apply hs (κ.measurable_sectionPairMeasure hκ).aemeasurable]
  simp only [Kernel.sectionPairMeasure, Kernel.const_apply, Measure.map_apply measurable_prodMk_left hs]

/-- The joint measure of a finite measure and a rowwise finite kernel is the bind of the base
measure with the family of pushed-forward row measures. -/
theorem rowwiseFiniteCompProd_eq_bind
    (hκ : IsFiniteTransitionKernel κ) :
    rowwiseFiniteCompProd μ κ hκ = μ.bind (Kernel.sectionPairMeasure κ) := by
  rw [rowwiseFiniteCompProd_eq_transitionKernelProduct μ κ hκ]
  exact transitionKernelProduct_const_eq_bind μ κ hκ

/-- For a finite base measure and a rowwise finite kernel, the lower integral of a measurable
`ENNReal`-valued function against the joint measure is the iterated lower integral, first
against each kernel row and then against the base measure. -/
theorem lintegral_rowwiseFiniteCompProd
    (hκ : IsFiniteTransitionKernel κ) {f : Ω₁ × Ω₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂rowwiseFiniteCompProd μ κ hκ =
      ∫⁻ ω₁, ∫⁻ ω₂, f (ω₁, ω₂) ∂κ ω₁ ∂μ := by
  -- Integrate over the bind, then transport the inner integral along the section map.
  rw [rowwiseFiniteCompProd_eq_bind μ κ hκ,
    Measure.lintegral_bind (κ.measurable_sectionPairMeasure hκ).aemeasurable hf.aemeasurable]
  refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
  intro ω₁
  simpa only [Kernel.sectionPairMeasure, Function.comp_apply] using
    (lintegral_map (μ := κ ω₁) hf measurable_prodMk_left)

end MeasureTheory.Measure
