/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Bounded variation of products and variation of step functions

Pairing two functions of bounded variation on the same ordered set gives a
function of bounded variation for the product extended metric. Its variation
is bounded by the sum of the component variations. For a continuous function
of locally bounded variation, signed variation from a fixed point is
continuous on the set.

For a real step function that changes value just after a cut `c`, the
extended variation on `[a, b]` with `a ≤ c < b` is the absolute size of the
jump. The signed variation from `a` to `b` has the same value.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Set Filter
open scoped Topology

/-- Two functions of bounded variation on the same set give a pair-valued function of bounded
variation for the product extended metric. -/
theorem BoundedVariationOn.prod {α E F : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {f : α → E} {g : α → F} {s : Set α}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ (f x, g x)) s := by
  rw [BoundedVariationOn] at hf hg ⊢
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) ?_
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1)), g (u (i + 1))) (f (u i), g (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Prod.edist_eq]
          exact max_le_iff.mpr ⟨le_add_of_nonneg_right bot_le, le_add_of_nonneg_left bot_le⟩
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) :=
          Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
          add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-- For a continuous function of locally bounded variation on a set in a linear order, its signed
variation from a fixed point of that set is continuous on the set. -/
theorem LocallyBoundedVariationOn.continuousOn_variationOnFromTo {α E : Type*}
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [PseudoMetricSpace E]
    {f : α → E} {s : Set α} {a : α} (hf : LocallyBoundedVariationOn f s)
    (hcont : ContinuousOn f s) (ha : a ∈ s) : ContinuousOn (variationOnFromTo f s a) s := by
  intro b hb
  rw [continuousWithinAt_iff_continuous_left'_right']
  have hleft : ContinuousWithinAt f (s ∩ Iio b) b := (hcont b hb).mono inter_subset_left
  have hright : ContinuousWithinAt f (s ∩ Ioi b) b := (hcont b hb).mono inter_subset_left
  constructor
  · simpa only [ContinuousWithinAt, dist_self, sub_zero] using
      variationOnFromTo.tendsto_left ha hb hf hleft
  · simpa only [ContinuousWithinAt, dist_self, add_zero] using
      variationOnFromTo.tendsto_right ha hb hf hright

/-- A real step that takes value `f0` up to and including the cut `c` and value
`f1` thereafter has extended variation equal to the absolute jump on `[a, b]`
when `a ≤ c < b`. -/
theorem eVariationOn.ite_le_const_Icc {a c b : ℝ} (hac : a ≤ c) (hcb : c < b)
    (f0 f1 : ℝ) :
    eVariationOn (fun x : ℝ ↦ if x ≤ c then f0 else f1) (Icc a b) =
      ENNReal.ofReal |f1 - f0| := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ c then f0 else f1
  change eVariationOn f (Icc a b) = _
  have hsplit : eVariationOn f (Icc a c) + eVariationOn f (Icc c b) =
      eVariationOn f (Icc a b) := by
    simpa only [univ_inter] using
      (eVariationOn.Icc_add_Icc f (s := univ) hac hcb.le (mem_univ c))
  have hleft : eVariationOn f (Icc a c) = 0 := by
    calc
      eVariationOn f (Icc a c) = eVariationOn (fun _ : ℝ ↦ f0) (Icc a c) := by
        apply eVariationOn.congr
        intro x hx
        exact ite_eq_left hx.2
      _ = 0 := by
        apply eVariationOn.constant_on
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rfl
  have hright_zero : eVariationOn f (Ioc c b) = 0 := by
    calc
      eVariationOn f (Ioc c b) = eVariationOn (fun _ : ℝ ↦ f1) (Ioc c b) := by
        apply eVariationOn.congr
        intro x hx
        exact ite_eq_right (not_le.mpr hx.1)
      _ = 0 := by
        apply eVariationOn.constant_on
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rfl
  have hIccIci : Icc c b ∩ Ici c = Icc c b :=
    inter_eq_left.mpr fun _ hx ↦ hx.1
  have hIccIoi : Icc c b ∩ Ioi c = Ioc c b := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨hx.1.le, hx.2⟩, hx.1⟩⟩
  have hright_neBot : (𝓝[Icc c b ∩ Ioi c] c).NeBot := by
    rw [hIccIoi, show Ioc c b = Ioi c ∩ Iic b from rfl, nhdsWithin_inter_of_mem']
    · exact nhdsGT_neBot_of_exists_gt ⟨b, hcb⟩
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hcb)
  have hright_tendsto : Tendsto f (𝓝[Icc c b ∩ Ioi c] c) (𝓝 f1) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp [f]
    rw [ite_eq_right (not_le.mpr hx.2)]
  have hjump := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist
    hright_neBot (show c ∈ Icc c b from ⟨le_rfl, hcb.le⟩) hright_tendsto
  rw [hIccIci, hIccIoi, hright_zero, zero_add] at hjump
  have hcut : f c = f0 := ite_eq_left le_rfl
  rw [← hsplit, hleft, zero_add, hjump, hcut, edist_dist, Real.dist_eq, abs_sub_comm]

/-- The signed real variation from `a` to `b` of the step taking value `f0`
for `x ≤ c` and `f1` for `c < x` equals the absolute jump when `a ≤ c < b`. -/
theorem variationOnFromTo.ite_le_const_univ {a c b : ℝ} (hac : a ≤ c) (hcb : c < b)
    (f0 f1 : ℝ) :
    variationOnFromTo (fun x : ℝ ↦ if x ≤ c then f0 else f1) univ a b =
      |f1 - f0| := by
  rw [variationOnFromTo.eq_of_le _ _ (hac.trans hcb.le), univ_inter,
    eVariationOn.ite_le_const_Icc hac hcb, ENNReal.toReal_ofReal (abs_nonneg _)]
