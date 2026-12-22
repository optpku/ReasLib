/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

/-!
# Coordinate averages on finite products

Coordinate averaging integrates one coordinate or an entire tail while holding the
other coordinates fixed. Independent coordinate selection and replacement preserve
the product law. These averages satisfy tower, integrability, and projection laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter

open scoped BigOperators

namespace MeasureTheory

/-- Selecting coordinates from the first of two independent product samples on `p`
and from the second on its complement preserves the common finite product law. -/
theorem measurePreserving_pi_select {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (fun z : (∀ j, X j) × (∀ j, X j) =>
      fun j => if p j then z.1 j else z.2 j)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  let select := fun z : (∀ j, X j) × (∀ j, X j) =>
    fun j => if p j then z.1 j else z.2 j
  have hselect : Measurable select := by
    apply Measurable.of_eval
    intro j
    by_cases hj : p j
    · simp only [select, ite_eq_left hj]
      exact measurable_fst.eval
    · simp only [select, ite_eq_right hj]
      exact measurable_snd.eval
  refine ⟨hselect, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hselect (MeasurableSet.univ_pi (fun j => hs j))]
  have preimage_eq : select ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun j => if p j then s j else Set.univ)) ×ˢ
      (Set.univ.pi (fun j => if p j then Set.univ else s j)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, select]
    constructor
    · intro h
      constructor
      · intro j
        by_cases hj : p j
        · simpa only [ite_eq_left hj] using h j
        · simp [hj]
      · intro j
        by_cases hj : p j
        · simp [hj]
        · simpa only [ite_eq_right hj] using h j
    · intro ⟨hx, hy⟩ j
      by_cases hj : p j
      · simpa only [ite_eq_left hj] using hx j
      · simpa only [ite_eq_right hj] using hy j
  rw [preimage_eq, Measure.prod_prod]
  have factor1 : (Measure.pi μ) (Set.univ.pi (fun j => if p j then s j else Set.univ)) =
      ∏ j : ι, (if p j then μ j (s j) else 1) := by
    rw [Measure.pi_pi]
    congr 1 with j
    by_cases hj : p j
    · simp [hj]
    · simp only [ite_eq_right hj, measure_univ]
  have factor2 : (Measure.pi μ) (Set.univ.pi (fun j => if p j then Set.univ else s j)) =
      ∏ j : ι, (if p j then 1 else μ j (s j)) := by
    rw [Measure.pi_pi]
    congr 1 with j
    by_cases hj : p j
    · simp only [ite_eq_left hj, measure_univ]
    · simp [hj]
  rw [factor1, factor2]
  rw [← Finset.prod_mul_distrib]
  congr 1 with j
  by_cases hj : p j <;> simp [hj]

/-- Replacing coordinate `i` of a sample from a finite product of probability measures
with an independent sample from the `i`th factor preserves the product law. -/
theorem measurePreserving_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)] (i : ι) :
    MeasurePreserving (fun p : (∀ j, X j) × X i => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update' (a := i), ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_update' (a := i)) (MeasurableSet.univ_pi hs)]
  have hpreimage :
      (fun p : (∀ j, X j) × X i => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun j => if j = i then Set.univ else s j)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa only [Function.update_self] using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa only [hj, ite_false] using (show x j ∈ s j by
          simpa only [Function.update_of_ne hj] using h j)
    · intro ⟨hx, hy⟩ j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hy
      · rw [Function.update_of_ne hj]
        simpa only [hj, ite_false] using hx j
  rw [hpreimage, Measure.prod_prod, Measure.pi_pi]
  have hfactor (j : ι) :
      μ j (if j = i then Set.univ else s j) =
        if j ∈ Finset.univ.erase i then μ j (s j) else 1 := by
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hfactor]
  rw [Fintype.prod_extend_by_one, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- A predicate that holds almost everywhere for a finite product of probability measures
holds on almost every coordinate-`i` slice for almost every value of that coordinate. -/
theorem ae_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)] (i : ι)
    {P : (∀ j, X j) → Prop} (hP : ∀ᵐ x ∂(Measure.pi μ), P x) :
    ∀ᵐ x ∂(Measure.pi μ), ∀ᵐ y ∂(μ i), P (Function.update x i y) := by
  have hprod : ∀ᵐ p : (∀ j, X j) × X i ∂((Measure.pi μ).prod (μ i)),
      P (Function.update p.1 i p.2) :=
    (measurePreserving_pi_update μ i).quasiMeasurePreserving.ae hP
  exact Measure.ae_ae_of_ae_prod hprod

end MeasureTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]

/-- Average `f` by keeping the first `k` coordinates of `x` and taking the remaining
coordinates from a fresh sample of the full product measure. -/
@[expose] noncomputable def condExpFirstK (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => ∫ y, f (fun j => if j.val < k.val then x j else y j) ∂(Measure.pi μs)

/-- Conditional expectation of f given all variables except coordinate i.
    E^{(i)}f(x) = ∫ f(update x i y) dμᵢ(y) -/
@[expose] noncomputable def condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => ∫ y, f (Function.update x i y) ∂(μs i)

namespace SubAddEnt

omit [∀ i, IsProbabilityMeasure (μs i)] in
/-- Keeping zero coordinates gives the integral of `f` over the full product measure. -/
lemma condExpFirstK_zero (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) 0 f x = ∫ z, f z ∂(Measure.pi μs) := by
  unfold condExpFirstK
  -- When k = 0, the condition j.val < 0 is false for all j, so we always pick y j
  -- Therefore f (fun j => if j.val < 0 then x j else y j) = f y
  have h : ∀ y : Fin n → Ω, f (fun j => if j.val < (0 : Fin (n + 1)).val then x j else y j) = f y := by
    intro y
    -- j.val < 0 is false for all j : Fin n, so if-then-else reduces to y j
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
  simp only [h]

/-- For probability factor measures, keeping all coordinates of `x` gives `f x`. -/
lemma condExpFirstK_last (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) (Fin.last n) f x = f x := by
  unfold condExpFirstK
  -- When k = Fin.last n (value = n), the condition j.val < n is true for all j : Fin n
  have h : ∀ y : Fin n → Ω, f (fun j => if j.val < (Fin.last n).val then x j else y j) = f x := by
    intro y
    congr 1 with j
    simp only [Fin.val_last, j.isLt, ↓reduceIte]
  simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Selecting the first `k` coordinates from one product sample and the remaining
coordinates from an independent sample pushes the pair law forward to the product law. -/
lemma map_select_coords_prod_pi (k : Fin (n + 1)) :
    Measure.map (fun p : (Fin n → Ω) × (Fin n → Ω) =>
      fun j : Fin n => if j.val < k.val then p.1 j else p.2 j)
      ((Measure.pi μs).prod (Measure.pi μs)) = Measure.pi μs :=
  (measurePreserving_pi_select μs (fun j => j.val < k.val)).map_eq

/-- The prefix average of an almost everywhere nonnegative function is almost
everywhere nonnegative under the product measure. -/
lemma condExpFirstK_nonneg_ae (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f) :
    0 ≤ᵐ[(Measure.pi μs)] condExpFirstK (μs := μs) k f := by
  unfold condExpFirstK

  -- Define the substitution map for product
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j)

  have hφ_mp : MeasurePreserving φ ((Measure.pi μs).prod (Measure.pi μs)) (Measure.pi μs) :=
    measurePreserving_pi_select μs (fun j => j.val < k.val)

  have hφ_ae : ∀ᵐ p ∂((Measure.pi μs).prod (Measure.pi μs)), 0 ≤ f (φ p) := by
    -- Use QuasiMeasurePreserving to transfer a.e. property
    exact hφ_mp.quasiMeasurePreserving.ae hf_nn

  -- Now use Fubini: for a.e. x, ∀ᵐ y, f(φ(x,y)) ≥ 0
  have h_fubini : ∀ᵐ x ∂(Measure.pi μs), ∀ᵐ y ∂(Measure.pi μs), 0 ≤ f (φ (x, y)) := by
    exact Measure.ae_ae_of_ae_prod hφ_ae
  filter_upwards [h_fubini] with x hx
  apply integral_nonneg_of_ae
  -- Goal: ∀ᵐ y ∂(Measure.pi μs), 0 ≤ f (fun j => if j.val < k.val then x j else y j)
  change ∀ᵐ y ∂(Measure.pi μs), 0 ≤ f (fun j : Fin n => if j.val < k.val then x j else y j)
  exact hx

/-- If `f` is integrable under the product measure, then its prefix average
is integrable under the same measure by Fubini. -/
lemma condExpFirstK_integrable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f (Measure.pi μs)) :
    Integrable (condExpFirstK (μs := μs) k f) (Measure.pi μs) := by
  unfold condExpFirstK
  -- The substitution map φ : (Measure.pi μs) × (Measure.pi μs) → (Measure.pi μs) that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j)
  have hφ_mp : MeasurePreserving φ ((Measure.pi μs).prod (Measure.pi μs)) (Measure.pi μs) :=
    measurePreserving_pi_select μs (fun j => j.val < k.val)
  -- f ∘ φ is integrable on (Measure.pi μs).prod (Measure.pi μs) because f is integrable on (Measure.pi μs)
  have hcomp_int : Integrable (f ∘ φ) ((Measure.pi μs).prod (Measure.pi μs)) :=
    hφ_mp.integrable_comp_of_integrable hf_int
  -- Now use Fubini: x ↦ ∫ f(φ(x, y)) d(Measure.pi μs)(y) is integrable on (Measure.pi μs)
  exact hcomp_int.integral_prod_left

/-- The prefix average of a measurable real-valued function is measurable. -/
lemma condExpFirstK_measurable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) :
    Measurable (condExpFirstK (μs := μs) k f) := by
  unfold condExpFirstK
  -- The substitution map φ : (Measure.pi μs) × (Measure.pi μs) → (Measure.pi μs) that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
  -- φ is measurable
  have hφ_meas' : Measurable φ := by
    apply Measurable.of_eval
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, ite_eq_left h]; exact measurable_fst.eval
    · simp only [hφ_def, ite_eq_right h]; exact measurable_snd.eval
  -- f ∘ φ is measurable
  have hcomp_meas : Measurable (f ∘ φ) := hf_meas.comp hφ_meas'
  -- StronglyMeasurable version for the integral result
  have hsm : StronglyMeasurable (Function.uncurry (fun x y => f (φ (x, y)))) := by
    apply Measurable.stronglyMeasurable
    exact hcomp_meas
  -- Use StronglyMeasurable.integral_prod_right
  exact (hsm.integral_prod_right).measurable

omit [MeasurableSpace Ω] in
/-- If two tail samples agree from coordinate `k` onward, substituting the same
prefix into both gives the same integrand value. -/
private lemma condExpFirstK_integrand_indep_low_coords (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (x : Fin n → Ω) (y w : Fin n → Ω)
    (hw : ∀ j : Fin n, k.val ≤ j.val → w j = y j) :
    f (fun j => if j.val < k.val then x j else y j) =
    f (fun j => if j.val < k.val then x j else w j) := by
  congr 1 with j
  by_cases h : j.val < k.val
  · simp [h]
  · simp [h, hw j (Nat.le_of_not_lt h)]

/-- For measurable `f` with an integrable tail slice at `x`, keeping the first
`k` coordinates equals keeping the first `k + 1` coordinates and then averaging out
coordinate `k`. See `condExpFirstK_tower` for the almost-everywhere form. -/
theorem condExpFirstK_tower_of_integrable_slice (k : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_meas : Measurable f)
    (hslice : Integrable (fun y => f (fun j => if j.val < k.val then x j else y j)) (Measure.pi μs)) :
    condExpFirstK (μs := μs) k.castSucc f x =
    condExpExceptCoord (μs := μs) k (condExpFirstK (μs := μs) k.succ f) x := by
  unfold condExpFirstK condExpExceptCoord

  -- The MeasurePreserving property for (z, w) ↦ update w k z
  have hmp : MeasurePreserving (fun p : Ω × (Fin n → Ω) => Function.update p.2 k p.1)
             ((μs k).prod (Measure.pi μs)) (Measure.pi μs) :=
    (measurePreserving_pi_update μs k).comp Measure.measurePreserving_swap

  -- Define G for clarity
  let G : Ω → (Fin n → Ω) → ℝ := fun z w =>
    f (fun j => if j.val < k.val then x j else if j = k then z else w j)

  -- Note: k.castSucc.val = k.val (castSucc preserves the value)
  have hcast : (k.castSucc : Fin (n + 1)).val = k.val := Fin.val_castSucc k

  -- Show LHS integrand equals G (y k) y
  have hLHS_eq : ∀ y : Fin n → Ω,
      f (fun j => if j.val < (k.castSucc : Fin (n + 1)).val then x j else y j) = G (y k) y := by
    intro y
    congr 1 with j
    simp only [hcast]
    by_cases hj_lt : j.val < k.val
    · simp [hj_lt]
    · simp only [hj_lt, ↓reduceIte]
      by_cases hj_eq : j = k
      · simp [hj_eq]
      · simp [hj_eq]

  -- Show RHS inner integrand equals G z w
  have hRHS_eq : ∀ z : Ω, ∀ w : Fin n → Ω,
      (fun j => if j.val < (k.succ : Fin (n + 1)).val then
           (Function.update x k z) j else w j) = (fun j => if j.val < k.val then x j else if j = k then z else w j) := by
    intro z w
    ext j
    simp only [Fin.val_succ]
    by_cases hj_lt : j.val < k.val
    · -- j < k implies j < k + 1 and j ≠ k
      have hj_lt_succ : j.val < k.val + 1 := Nat.lt_succ_of_lt hj_lt
      have hj_ne : j ≠ k := fun h => by simp [h] at hj_lt
      simp only [hj_lt_succ, ↓reduceIte, hj_lt]
      rw [Function.update_of_ne hj_ne]
    · -- j ≥ k, so either j = k or j > k
      by_cases hj_eq : j = k
      · -- j = k: j.val = k.val < k.val + 1
        simp only [hj_eq, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl]
        exact Function.update_self k z x
      · -- j ≠ k and j.val ≥ k.val, so j.val > k.val, so j.val ≥ k.val + 1
        have hj_gt : j.val > k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj_lt) (fun h => hj_eq (Fin.ext h.symm))
        have hj_ge_succ : ¬(j.val < k.val + 1) := Nat.not_lt_of_ge hj_gt
        simp only [hj_ge_succ, ↓reduceIte, hj_lt, hj_eq]

  -- Rewrite both sides using the simplified forms
  conv_lhs =>
    rw [integral_congr_ae (Eventually.of_forall hLHS_eq)]

  have hRHS_eq_G (z : Ω) (w : Fin n → Ω) :
      f (fun j => if j.val < k.succ.val then (Function.update x k z) j else w j) =
        G z w := by
    rw [hRHS_eq]
  conv_rhs =>
    arg 2
    ext z
    simp only []
    rw [integral_congr_ae (Eventually.of_forall (hRHS_eq_G z))]

  -- The updated coordinate is already fixed by the prefix of length `k.succ`.
  have hG_update (z : Ω) (w : Fin n → Ω) :
      G z (Function.update w k z) = G z w := by
    rw [← hRHS_eq_G z (Function.update w k z), ← hRHS_eq_G z w]
    apply condExpFirstK_integrand_indep_low_coords
    intro j hj
    have hjk : j ≠ k := by
      intro h
      subst j
      exact (Nat.not_succ_le_self k.val) hj
    exact (Function.update_of_ne hjk z w).symm

  -- Establish measurability of G
  have hG_meas : Measurable (fun p : Ω × (Fin n → Ω) => G p.1 p.2) := by
    simp only [G]
    apply hf_meas.comp
    apply Measurable.of_eval
    intro j
    by_cases hj_lt : j.val < k.val
    · -- j < k: returns x j (constant)
      simp only [hj_lt, ↓reduceIte]
      exact measurable_const
    · by_cases hj_eq : j = k
      · -- j = k: returns z (first component)
        subst hj_eq
        simp only [lt_irrefl, ↓reduceIte]
        exact measurable_fst
      · -- j > k: returns w j (from second component)
        simp only [hj_lt, hj_eq, ↓reduceIte]
        exact (measurable_pi_apply j).comp measurable_snd

  -- Integrability of G on product via measure-preserving map
  have hG_int_prod : Integrable (fun p : Ω × (Fin n → Ω) => G p.1 p.2) ((μs k).prod (Measure.pi μs)) := by
      -- Key: G p.1 p.2 = slice_func (update p.2 k p.1) where slice_func is integrable
      -- Define slice_func
      let slice_func : (Fin n → Ω) → ℝ := fun y => f (fun j => if j.val < k.val then x j else y j)
      -- Show G p.1 p.2 = slice_func (update p.2 k p.1)
      have h_eq : (fun p : Ω × (Fin n → Ω) => G p.1 p.2) =
                  slice_func ∘ (fun p => Function.update p.2 k p.1) := by
        ext p
        simp only [slice_func, G, Function.comp_apply]
        congr 1 with j
        by_cases hj_lt : j.val < k.val
        · simp only [hj_lt, ↓reduceIte]
        · simp only [hj_lt, ↓reduceIte]
          by_cases hj_eq : j = k
          · rw [hj_eq, ite_eq_left rfl, Function.update_self]
          · simp only [ite_eq_right hj_eq, Function.update_of_ne hj_eq]
      rw [h_eq]
      -- slice_func is integrable on (Measure.pi μs) by hslice
      have hslice' : Integrable slice_func (Measure.pi μs) := hslice
      -- Use measure-preserving to transfer integrability
      exact (hmp.integrable_comp hslice'.aestronglyMeasurable).mpr hslice'

  -- Step 1: LHS integral equals product integral via measure-preserving
  have h1 : ∫ y, G (y k) y ∂(Measure.pi μs) = ∫ p, G p.1 (Function.update p.2 k p.1) ∂((μs k).prod (Measure.pi μs)) := by
    have hG_slice_meas : Measurable (fun y => G (y k) y) :=
      hG_meas.comp (Measurable.prodMk (measurable_pi_apply k) measurable_id)
    -- Use measure-preserving and integral_map
    calc ∫ y, G (y k) y ∂(Measure.pi μs)
        = ∫ y, G (y k) y ∂(Measure.map (fun p => Function.update p.2 k p.1) ((μs k).prod (Measure.pi μs))) := by
            rw [hmp.map_eq]
      _ = ∫ p, G ((Function.update p.2 k p.1) k) (Function.update p.2 k p.1) ∂((μs k).prod (Measure.pi μs)) := by
            rw [integral_map hmp.aemeasurable hG_slice_meas.aestronglyMeasurable]
      _ = ∫ p, G p.1 (Function.update p.2 k p.1) ∂((μs k).prod (Measure.pi μs)) := by
            apply integral_congr_ae
            filter_upwards with p
            simp only [Function.update_self]

  -- Step 2: Simplify using hG_update
  have h2 : ∫ p, G p.1 (Function.update p.2 k p.1) ∂((μs k).prod (Measure.pi μs)) =
            ∫ p, G p.1 p.2 ∂((μs k).prod (Measure.pi μs)) := by
    apply integral_congr_ae
    filter_upwards with p
    exact hG_update p.1 p.2

  -- Step 3: Apply Fubini
  have h3 : ∫ p, G p.1 p.2 ∂((μs k).prod (Measure.pi μs)) = ∫ z, ∫ w, G z w ∂(Measure.pi μs) ∂(μs k) := by
    exact integral_prod (fun p : Ω × (Fin n → Ω) => G p.1 p.2) hG_int_prod

  rw [h1, h2, h3]

/-- For measurable, almost everywhere nonnegative, integrable `f`, averaging out
coordinate `k` after keeping the first `k + 1` coordinates agrees almost everywhere
with keeping the first `k` coordinates. -/
theorem condExpFirstK_tower (k : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (_hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f) (hf_int : Integrable f (Measure.pi μs)) :
    (fun x => condExpFirstK (μs := μs) k.castSucc f x) =ᵐ[(Measure.pi μs)]
    (fun x => condExpExceptCoord (μs := μs) k (condExpFirstK (μs := μs) k.succ f) x) := by

  -- The substitution map φ : (Measure.pi μs) × (Measure.pi μs) → (Measure.pi μs) that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def

  have hφ_mp : MeasurePreserving φ ((Measure.pi μs).prod (Measure.pi μs)) (Measure.pi μs) :=
    measurePreserving_pi_select μs (fun j => j.val < k.val)

  -- f ∘ φ is integrable on (Measure.pi μs).prod (Measure.pi μs) because f is integrable on (Measure.pi μs)
  have hcomp_int : Integrable (f ∘ φ) ((Measure.pi μs).prod (Measure.pi μs)) :=
    hφ_mp.integrable_comp_of_integrable hf_int

  -- By Fubini, for a.e. x, the slice y ↦ f(φ(x,y)) = f(x_{<k}, y) is integrable
  have hslice_int_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (φ (x, y))) (Measure.pi μs) :=
    hcomp_int.prod_right_ae

  -- For those x where the slice is integrable, apply the pointwise theorem
  filter_upwards [hslice_int_ae] with x hslice_x

  -- Verify the slice function matches what we need
  have hslice_eq : (fun y => f (fun j => if j.val < k.val then x j else y j)) =
                   (fun y => f (φ (x, y))) := by
    ext y
    simp only [hφ_def]

  -- Apply the pointwise theorem
  have hslice' : Integrable (fun y => f (fun j => if j.val < k.val then x j else y j)) (Measure.pi μs) := by
    rw [hslice_eq]
    exact hslice_x

  exact condExpFirstK_tower_of_integrable_slice k f x hf_meas hslice'

/-- Averaging an integrable function over one coordinate preserves integrability
with respect to the full product measure. -/
lemma condExpExceptCoord_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f (Measure.pi μs)) :
    Integrable (condExpExceptCoord (μs := μs) i f) (Measure.pi μs) := by
  have hslice : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2))
      ((Measure.pi μs).prod (μs i)) :=
    ((measurePreserving_pi_update μs i).integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  exact hslice.integral_prod_left

/-- An integrable function on a finite product of probability spaces has integrable
coordinate-`i` slices at almost every point of the product. -/
lemma integrable_update_slice (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f (Measure.pi μs)) :
    ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (Function.update x i y)) (μs i) := by
  have hslice : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2))
      ((Measure.pi μs).prod (μs i)) :=
    ((measurePreserving_pi_update μs i).integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  exact hslice.prod_right_ae

/-- A function that is almost everywhere nonnegative on a finite product of probability
spaces is almost everywhere nonnegative on almost every coordinate slice. -/
lemma ae_nonneg_slice_of_ae_nonneg (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[Measure.pi μs] f) :
    ∀ᵐ x ∂(Measure.pi μs), ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y) :=
  ae_pi_update μs i (P := fun x => 0 ≤ f x) hf_nn

/-- The coordinate average of an almost everywhere nonnegative function is
almost everywhere nonnegative with respect to the product measure. -/
lemma condExpExceptCoord_nonneg_ae (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[Measure.pi μs] f) :
    0 ≤ᵐ[Measure.pi μs] condExpExceptCoord (μs := μs) i f := by
  filter_upwards [ae_nonneg_slice_of_ae_nonneg i f hf_nn] with x hx
  exact integral_nonneg_of_ae hx

end SubAddEnt

/-- The diagonal-tail average at a prefix `xk` integrates `f` against `μ`,
with the first `k` coordinates fixed by `xk` and every remaining coordinate set
to the same integration variable. -/
@[expose] noncomputable def condExpFirstCoords (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (μ : Measure Ω) : (Fin k → Ω) → ℝ :=
  fun xk => ∫ y : Ω, f (fun i =>
    if h : i.val < k.val then xk ⟨i.val, h⟩ else y) ∂μ

/-!
## Basic Properties of Conditional Expectations
-/

section BasicProperties

variable (i : Fin n) (f : (Fin n → Ω) → ℝ)

/-- The conditional expectation E^{(i)}f is strongly measurable when f is strongly measurable. -/
lemma condExpExceptCoord_stronglyMeasurable (hf : StronglyMeasurable f) :
    StronglyMeasurable (condExpExceptCoord (μs := μs) i f) := by
  unfold condExpExceptCoord
  apply StronglyMeasurable.integral_prod_right
  exact hf.comp_measurable (measurable_pi_iff.mpr (fun j => by
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · have : (fun c : (Fin n → Ω) × Ω => Function.update c.1 i c.2 j) =
             (fun c => c.1 j) := by
        ext c
        exact Function.update_of_ne h c.2 c.1
      rw [this]
      exact (measurable_pi_apply j).comp measurable_fst))

omit [∀ (i : Fin n), IsProbabilityMeasure (μs i)] in
/-- E^{(i)}f is constant in coordinate i: changing x_i doesn't affect the value -/
lemma condExpExceptCoord_update (x : Fin n → Ω) (y : Ω) :
    condExpExceptCoord (μs := μs) i f (Function.update x i y) =
    condExpExceptCoord (μs := μs) i f x := by
  unfold condExpExceptCoord
  congr 1 with z
  -- update (update x i y) i z = update x i z by Function.update_idem
  rw [Function.update_idem]

/-- Updating coordinate `i` pushes the replacement-first product measure
`(μs i).prod (Measure.pi μs)` forward to the original product measure. -/
lemma map_update_prod_pi :
    Measure.map (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1)
      ((μs i).prod (Measure.pi μs)) = (Measure.pi μs) :=
  ((measurePreserving_pi_update μs i).comp Measure.measurePreserving_swap).map_eq

/-- Averaging f(update x i y) over the original sample and its independent replacement preserves the integral. -/
lemma integral_update_eq_integral (hf : Integrable f (Measure.pi μs)) :
    ∫ y, ∫ x, f (Function.update x i y) ∂(Measure.pi μs) ∂(μs i) = ∫ z, f z ∂(Measure.pi μs) := by
  set g : Ω × (Fin n → Ω) → ℝ := fun p => f (Function.update p.2 i p.1) with hg_def
  have h1 : ∫ y, ∫ x, f (Function.update x i y) ∂(Measure.pi μs) ∂(μs i) = ∫ p, g p ∂((μs i).prod (Measure.pi μs)) := by
    rw [integral_prod]
    have hmp := (measurePreserving_pi_update μs i).comp
      (Measure.measurePreserving_swap (μ := μs i) (ν := (Measure.pi μs)))
    exact hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
  rw [h1, hg_def, ← integral_map]
  · rw [map_update_prod_pi]
  · have : (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) =
           (fun q : (Fin n → Ω) × Ω => Function.update q.1 i q.2) ∘ Prod.swap := rfl
    rw [this]
    exact ((measurable_update' (a := i)).comp measurable_swap).aemeasurable
  · rw [map_update_prod_pi]; exact hf.aestronglyMeasurable

/-- Tower property: E[E^{(i)}f] = E[f] -/
lemma condExpExceptCoord_expectation (hf : Integrable f (Measure.pi μs)) :
    ∫ x, condExpExceptCoord (μs := μs) i f x ∂(Measure.pi μs) = ∫ x, f x ∂(Measure.pi μs) := by
  simp only [condExpExceptCoord]
  rw [integral_integral_swap]
  exact integral_update_eq_integral i f hf
  · have hmp := measurePreserving_pi_update μs i
    exact hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf

/-- On an integrable slice, the difference `f - E^{(i)}f` has zero mean over coordinate `i`. -/
lemma condExpExceptCoord_sub_self_integral_coord (x : Fin n → Ω)
    (hf_slice : Integrable (fun y => f (Function.update x i y)) (μs i)) :
    ∫ y, (f (Function.update x i y) - condExpExceptCoord (μs := μs) i f (Function.update x i y)) ∂(μs i) = 0 := by
  simp only [condExpExceptCoord]
  rw [integral_sub]
  · simp_rw [Function.update_idem]
    rw [integral_const, probReal_univ, one_smul]
    exact sub_self _
  · exact hf_slice
  · simp_rw [Function.update_idem]; exact integrable_const _

end BasicProperties

/-!
## Projection and square-integrability laws
-/

/-- Projection property: E[f * E^{(i)}f] = E[(E^{(i)}f)²]
    This holds because E^{(i)}f doesn't depend on coordinate i. -/
lemma integral_mul_condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf : Integrable f (Measure.pi μs)) (hf2 : Integrable (f^2) (Measure.pi μs)) :
    ∫ x, f x * condExpExceptCoord (μs := μs) i f x ∂(Measure.pi μs) =
    ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂(Measure.pi μs) := by
  set D := fun z : Fin n → Ω =>
    f z * condExpExceptCoord (μs := μs) i f z - (condExpExceptCoord (μs := μs) i f z)^2 with hD_def
  have hcond_int : Integrable (condExpExceptCoord (μs := μs) i f) (Measure.pi μs) := by
    have hmp := measurePreserving_pi_update μs i
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg_int.integral_prod_left
  have hcond_sq_int : Integrable (condExpExceptCoord (μs := μs) i (f ^ 2)) (Measure.pi μs) := by
    have hmp := measurePreserving_pi_update μs i
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => (f ^ 2) (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg_int.integral_prod_left
  -- A.e. slice integrability for f² (needed for Jensen bound)
  have hf2_slice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (Function.update x i y) ^ 2) (μs i) := by
    have hmp := measurePreserving_pi_update μs i
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => (f ^ 2) (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
    exact hg_int.prod_right_ae
  -- A.e. slice integrability for f (from hcond_int proof)
  have hf_slice_ae' : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (Function.update x i y)) (μs i) := by
    have hmp := measurePreserving_pi_update μs i
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
    exact hg_int.prod_right_ae
  have hsq_int : Integrable (fun z => (condExpExceptCoord (μs := μs) i f z)^2) (Measure.pi μs) := by
    -- Use the bound: (condExpExceptCoord i f x)² ≤ condExpExceptCoord i (f²) x
    -- This follows from Jensen: (E[X])² ≤ E[X²] applied to f(update · i ·)
    apply Integrable.mono' hcond_sq_int
    · -- AEStronglyMeasurable
      exact hcond_int.aestronglyMeasurable.pow 2
    · -- Pointwise bound from Jensen (a.e.)
      filter_upwards [hf_slice_ae', hf2_slice_ae] with x hslice_int hslice_sq_int
      rw [Real.norm_eq_abs, abs_sq]
      -- (∫ y, f(update x i y) dμ)² ≤ ∫ y, (f(update x i y))² dμ
      -- This is Jensen for convex function x² on ℝ (probability measure)
      -- Use variance_nonneg: Var(X) ≥ 0 ⟺ E[X²] ≥ (E[X])²
      have hslice_memLp : MemLp (fun y => f (Function.update x i y)) 2 (μs i) := by
        rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
        exact hslice_sq_int
      have hvar := variance_nonneg (fun y => f (Function.update x i y)) (μs i)
      rw [variance_eq_sub hslice_memLp] at hvar
      simp only [condExpExceptCoord, Pi.pow_apply] at *
      linarith
  have hprod_int : Integrable (fun z => f z * condExpExceptCoord (μs := μs) i f z) (Measure.pi μs) := by
    -- f ∈ L², condExpExceptCoord i f ∈ L², so product is L¹
    have hf_memLp : MemLp f 2 (Measure.pi μs) := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
    have hcond_memLp : MemLp (condExpExceptCoord (μs := μs) i f) 2 (Measure.pi μs) := by
      rw [memLp_two_iff_integrable_sq hcond_int.aestronglyMeasurable]
      exact hsq_int
    exact hf_memLp.integrable_mul hcond_memLp
  have hD_int : Integrable D (Measure.pi μs) := hprod_int.sub hsq_int

  -- It suffices to show ∫ D = 0
  suffices h_zero : ∫ z, D z ∂(Measure.pi μs) = 0 by
    have : ∫ z, D z ∂(Measure.pi μs) = ∫ z, f z * condExpExceptCoord (μs := μs) i f z ∂(Measure.pi μs) -
                          ∫ z, (condExpExceptCoord (μs := μs) i f z)^2 ∂(Measure.pi μs) :=
      integral_sub hprod_int hsq_int
    linarith [h_zero, this]

  -- Rewrite D as E^{(i)}f * (f - E^{(i)}f)
  have hD_factor : ∀ z, D z = condExpExceptCoord (μs := μs) i f z * (f z - condExpExceptCoord (μs := μs) i f z) := by
    intro z
    simp only [hD_def, sq]
    ring

  -- Slice integrability: for a.e. x, f ∘ update x i is integrable
  -- This follows from Fubini theorem applied to the product measure
  have hf_slice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (Function.update x i y)) (μs i) := by
    -- Use Fubini: if f is integrable on the product, slices are a.e. integrable
    have hmp := measurePreserving_pi_update μs i
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
    exact hg_int.prod_right_ae

  -- For a.e. x, the inner integral over y is 0
  have h_inner_zero_ae : ∀ᵐ x ∂(Measure.pi μs), ∫ y, D (Function.update x i y) ∂(μs i) = 0 := by
    filter_upwards [hf_slice_ae] with x hf_slice_x
    simp_rw [hD_factor]
    -- D(update x i y) = E^{(i)}f(update x i y) * (f(update x i y) - E^{(i)}f(update x i y))
    --                 = E^{(i)}f(x) * (f(update x i y) - E^{(i)}f(x))
    simp_rw [condExpExceptCoord_update]
    -- Now E^{(i)}f(x) is constant in y, so we can factor it out
    rw [integral_const_mul]
    -- Inner integral: ∫ y, (f(update x i y) - E^{(i)}f(x)) ∂μ = 0
    rw [integral_sub hf_slice_x (integrable_const _)]
    -- ∫ f(update x i y) dμ = E^{(i)}f(x) by definition
    simp only [condExpExceptCoord, integral_const, probReal_univ, one_smul]
    ring

  -- Use integral_update_eq_integral: ∫ D d(Measure.pi μs) = ∫ y, (∫ x, D(update x i y) d(Measure.pi μs)) dμ
  -- Then swap order and use h_inner_zero_ae
  have hD_uncurry_int : Integrable (Function.uncurry (fun y x => D (Function.update x i y))) ((μs i).prod (Measure.pi μs)) := by
    -- Transform to composition with Prod.swap
    have hmp := (measurePreserving_pi_update μs i).comp
      (Measure.measurePreserving_swap (μ := μs i) (ν := (Measure.pi μs)))
    exact hmp.integrable_comp hD_int.aestronglyMeasurable |>.mpr hD_int
  calc ∫ z, D z ∂(Measure.pi μs)
      = ∫ y, ∫ x, D (Function.update x i y) ∂(Measure.pi μs) ∂(μs i) := (integral_update_eq_integral i D hD_int).symm
    _ = ∫ x, ∫ y, D (Function.update x i y) ∂(μs i) ∂(Measure.pi μs) := by
        rw [integral_integral_swap hD_uncurry_int]
    _ = ∫ x, 0 ∂(Measure.pi μs) := by
        apply integral_congr_ae
        exact h_inner_zero_ae
    _ = 0 := integral_zero _ _

/-- A.e. commutativity of conditional expectations: E^{(i)}(E^{(j)}f) = E^{(j)}(E^{(i)}f) a.e. for i ≠ j.
    This follows from Fubini since the conditional expectations integrate over independent coordinates. -/
lemma condExpExceptCoord_comm_ae {i j : Fin n} (hij : i ≠ j) (f : (Fin n → Ω) → ℝ)
    (hf : Integrable f (Measure.pi μs)) :
    condExpExceptCoord (μs := μs) i (condExpExceptCoord (μs := μs) j f) =ᶠ[ae (Measure.pi μs)]
    condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) i f) := by
  -- Both sides don't depend on coordinates i and j
  -- For the a.e. equality, we use Fubini to swap integration orders
  unfold condExpExceptCoord
  -- The key is that updates on different coordinates commute
  have hcomm : ∀ x y z, f (Function.update (Function.update x i y) j z) =
      f (Function.update (Function.update x j z) i y) := by
    intros x y z
    rw [Function.update_comm hij]
  -- Define the map φ : (Measure.pi μs) × μ × μ → (Measure.pi μs) that updates coordinates i and j
  -- The function (x, y, z) ↦ f(update (update x i y) j z) is integrable on (Measure.pi μs) × μ × μ
  -- by measure-preserving composition
  have hmp : MeasurePreserving
      (fun p : (Fin n → Ω) × Ω × Ω => Function.update (Function.update p.1 i p.2.1) j p.2.2)
      ((Measure.pi μs).prod ((μs i).prod (μs j))) (Measure.pi μs) := by
    have hassoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc (Measure.pi μs) (μs i) (μs j))
    exact (measurePreserving_pi_update μs j).comp
      (((measurePreserving_pi_update μs i).prod (MeasurePreserving.id (μs j))).comp hassoc)
  have hint : Integrable (fun p : (Fin n → Ω) × Ω × Ω =>
      f (Function.update (Function.update p.1 i p.2.1) j p.2.2)) ((Measure.pi μs).prod ((μs i).prod (μs j))) :=
    hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
  -- Get a.e. slice integrability on the outer variable
  have hslice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun p : Ω × Ω =>
      f (Function.update (Function.update x i p.1) j p.2)) ((μs i).prod (μs j)) := by
    have := hint.prod_right_ae
    filter_upwards [this] with x hx
    simpa [Function.uncurry] using hx
  filter_upwards [hslice_ae] with x hx_int
  -- Now we can apply Fubini since we have integrability
  have hfub : ∫ y, ∫ z, f (Function.update (Function.update x i y) j z) ∂(μs j) ∂(μs i) =
              ∫ z, ∫ y, f (Function.update (Function.update x i y) j z) ∂(μs i) ∂(μs j) := by
    rw [integral_integral_swap]
    change Integrable (fun p : Ω × Ω =>
      f (Function.update (Function.update x i p.1) j p.2)) ((μs i).prod (μs j))
    exact hx_int
  rw [hfub]
  simp_rw [hcomm]

/-- Jensen: E[(E^{(j)}g)²] ≤ E[g²]. Pointwise (E^{(j)}g)² ≤ E^{(j)}[g²], then tower property. -/
lemma jensen_sq_condExpExceptCoord (j : Fin n) (g : (Fin n → Ω) → ℝ)
    (hg : Integrable g (Measure.pi μs)) (hg2 : Integrable (g^2) (Measure.pi μs)) :
    ∫ x, (condExpExceptCoord (μs := μs) j g x)^2 ∂(Measure.pi μs) ≤ ∫ x, (g x)^2 ∂(Measure.pi μs) := by
  have hcond_sq_upper : ∀ᵐ x ∂(Measure.pi μs), (condExpExceptCoord (μs := μs) j g x)^2 ≤
      condExpExceptCoord (μs := μs) j (g^2) x := by
    have hf_slice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => g (Function.update x j y)) (μs j) := by
      have hmp := measurePreserving_pi_update μs j
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => g (Function.update p.1 j p.2)) ((Measure.pi μs).prod (μs j)) :=
        hmp.integrable_comp hg.aestronglyMeasurable |>.mpr hg
      exact hg_int.prod_right_ae
    have hf2_slice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => (g (Function.update x j y))^2) (μs j) := by
      have hmp := measurePreserving_pi_update μs j
      have hg2_int : Integrable (fun p : (Fin n → Ω) × Ω => (g^2) (Function.update p.1 j p.2)) ((Measure.pi μs).prod (μs j)) :=
        hmp.integrable_comp hg2.aestronglyMeasurable |>.mpr hg2
      exact hg2_int.prod_right_ae
    filter_upwards [hf_slice_ae, hf2_slice_ae] with x hslice_int hslice_sq_int
    -- Jensen: (∫ h dμ)² ≤ ∫ h² dμ for probability measure μ
    -- Equivalently: Var(h) ≥ 0 gives E[h²] ≥ (E[h])²
    have hslice_memLp : MemLp (fun y => g (Function.update x j y)) 2 (μs j) := by
      rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
      exact hslice_sq_int
    have hvar := variance_nonneg (fun y => g (Function.update x j y)) (μs j)
    rw [variance_eq_sub hslice_memLp] at hvar
    simp only [condExpExceptCoord, Pi.pow_apply] at *
    linarith
  have hcond_sq_int : Integrable (condExpExceptCoord (μs := μs) j (g^2)) (Measure.pi μs) := by
    have hmp := measurePreserving_pi_update μs j
    have hg2_int : Integrable (fun p : (Fin n → Ω) × Ω => (g^2) (Function.update p.1 j p.2)) ((Measure.pi μs).prod (μs j)) :=
      hmp.integrable_comp hg2.aestronglyMeasurable |>.mpr hg2
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg2_int.integral_prod_left

  have hcond_int : Integrable (condExpExceptCoord (μs := μs) j g) (Measure.pi μs) := by
    have hmp := measurePreserving_pi_update μs j
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => g (Function.update p.1 j p.2)) ((Measure.pi μs).prod (μs j)) :=
      hmp.integrable_comp hg.aestronglyMeasurable |>.mpr hg
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg_int.integral_prod_left

  have hcond_sq_int' : Integrable (fun x => (condExpExceptCoord (μs := μs) j g x)^2) (Measure.pi μs) := by
    have hf2_slice_ae' : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => (g (Function.update x j y))^2) (μs j) := by
      have hmp := measurePreserving_pi_update μs j
      have hg2_int : Integrable (fun p : (Fin n → Ω) × Ω => (g^2) (Function.update p.1 j p.2)) ((Measure.pi μs).prod (μs j)) :=
        hmp.integrable_comp hg2.aestronglyMeasurable |>.mpr hg2
      exact hg2_int.prod_right_ae
    have hf_slice_ae' : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => g (Function.update x j y)) (μs j) := by
      have hmp := measurePreserving_pi_update μs j
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => g (Function.update p.1 j p.2)) ((Measure.pi μs).prod (μs j)) :=
        hmp.integrable_comp hg.aestronglyMeasurable |>.mpr hg
      exact hg_int.prod_right_ae
    apply Integrable.mono' hcond_sq_int
    · exact hcond_int.aestronglyMeasurable.pow 2
    · filter_upwards [hf_slice_ae', hf2_slice_ae'] with x hslice_int hslice_sq_int
      rw [Real.norm_eq_abs, abs_sq]
      have hslice_memLp : MemLp (fun y => g (Function.update x j y)) 2 (μs j) := by
        rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
        exact hslice_sq_int
      have hvar := variance_nonneg (fun y => g (Function.update x j y)) (μs j)
      rw [variance_eq_sub hslice_memLp] at hvar
      simp only [condExpExceptCoord, Pi.pow_apply] at *
      linarith

  calc ∫ x, (condExpExceptCoord (μs := μs) j g x)^2 ∂(Measure.pi μs)
    _ ≤ ∫ x, condExpExceptCoord (μs := μs) j (g^2) x ∂(Measure.pi μs) := by
        apply integral_mono_ae hcond_sq_int' hcond_sq_int hcond_sq_upper
    _ = ∫ x, (g x)^2 ∂(Measure.pi μs) := by
        -- Tower property: E[E^{(j)}[g²]] = E[g²]
        have htower := condExpExceptCoord_expectation (μs := μs) j (g^2) hg2
        simp only [Pi.pow_apply] at htower
        exact htower

/-- Conditional expectation preserves L² membership. If `f` is square-integrable for the product measure, so is `E^{(i)}f`.
    This follows from Jensen's inequality: E[(E^{(i)}f)²] ≤ E[f²]. -/
lemma memLp_condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 (Measure.pi μs)) :
    MemLp (condExpExceptCoord (μs := μs) i f) 2 (Measure.pi μs) := by
  have hf_int := hf.integrable one_le_two
  have hf2 : Integrable (f^2) (Measure.pi μs) := hf.integrable_sq
  -- Get strong measurability - use AEStronglyMeasurable directly
  have hcond_asm : AEStronglyMeasurable (condExpExceptCoord (μs := μs) i f) (Measure.pi μs) := by
    -- Need StronglyMeasurable f, but we only have AEStronglyMeasurable
    -- The condExpExceptCoord of the mk equals condExpExceptCoord of f ae
    have hf_sm := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hae := hf.aestronglyMeasurable.ae_eq_mk
    have hsm := condExpExceptCoord_stronglyMeasurable (μs := μs) i
      (hf.aestronglyMeasurable.mk f) hf_sm
    -- Show condExpExceptCoord i f = condExpExceptCoord i (mk f) a.e.
    -- This follows from: f = mk f (Measure.pi μs)-a.e. implies the slice integrals are equal a.e.
    have hae_cond : condExpExceptCoord (μs := μs) i f =ᶠ[ae (Measure.pi μs)]
                    condExpExceptCoord (μs := μs) i (hf.aestronglyMeasurable.mk f) := by
      -- The update map preserves measure from (Measure.pi μs) × μ to (Measure.pi μs)
      have hmp := measurePreserving_pi_update μs i
      -- f = mk f on (Measure.pi μs)-a.e., so f ∘ update = (mk f) ∘ update on ((Measure.pi μs) × μ)-a.e.
      have hae_prod : (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) =ᶠ[ae ((Measure.pi μs).prod (μs i))]
                      (fun p => hf.aestronglyMeasurable.mk f (Function.update p.1 i p.2)) := by
        have := hmp.quasiMeasurePreserving.ae_eq_comp hae
        filter_upwards [this] with p hp
        exact hp
      -- By Fubini: for (Measure.pi μs)-a.e. x, the slice functions are μ-a.e. equal
      have hslice_ae : ∀ᵐ x ∂(Measure.pi μs), (fun y => f (Function.update x i y)) =ᶠ[ae (μs i)]
                       (fun y => hf.aestronglyMeasurable.mk f (Function.update x i y)) := by
        exact Measure.ae_ae_eq_curry_of_prod hae_prod
      -- Therefore the integrals are a.e. equal
      filter_upwards [hslice_ae] with x hx
      simp only [condExpExceptCoord]
      exact integral_congr_ae hx
    -- Apply AEStronglyMeasurable.congr
    exact hsm.aestronglyMeasurable.congr hae_cond.symm
  -- Use memLp_two_iff_integrable_sq
  rw [memLp_two_iff_integrable_sq hcond_asm]
  -- Need: ∫ (condExp f)² is finite
  -- We have hbound: ∫ (condExp f)² ≤ ∫ f², and ∫ f² is finite (from hf2)
  -- So ∫ (condExp f)² is finite, hence integrable
  have hcond_sq_int : Integrable (fun x => (condExpExceptCoord (μs := μs) i f x)^2) (Measure.pi μs) := by
    -- The conditional expectation of f² is integrable
    have hmp := measurePreserving_pi_update μs i
    have hf2_prod : Integrable (fun p : (Fin n → Ω) × Ω => (f^2) (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
    have hcondE_sq_int : Integrable (condExpExceptCoord (μs := μs) i (f^2)) (Measure.pi μs) := by
      unfold condExpExceptCoord
      simpa [Pi.pow_apply] using hf2_prod.integral_prod_left
    -- Now use that (condExp f)² ≤ condExp(f²) ae (Jensen pointwise)
    -- First get slice integrability
    have hf_prod : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) ((Measure.pi μs).prod (μs i)) :=
      hmp.integrable_comp hf_int.aestronglyMeasurable |>.mpr hf_int
    have hf_slice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (Function.update x i y)) (μs i) :=
      hf_prod.prod_right_ae
    have hf2_slice_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => (f^2) (Function.update x i y)) (μs i) :=
      hf2_prod.prod_right_ae
    -- Jensen pointwise
    have hjensen_ae : ∀ᵐ x ∂(Measure.pi μs), (condExpExceptCoord (μs := μs) i f x)^2 ≤
        condExpExceptCoord (μs := μs) i (f^2) x := by
      filter_upwards [hf_slice_ae, hf2_slice_ae] with x hslice_int hslice_sq_int
      simp only [condExpExceptCoord, Pi.pow_apply]
      have hslice_sq_int' : Integrable (fun y => (f (Function.update x i y))^2) (μs i) := by
        have := hslice_sq_int
        simp only [Pi.pow_apply] at this
        exact this
      have hslice_memLp : MemLp (fun y => f (Function.update x i y)) 2 (μs i) := by
        rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
        exact hslice_sq_int'
      have hvar := variance_nonneg (fun y => f (Function.update x i y)) (μs i)
      rw [variance_eq_sub hslice_memLp] at hvar
      simp only [Pi.pow_apply] at hvar
      linarith
    -- Bound by integrable function
    apply Integrable.mono' hcondE_sq_int
    · exact hcond_asm.pow 2
    · filter_upwards [hjensen_ae] with x hx
      -- Goal: ‖(condExpExceptCoord i f x)^2‖ ≤ condExpExceptCoord i (f^2) x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx
  exact hcond_sq_int

/-- Idempotence of conditional expectation: E^{(i)}(E^{(i)}f) = E^{(i)}f.
    Since E^{(i)}f doesn't depend on coordinate i, integrating over i again gives the same result. -/
lemma condExpExceptCoord_idempotent (i : Fin n) (f : (Fin n → Ω) → ℝ) :
    condExpExceptCoord (μs := μs) i (condExpExceptCoord (μs := μs) i f) =
    condExpExceptCoord (μs := μs) i f := by
  ext x
  simp only [condExpExceptCoord]
  have hinner : ∀ y, ∫ z, f (Function.update (Function.update x i y) i z) ∂(μs i) =
      ∫ z, f (Function.update x i z) ∂(μs i) := by
    intro y
    congr 1 with z
    rw [Function.update_idem]
  simp_rw [hinner]
  rw [integral_const]
  have hprob : (μs i).real Set.univ = 1 := by
    rw [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  rw [hprob, one_smul]
