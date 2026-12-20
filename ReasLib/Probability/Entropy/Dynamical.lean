/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableSpace.Finpartition
public import ReasLib.Probability.Entropy
import ReasLib.Probability.Entropy.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Entropy of finite measurable partitions

A finite measurable partition has the Shannon entropy of the probability
mass function on its atoms. Its dynamical entropy under a measurable
self-map is the infimum of the normalized entropies of its positive-length
block partitions. Kolmogorov–Sinai entropy is the supremum of these rates
over finite measurable partitions.

The module relates block entropy to the law of a finite-valued observation
along an orbit and proves monotonicity under factoring a partition.
A self-map with a positive iterate equal to the identity has zero partition
entropy rate, and a measurable self-map on a finite space has zero
Kolmogorov–Sinai entropy.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

@[expose] public section

open MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

namespace MeasurableFinpartition

/-- The probability mass function obtained by pushing `P` forward to the finite set of partition
atoms. -/
noncomputable def toPMF (part : MeasurableFinpartition Ω) (P : Measure Ω)
    [IsProbabilityMeasure P] : PMF part.parts :=
  let μ : Measure part.parts := P.map (toSimpleFunc part)
  Measure.toPMF μ (h := Measure.isProbabilityMeasure_map (toSimpleFunc part).aemeasurable)

/-- The Shannon entropy of the pushforward law of a finite measurable partition. -/
noncomputable def partitionEntropy (part : MeasurableFinpartition Ω) (P : Measure Ω)
    [IsProbabilityMeasure P] : EReal :=
  entropy (part.toPMF P)

-- Proof sketch: unfold `partitionEntropy`; it is the Shannon entropy of the pushforward PMF of the
-- partition atoms under `P`.
/-- The partition entropy is the Shannon entropy of the induced finite-valued random variable on
partition atoms. -/
theorem partitionEntropy_def (part : MeasurableFinpartition Ω) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    part.partitionEntropy P = entropy (part.toPMF P) :=
  rfl

/-- The entropy rate of a finite measurable partition under `τ` is the infimum of the Shannon
entropies of its positive-length block partitions, normalized by their lengths. -/
noncomputable def dynamicalEntropy (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) (part : MeasurableFinpartition Ω) : EReal :=
  sInf (Set.range fun n : ℕ+ ↦
    (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹))

scoped[ProbabilityTheory] notation "h(" P ", " τ ", " hτ "; " part ")" =>
  MeasurableFinpartition.dynamicalEntropy P τ hτ part

open scoped ProbabilityTheory

-- Proof sketch: unfold `dynamicalEntropy`; by definition it is the infimum of the normalized block
-- entropies of the joined partitions.
/-- The partition dynamical entropy is the infimum of the normalized entropies of the joined block
partitions. -/
theorem dynamicalEntropy_def (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) (part : MeasurableFinpartition Ω) :
    h(P, τ, hτ; part) =
      sInf (Set.range fun n : ℕ+ ↦
        (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹)) :=
  rfl

end MeasurableFinpartition

/-- The Kolmogorov–Sinai entropy of a measurable self-map `τ` on a probability space with
law `P` is the supremum of the entropy rates over all finite measurable partitions. -/
noncomputable def kolmogorov_sinai_entropy (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) : EReal :=
  sSup (Set.range fun part : MeasurableFinpartition Ω ↦
    part.dynamicalEntropy P τ hτ)

scoped[ProbabilityTheory] notation "h(" P ", " τ ", " hτ ")" =>
  kolmogorov_sinai_entropy P τ hτ

open scoped ProbabilityTheory

-- Proof sketch: unfold `kolmogorov_sinai_entropy`; the definition is exactly the supremum of the
-- entropy rates of all finite measurable partitions.
/-- The Kolmogorov--Sinai entropy is the supremum of the entropy rates of finite measurable
partitions. -/
theorem kolmogorov_sinai_entropy_def (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) :
    h(P, τ, hτ) =
      sSup (Set.range fun part : MeasurableFinpartition Ω ↦
        h(P, τ, hτ; part)) :=
  rfl

open Function

namespace MeasurableFinpartition

/-- The dynamical entropy of every finite measurable partition is bounded above by
the Kolmogorov–Sinai entropy, the supremum over all such partitions. -/
theorem dynamicalEntropy_le_kolmogorovSinai
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) (part : MeasurableFinpartition Ω) :
    h(P, τ, hτ; part) ≤ h(P, τ, hτ) := by
  -- Proof comment: the Kolmogorov--Sinai entropy is the supremum over all finite measurable
  -- partitions, so the chosen partition contributes one admissible term.
  rw [kolmogorov_sinai_entropy_def]
  exact le_sSup (Set.mem_range.mpr ⟨part, rfl⟩)

/-- Pushing a probability measure forward along a composition gives the
pmf pushforward of the intermediate law. -/
private theorem toPMF_eq_map_of_comp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (f : Ω → α) (hf : Measurable f) (g : α → β) (hg : Measurable g) :
    Measure.toPMF (Measure.map (g ∘ f) P)
        (h := Measure.isProbabilityMeasure_map (hg.comp hf).aemeasurable) =
      PMF.map g (Measure.toPMF (Measure.map f P)
        (h := Measure.isProbabilityMeasure_map hf.aemeasurable)) := by
  apply PMF.toMeasure_injective
  rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ hg, Measure.toPMF_toMeasure,
    Measure.map_map hg hf]

/-- The partition entropy of `MeasurableFinpartition.ofSimpleFunc g`
is exactly the Shannon entropy of the law of `g`. -/
theorem partitionEntropy_ofSimpleFunc_eq_entropy_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] [Finite α]
    (g : SimpleFunc Ω α) :
    (ofSimpleFunc g).partitionEntropy P =
      entropy (Measure.toPMF (Measure.map g P)
        (h := Measure.isProbabilityMeasure_map g.measurable.aemeasurable)) := by
  let q := ofSimpleFunc g
  let Φ := ofSimpleFuncFiberValue g
  have hfactor : (g : Ω → α) = Φ ∘ q.toSimpleFunc :=
    simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g
  have hmap :
      Measure.toPMF (Measure.map g P)
          (h := Measure.isProbabilityMeasure_map g.measurable.aemeasurable) =
        PMF.map Φ (q.toPMF P) := by
    apply PMF.toMeasure_injective
    rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    unfold toPMF
    rw [Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete q.toSimpleFunc.measurable,
      ← hfactor]
  calc
    (ofSimpleFunc g).partitionEntropy P = entropy (q.toPMF P) := rfl
    _ = entropy (PMF.map Φ (q.toPMF P)) :=
      (PMF.entropy_map_eq_of_injective _ _ (ofSimpleFuncFiberValue_injective g)).symm
    _ = _ := by rw [hmap]

/-- The block entropy of a partition coming from a finite-valued simple
function is the Shannon entropy of the corresponding block-value law. -/
theorem blockPartitionEntropy_ofSimpleFunc_eq_entropy_valueBlockLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {τ : Ω → Ω} (hτ : Measurable τ) {α : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (g : SimpleFunc Ω α) (n : ℕ+) :
    let f := fun ω : Ω ↦ fun i : Fin n ↦ g ((τ^[i]) ω)
    ((ofSimpleFunc g).block τ hτ n).partitionEntropy μ =
      entropy (Measure.toPMF (Measure.map f μ) (h := Measure.isProbabilityMeasure_map
        (Measurable.of_eval (f := f) fun i ↦
          g.measurable.comp (hτ.iterate i)).aemeasurable)) := by
  let part := ofSimpleFunc g
  let code := blockCode τ hτ part n
  let Φ : (Fin n → part.parts) → (Fin n → α) := fun s i ↦ ofSimpleFuncFiberValue g (s i)
  have hΦ : Function.Injective Φ := by
    intro s t hst
    funext i
    exact ofSimpleFuncFiberValue_injective g (congrFun hst i)
  have hcode : (fun ω : Ω ↦ fun i : Fin n ↦ g ((τ^[i]) ω)) = Φ ∘ code := by
    funext ω i
    exact congrFun (simpleFunc_eq_ofSimpleFuncFiberValue_comp_toSimpleFunc g) ((τ^[i]) ω)
  let p := Measure.toPMF (Measure.map code μ)
    (h := Measure.isProbabilityMeasure_map code.measurable.aemeasurable)
  change (part.block τ hτ n).partitionEntropy μ = entropy (Measure.toPMF _ (h := _))
  calc
    (part.block τ hτ n).partitionEntropy μ = entropy p :=
      partitionEntropy_ofSimpleFunc_eq_entropy_law μ code
    _ = entropy (PMF.map Φ p) := (PMF.entropy_map_eq_of_injective _ _ hΦ).symm
    _ = _ := by
      congr 1
      apply PMF.toMeasure_injective
      rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, Measure.toPMF_toMeasure]
      rw [Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete code.measurable, ← hcode]

/-- Once `τ^[N] = id`, every longer block code factors through the
first `N` coordinates, because later coordinates are periodic repetitions of the first period. -/
private theorem blockFactor_of_periodicIterate
    {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω}
    (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    {N : ℕ+} (hIter : (τ^[N]) = id) (n : ℕ+) :
    ∃ Φ : (part.block τ hτ N).parts → (part.block τ hτ n).parts,
      ((part.block τ hτ n).toSimpleFunc : Ω → (part.block τ hτ n).parts) =
        fun ω ↦ Φ ((part.block τ hτ N).toSimpleFunc ω) := by
  have hperiodicCoord :
      ∀ (ω : Ω) (i : Fin n),
        blockCode τ hτ part n ω i =
          blockCode τ hτ part N ω ⟨(i : ℕ) % N, Nat.mod_lt _ N.pos⟩ := by
    intro ω i
    let m : ℕ := (i : ℕ) / N
    have hmul : (τ^[N * m]) = id := by
      -- Proof comment: any multiple of the period acts trivially by iterating the identity map.
      calc
        (τ^[N * m]) = (τ^[N])^[m] := by rw [Function.iterate_mul]
        _ = id^[m] := by rw [hIter]
        _ = id := by simp
    have hsplit : (i : ℕ) = (i : ℕ) % N + N * m := by
      simpa [m] using (Nat.mod_add_div (i : ℕ) N).symm
    -- Proof comment: reduce the `i`-th coordinate to the `(i % N)`-th coordinate by splitting the
    -- iterate into one period block and a multiple of the period.
    have hsplit_apply : (τ^[i]) ω = (τ^[(i : ℕ) % N + N * m]) ω := by
      simpa using congrArg (fun k : ℕ ↦ (τ^[k]) ω) hsplit
    have hiter_eq : (τ^[i]) ω = (τ^[(i : ℕ) % N]) ω := by
      calc
        (τ^[i]) ω = (τ^[(i : ℕ) % N + N * m]) ω := hsplit_apply
        _ = (τ^[(i : ℕ) % N]) ((τ^[N * m]) ω) := by rw [Function.iterate_add_apply]
        _ = (τ^[(i : ℕ) % N]) ω := by simpa [hmul]
    exact congrArg part.toSimpleFunc hiter_eq
  have hmono :
      ∀ {A : (part.block τ hτ N).parts} {ω ω' : Ω},
        ω ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) →
        ω' ∈ (((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) →
        blockCode τ hτ part n ω = blockCode τ hτ part n ω' := by
    intro A ω ω' hω hω'
    have hsame :
        (part.block τ hτ N).toSimpleFunc ω = (part.block τ hτ N).toSimpleFunc ω' :=
      ((mem_atom_iff_toSimpleFunc_eq _).1 hω).trans
        ((mem_atom_iff_toSimpleFunc_eq _).1 hω').symm
    have hprefix :
        blockCode τ hτ part N ω = blockCode τ hτ part N ω' :=
      (blockCode_eq_iff_toSimpleFunc_block_eq hτ part N).mpr hsame
    -- Proof comment: on one `N`-block atom, the `N`-prefix code agrees, and every longer
    -- coordinate is just the corresponding periodic reduction of one of those first `N`
    -- coordinates.
    funext i
    calc
      blockCode τ hτ part n ω i =
          blockCode τ hτ part N ω ⟨(i : ℕ) % N, Nat.mod_lt _ N.pos⟩ :=
        hperiodicCoord ω i
      _ = blockCode τ hτ part N ω' ⟨(i : ℕ) % N, Nat.mod_lt _ N.pos⟩ := by
          simpa using congrArg
            (fun w : Fin N → part.parts ↦ w ⟨(i : ℕ) % N, Nat.mod_lt _ N.pos⟩) hprefix
      _ = blockCode τ hτ part n ω' i := (hperiodicCoord ω' i).symm
  -- Proof comment: once the transparent `n`-block code is monochromatic on the `N`-block atoms,
  -- it factors through the owner `N`-block partition.
  exact exists_atomCode_factor_of_constantOnAtoms
    (part.block τ hτ N) (blockCode τ hτ part n) hmono

/-- A positive iterate identity bounds all block entropies along
multiples of the period by the fixed period block entropy, so the normalized block entropies have
infimum `0`. -/
theorem dynamicalEntropy_eq_zero_of_iterate_eq_id
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) (part : MeasurableFinpartition Ω)
    {N : ℕ} (hN : 0 < N) (hIter : (τ^[N]) = id) :
    h(P, τ, hτ; part) = 0 := by
  classical
  let N' : ℕ+ := ⟨N, hN⟩
  let S : Set EReal :=
    Set.range fun n : ℕ+ ↦
      (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹)
  rw [MeasurableFinpartition.dynamicalEntropy_def]
  change sInf S = 0
  let C : ℝ := max 1 (Fintype.card (part.block τ hτ N').parts : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hterm_nonneg :
      ∀ a ∈ S, 0 ≤ a := by
    rintro _ ⟨n, rfl⟩
    -- Proof comment: both the block entropy and the normalization factor are nonnegative.
    refine mul_nonneg ?_ ?_
    · simpa [MeasurableFinpartition.partitionEntropy_def] using
        entropy_nonneg ((part.block τ hτ n).toPMF P)
    · positivity
  have hcard_upper (n : ℕ+) :
      Nat.card (part.block τ hτ n).parts ≤ Nat.card (part.block τ hτ N').parts := by
    rcases blockFactor_of_periodicIterate hτ part (N := N') (by simpa [N'] using hIter) n with
      ⟨Φ, hΦ⟩
    refine Nat.card_le_card_of_surjective Φ ?_
    intro A
    have hA_nonempty :
        ((((A.1 : Subtype (MeasurableSet : Set Ω → Prop)) : Set Ω)) : Set Ω).Nonempty := by
      by_contra hA_nonempty
      apply (part.block τ hτ n).ne_bot A.2
      ext ω
      simp [Set.not_nonempty_iff_eq_empty.mp hA_nonempty]
    rcases hA_nonempty with ⟨ω, hω⟩
    refine ⟨(part.block τ hτ N').toSimpleFunc ω, ?_⟩
    have hcode : (part.block τ hτ n).toSimpleFunc ω = A :=
      (mem_atom_iff_toSimpleFunc_eq (part.block τ hτ n)).mp hω
    have himage :
        (part.block τ hτ n).toSimpleFunc ω =
          Φ ((part.block τ hτ N').toSimpleFunc ω) :=
      congrArg (fun f : Ω → (part.block τ hτ n).parts ↦ f ω) hΦ
    exact himage.symm.trans hcode
  have hterm_upper (n : ℕ+) :
      (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) ≤
        (C : EReal) * (((n : ℕ) : EReal)⁻¹) := by
    have hpart_upper : (part.block τ hτ n).partitionEntropy P ≤ (C : EReal) := by
      rw [MeasurableFinpartition.partitionEntropy_def]
      calc
        entropy ((part.block τ hτ n).toPMF P) ≤
            Real.log (Fintype.card (part.block τ hτ n).parts) := entropy_le_log_card _
        _ ≤ (Fintype.card (part.block τ hτ n).parts : ℝ) := by
            exact_mod_cast Real.log_le_self
              (show 0 ≤ (Fintype.card (part.block τ hτ n).parts : ℝ) by positivity)
        _ = (Nat.card (part.block τ hτ n).parts : ℝ) := by
            rw [← Nat.card_eq_fintype_card]
        _ ≤ (Nat.card (part.block τ hτ N').parts : ℝ) := by
            exact_mod_cast hcard_upper n
        _ = (Fintype.card (part.block τ hτ N').parts : ℝ) := by
            rw [Nat.card_eq_fintype_card]
        _ ≤ C := by
            dsimp [C]
            exact_mod_cast
              (le_max_right (1 : ℝ) (Fintype.card (part.block τ hτ N').parts : ℝ))
    exact mul_le_mul_of_nonneg_right hpart_upper (by positivity)
  have hsmall_term :
      ∀ w, 0 < w → ∃ a ∈ S, a < w := by
    intro w hw
    by_cases hw_top : w = ⊤
    · refine ⟨(part.block τ hτ (1 : ℕ+)).partitionEntropy P * (((1 : ℕ) : EReal)⁻¹),
        ?_, ?_⟩
      · exact Set.mem_range.mpr ⟨(1 : ℕ+), rfl⟩
      · have hfinite : (C : EReal) * (((1 : ℕ) : EReal)⁻¹) < ⊤ := by
          simp
        simpa [hw_top] using lt_of_le_of_lt (hterm_upper (1 : ℕ+)) hfinite
    · have hw_bot : w ≠ ⊥ := by
        exact ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) hw.le)
      have hw_real_pos : 0 < w.toReal := EReal.toReal_pos hw hw_top
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < w.toReal / C by
        exact div_pos hw_real_pos hC_pos)
      let n : ℕ+ := ⟨m + 1, Nat.succ_pos _⟩
      refine ⟨(part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹),
        Set.mem_range.mpr ⟨n, rfl⟩, ?_⟩
      have hreal_bound : C * (1 / (n : ℝ)) < w.toReal := by
        have hm' : C * (1 / (m + 1 : ℝ)) < w.toReal := by
          calc
            C * (1 / (m + 1 : ℝ)) < C * (w.toReal / C) := by
              exact mul_lt_mul_of_pos_left hm hC_pos
            _ = w.toReal := by
              field_simp [hC_pos.ne']
        simpa [n] using hm'
      have hbound_eq :
          (C : EReal) * (((n : ℕ) : EReal)⁻¹) =
            ((C * (1 / (n : ℝ)) : ℝ) : EReal) := by
        have hnat_inv :
            (((n : ℕ) : EReal)⁻¹) = ((((n : ℝ))⁻¹ : ℝ) : EReal) := by
          rw [show ((n : ℕ) : EReal) = ((n : ℝ) : EReal) by norm_num]
          rw [← EReal.coe_inv (n : ℝ)]
        calc
          (C : EReal) * (((n : ℕ) : EReal)⁻¹) =
              (C : EReal) * ((((n : ℝ))⁻¹ : ℝ) : EReal) := by
                rw [hnat_inv]
          _ = ((C * ((n : ℝ)⁻¹) : ℝ) : EReal) := by
                rw [← EReal.coe_mul]
          _ = ((C * (1 / (n : ℝ)) : ℝ) : EReal) := by
                simp [one_div]
      have hbound_lt_w :
          (C : EReal) * (((n : ℕ) : EReal)⁻¹) < w := by
        rw [hbound_eq, ← EReal.coe_toReal hw_top hw_bot]
        exact_mod_cast hreal_bound
      exact lt_of_le_of_lt (hterm_upper n) hbound_lt_w
  -- Proof comment: the normalized block-entropy range has infimum `0` because the finite
  -- `N`-block cardinality bound forces all normalized terms to become arbitrarily small.
  exact sInf_eq_of_forall_ge_of_forall_gt_exists_lt hterm_nonneg hsmall_term

/-- If the coding of `q` factors through the coding of `r`, then the
induced pmf of `q` is the corresponding pushforward of the pmf induced by `r`. -/
theorem toPMF_eq_map_of_toSimpleFuncFactor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {q r : MeasurableFinpartition Ω} (Φ : r.parts → q.parts)
    (hΦ : (q.toSimpleFunc : Ω → q.parts) = fun ω ↦ Φ (r.toSimpleFunc ω)) :
    q.toPMF P = PMF.map Φ (r.toPMF P) := by
  have h := toPMF_eq_map_of_comp P r.toSimpleFunc r.toSimpleFunc.measurable Φ
    Measurable.of_discrete
  refine (PMF.toMeasure_injective ?_).trans h
  unfold toPMF
  rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure]
  exact congrArg (fun f : Ω → q.parts ↦ P.map f) hΦ

/-- A partition that factors through another finite measurable partition
cannot have larger one-step entropy. -/
theorem partitionEntropy_le_of_toSimpleFuncFactor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {q r : MeasurableFinpartition Ω} (Φ : r.parts → q.parts)
    (hΦ : (q.toSimpleFunc : Ω → q.parts) = fun ω ↦ Φ (r.toSimpleFunc ω)) :
    q.partitionEntropy P ≤ r.partitionEntropy P := by
  -- Proof comment: rewrite the smaller partition law as a deterministic pushforward of the larger
  -- partition law and apply entropy monotonicity under `PMF.map`.
  calc
    q.partitionEntropy P = entropy (PMF.map Φ (r.toPMF P)) := by
      rw [MeasurableFinpartition.partitionEntropy_def, toPMF_eq_map_of_toSimpleFuncFactor P Φ hΦ]
    _ ≤ entropy (r.toPMF P) := PMF.entropy_map_le (r.toPMF P) Φ
    _ = r.partitionEntropy P := by
      rw [MeasurableFinpartition.partitionEntropy_def]

/-- Every normalized block term bounds the dynamical entropy of a fixed
finite measurable partition from above. -/
theorem dynamicalEntropy_le_blockTerm
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Ω) (hτ : Measurable τ) (part : MeasurableFinpartition Ω) (n : ℕ+) :
    h(P, τ, hτ; part) ≤
      (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) := by
  -- Proof comment: expose the chosen normalized block entropy as one element of the infimum
  -- range defining `h(P, τ, hτ; part)`.
  rw [MeasurableFinpartition.dynamicalEntropy_def]
  exact sInf_le (Set.mem_range.mpr ⟨n, rfl⟩)

end MeasurableFinpartition

namespace MeasurableFinpartition

/-- On a finite measurable probability space with measurable singletons, the Shannon entropy
of any finite measurable partition is bounded by the Shannon entropy of the state law. -/
theorem partitionEntropy_le_entropy_toPMF
    [MeasurableSingletonClass Ω] [Finite Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (part : MeasurableFinpartition Ω) :
    part.partitionEntropy P ≤ entropy P.toPMF := by
  have htoPMF : part.toPMF P = PMF.map part.toSimpleFunc P.toPMF := by
    apply PMF.toMeasure_injective
    unfold toPMF
    rw [Measure.toPMF_toMeasure,
      ← PMF.toMeasure_map (f := part.toSimpleFunc) (p := P.toPMF) part.toSimpleFunc.measurable,
      Measure.toPMF_toMeasure]
  rw [partitionEntropy_def, htoPMF]
  exact PMF.entropy_map_le P.toPMF part.toSimpleFunc

/-- On a finite probability space with measurable singletons, the dynamical entropy of any
finite measurable partition under a measurable self-map is zero. The block entropies are
uniformly bounded and the reciprocal block length tends to zero. -/
theorem dynamicalEntropy_eq_zero_of_finite
    [MeasurableSingletonClass Ω] [Finite Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : Ω → Ω) (hτ : Measurable τ)
    (part : MeasurableFinpartition Ω) :
    h(P, τ, hτ; part) = 0 := by
  let S : Set EReal :=
    Set.range fun n : ℕ+ ↦
      (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹)
  rw [MeasurableFinpartition.dynamicalEntropy_def]
  change sInf S = 0
  let C : ℝ := max 1 (Real.log (Nat.card Ω))
  have hC_pos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.log (Nat.card Ω)))
  have hterm_nonneg :
      ∀ a ∈ S, 0 ≤ a := by
    rintro _ ⟨n, rfl⟩
    -- Both the block entropy and the normalization factor are nonnegative.
    refine mul_nonneg ?_ ?_
    · simpa [MeasurableFinpartition.partitionEntropy_def] using
        entropy_nonneg ((part.block τ hτ n).toPMF P)
    · positivity
  have hstate_upper : entropy P.toPMF ≤ (C : EReal) := by
    -- Local instance justification (proof-local temporary data): entropy_le_log_card requires a Fintype enumeration of the finite state space.
    letI : Fintype Ω := Fintype.ofFinite Ω
    rw [show C = max 1 (Real.log (Fintype.card Ω)) by simp [C, Nat.card_eq_fintype_card]]
    exact (entropy_le_log_card P.toPMF).trans (by
      exact_mod_cast (le_max_right 1 (Real.log (Fintype.card Ω))))
  have hterm_upper (n : ℕ+) :
      (part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹) ≤
        (C : EReal) * (((n : ℕ) : EReal)⁻¹) := by
    have hpart_upper : (part.block τ hτ n).partitionEntropy P ≤ (C : EReal) := by
      exact (partitionEntropy_le_entropy_toPMF P (part.block τ hτ n)).trans
        hstate_upper
    -- Multiply the uniform entropy bound by the nonnegative factor `1 / n`.
    exact mul_le_mul_of_nonneg_right hpart_upper (by positivity)
  have hsmall_term :
      ∀ w, 0 < w → ∃ a ∈ S, a < w := by
    intro w hw
    by_cases hw_top : w = ⊤
    · refine ⟨(part.block τ hτ (1 : ℕ+)).partitionEntropy P * (((1 : ℕ) : EReal)⁻¹), ?_, ?_⟩
      · exact Set.mem_range.mpr ⟨(1 : ℕ+), rfl⟩
      · have hfinite : (C : EReal) * (((1 : ℕ) : EReal)⁻¹) < ⊤ := by
          simp
        simpa [hw_top] using lt_of_le_of_lt (hterm_upper (1 : ℕ+)) hfinite
    · have hw_bot : w ≠ ⊥ := by
        exact ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) hw.le)
      have hw_real_pos : 0 < w.toReal := EReal.toReal_pos hw hw_top
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < w.toReal / C by
        exact div_pos hw_real_pos hC_pos)
      let n : ℕ+ := ⟨m + 1, Nat.succ_pos _⟩
      refine ⟨(part.block τ hτ n).partitionEntropy P * (((n : ℕ) : EReal)⁻¹),
        Set.mem_range.mpr ⟨n, rfl⟩, ?_⟩
      have hreal_bound : C * (1 / (n : ℝ)) < w.toReal := by
        have hm' : C * (1 / (m + 1 : ℝ)) < w.toReal := by
          calc
            C * (1 / (m + 1 : ℝ)) < C * (w.toReal / C) := by
              exact mul_lt_mul_of_pos_left hm hC_pos
            _ = w.toReal := by
              field_simp [hC_pos.ne']
        simpa [n] using hm'
      have hbound_eq :
          (C : EReal) * (((n : ℕ) : EReal)⁻¹) =
            ((C * (1 / (n : ℝ)) : ℝ) : EReal) := by
        have hnat_inv :
            (((n : ℕ) : EReal)⁻¹) = ((((n : ℝ))⁻¹ : ℝ) : EReal) := by
          rw [show ((n : ℕ) : EReal) = ((n : ℝ) : EReal) by norm_num]
          rw [← EReal.coe_inv (n : ℝ)]
        calc
          (C : EReal) * (((n : ℕ) : EReal)⁻¹) =
              (C : EReal) * ((((n : ℝ))⁻¹ : ℝ) : EReal) := by
                rw [hnat_inv]
          _ = ((C * ((n : ℝ)⁻¹) : ℝ) : EReal) := by
                rw [← EReal.coe_mul]
          _ = ((C * (1 / (n : ℝ)) : ℝ) : EReal) := by
                simp [one_div]
      have hbound_lt_w :
          (C : EReal) * (((n : ℕ) : EReal)⁻¹) < w := by
        rw [hbound_eq, ← EReal.coe_toReal hw_top hw_bot]
        exact_mod_cast hreal_bound
      exact lt_of_le_of_lt (hterm_upper n) hbound_lt_w
  -- The normalized block-entropy range has infimum `0` by the standard `sInf` criterion.
  exact sInf_eq_of_forall_ge_of_forall_gt_exists_lt hterm_nonneg hsmall_term

end MeasurableFinpartition

/-- Every measurable self-map of a finite probability space with measurable singletons
has zero Kolmogorov–Sinai entropy. -/
theorem kolmogorovSinaiEntropy_eq_zero_of_finite
    [MeasurableSingletonClass Ω] [Finite Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : Ω → Ω) (hτ : Measurable τ) :
    h(P, τ, hτ) = 0 := by
  rw [kolmogorov_sinai_entropy_def]
  refine le_antisymm ?_ ?_
  · -- Every competing partition has zero dynamical entropy by the finite-state lemma above.
    refine sSup_le ?_
    rintro _ ⟨part, rfl⟩
    simpa using (MeasurableFinpartition.dynamicalEntropy_eq_zero_of_finite P τ hτ part).le
  · let trivialPart : MeasurableFinpartition Ω :=
        MeasurableFinpartition.ofSimpleFunc (SimpleFunc.const Ω ())
    have htrivial :
        h(P, τ, hτ; trivialPart) = 0 :=
      MeasurableFinpartition.dynamicalEntropy_eq_zero_of_finite P τ hτ trivialPart
    -- The one-atom partition supplies an explicit `0` in the defining supremum range.
    simpa [htrivial] using
      (le_sSup (Set.mem_range.mpr ⟨trivialPart, rfl⟩) :
        h(P, τ, hτ; trivialPart) ≤
          sSup (Set.range fun part : MeasurableFinpartition Ω ↦ h(P, τ, hτ; part)))
