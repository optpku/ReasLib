/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.BoundedlyFiniteVague
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Probability laws of boundedly finite measures

On a locally compact Polish Hausdorff space, a probability law on boundedly
finite measures is determined by the joint laws of finite tuples of
integrals against nonnegative compactly supported continuous functions.
It is also determined by the joint laws of evaluations on finite families
of pairwise disjoint bounded Borel sets. The disjoint-set criterion
recovers arbitrary finite tuples of evaluations by partitioning the union
into disjoint membership cells.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

universe u

namespace BoundedlyFiniteMeasure

variable {E : Type u} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [LocallyCompactSpace E]
variable {n : ℕ}

/-- The finite tuple of integrals of a measure against nonnegative compactly supported continuous
test functions. -/
@[expose] def integralTuple
    (fs : Fin n → CompactlySupportedContinuousMap E NNReal) :
    BoundedlyFiniteMeasure E → Fin n → ℝ :=
  fun μ i ↦ BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ

-- Proof sketch: unfold `integralTuple` and evaluate the resulting function at
-- the chosen index.
/-- Evaluating the integral tuple at a coordinate returns the corresponding nonnegative test
integral. -/
theorem integralTuple_apply
    (fs : Fin n → CompactlySupportedContinuousMap E NNReal)
    (μ : BoundedlyFiniteMeasure E) (i : Fin n) :
    integralTuple fs μ i =
      BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
  -- Proof comment: this is just the defining value of the tuple function at coordinate `i`.
  rfl

/-- The finite tuple of evaluations of a measure on an arbitrary family of sets. -/
@[expose] def evalTuple (As : Fin n → Set E) :
    BoundedlyFiniteMeasure E → Fin n → ENNReal :=
  fun μ i ↦ (μ : Measure E) (As i)

-- Proof sketch: unfold `evalTuple` and read off the `i`-th coordinate.
/-- Evaluating the set tuple at a coordinate returns the measure of the corresponding set. -/
theorem evalTuple_apply (As : Fin n → Set E)
    (μ : BoundedlyFiniteMeasure E) (i : Fin n) :
    evalTuple As μ i = (μ : Measure E) (As i) := by
  -- Proof comment: unfold the tuple map and read off the `i`-th coordinate.
  rfl

/-- Finite tuples of nonnegative compactly supported continuous test integrals are measurable. -/
theorem measurable_integralTuple
    {m : ℕ} (fs : Fin m → CompactlySupportedContinuousMap E NNReal) :
    Measurable (integralTuple fs) := by
  -- Proof comment: each coordinate is a measurable nonnegative vague integral.
  exact Measurable.of_eval fun i ↦ measurable_nonnegativeVagueIntegral (fs i)

omit [BorelSpace E] [LocallyCompactSpace E] in
/-- Finite tuples of evaluations on bounded measurable sets are measurable. -/
theorem measurable_evalTuple
    {m : ℕ} (As : Fin m → Set E) (hA : ∀ i, MeasurableSet (As i))
    (hA_bdd : ∀ i, Bornology.IsBounded (As i)) :
    Measurable (evalTuple As) := by
  -- Proof comment: each coordinate is one bounded-set evaluation map.
  exact Measurable.of_eval fun i ↦ measurable_apply_of_isBounded (As i) (hA i) (hA_bdd i)

section Law

variable [PolishSpace E] [T2Space E]

/-- Bounded measurable subsets of `E`. -/
private abbrev BoundedSet :=
  {A : Set E // MeasurableSet A ∧ Bornology.IsBounded A}

/-- The full family of nonnegative test-integral coordinates. -/
private def integralFamily :
    BoundedlyFiniteMeasure E → CompactlySupportedContinuousMap E NNReal → ℝ :=
  fun μ f ↦ BoundedlyFiniteMeasure.nonnegativeVagueIntegral f μ

/-- The full family of bounded-set evaluation coordinates. -/
private def evalFamily :
    BoundedlyFiniteMeasure E → BoundedSet (E := E) → ENNReal :=
  fun μ A ↦ (μ : Measure E) A.1

/-- The full integral family is measurable coordinatewise. -/
private theorem measurable_integralFamily :
    Measurable (integralFamily (E := E)) := by
  -- Proof comment: product measurability reduces to measurability of each test integral.
  exact Measurable.of_eval fun f ↦ measurable_nonnegativeVagueIntegral f

/-- The full bounded-set evaluation family is measurable coordinatewise. -/
private theorem measurable_evalFamily :
    Measurable (evalFamily (E := E)) := by
  -- Proof comment: each coordinate is one of the defining measurable bounded-set evaluations.
  exact Measurable.of_eval fun A ↦ measurable_apply_of_isBounded A.1 A.2.1 A.2.2

/-- The nonnegative-vague-integral sigma-algebra is the pullback of the
product sigma-algebra along the full integral family. -/
private theorem integralSpace_eq_comap :
    nonnegativeCompactlySupportedContinuousIntegralMeasurableSpace E =
      MeasurableSpace.comap
        (integralFamily (E := E))
        (inferInstance :
          MeasurableSpace (CompactlySupportedContinuousMap E NNReal → ℝ)) := by
  -- Proof comment: the product sigma-algebra is the supremum of the coordinate sigma-algebras.
  rw [nonnegativeCompactlySupportedContinuousIntegralMeasurableSpace, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  refine iSup_congr fun f => ?_
  rw [MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (BoundedlyFiniteMeasure.nonnegativeVagueIntegral f) (borel ℝ) =
    MeasurableSpace.comap
      (fun μ : BoundedlyFiniteMeasure E ↦
        BoundedlyFiniteMeasure.nonnegativeVagueIntegral f μ)
      Real.measurableSpace
  rfl

/-- The random-measure sigma-algebra is the pullback of the product
sigma-algebra along the full bounded-set evaluation family. -/
private theorem evalSpace_eq_comap :
    randomMeasureMeasurableSpace E =
      MeasurableSpace.comap
        (evalFamily (E := E))
        (inferInstance : MeasurableSpace (BoundedSet (E := E) → ENNReal)) := by
  -- Proof comment: this is the defining supremum formula rewritten as a product-space comap.
  rw [randomMeasureMeasurableSpace_def, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    intro A
    refine iSup_le ?_
    intro hA
    refine iSup_le ?_
    intro hA_bdd
    refine le_iSup_of_le ⟨A, hA, hA_bdd⟩ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  · refine iSup_le ?_
    intro A
    rcases A with ⟨A, hA, hA_bdd⟩
    exact le_iSup_of_le A <| le_iSup_of_le hA <| le_iSup_of_le hA_bdd <| by
      rw [MeasurableSpace.comap_comp]
      rfl

/-- A probability law on a pullback product sigma-algebra is determined
by its pushforward along the full coordinate family. -/
private theorem law_eq_of_comap
    {Ω : Type*} {ι : Type*} {α : ι → Type*} [mΩ : MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P Q : ProbabilityMeasure Ω} {X : Ω → ∀ i, α i}
    (hX :
      mΩ =
        MeasurableSpace.comap X (inferInstance : MeasurableSpace ((i : ι) → α i)))
    (hmap : (P : Measure Ω).map X = (Q : Measure Ω).map X) :
    P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  have hXm : Measurable X := Measurable.of_comap_le hX.ge
  refine Measure.ext fun s hs ↦ ?_
  have hs' : MeasurableSet[MeasurableSpace.comap X inferInstance] s := hX ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply hXm ht, hmap, Measure.map_apply hXm ht]

/-- Reindexing a finite tuple of test functions identifies it with the
restriction of the full integral family to that finite set. -/
private theorem restrict_integralFamily
    (I : Finset (CompactlySupportedContinuousMap E NNReal)) :
    let e : Fin I.card ≃ I :=
      (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
    let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
    es ∘ integralTuple
      (fun i ↦ ((e i : I) : CompactlySupportedContinuousMap E NNReal)) =
      fun μ : BoundedlyFiniteMeasure E ↦
        I.restrict (integralFamily (E := E) μ) := by
  classical
  let e : Fin I.card ≃ I :=
    (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
  let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
  have hcomp :
      es ∘ integralTuple
        (fun i ↦ ((e i : I) : CompactlySupportedContinuousMap E NNReal)) =
        fun μ : BoundedlyFiniteMeasure E ↦
          I.restrict (integralFamily (E := E) μ) := by
    funext μ
    ext i
    -- Proof comment: `piCongrLeft` only reindexes the same coordinate tuple.
    have hcoord :
        es (integralTuple
            (fun i ↦ ((e i : I) : CompactlySupportedContinuousMap E NNReal)) μ) i =
          integralTuple
            (fun i ↦ ((e i : I) : CompactlySupportedContinuousMap E NNReal)) μ (e.symm i) := by
      simpa only [es, Equiv.apply_symm_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ)
          (integralTuple
            (fun i ↦ ((e i : I) : CompactlySupportedContinuousMap E NNReal)) μ)
          (e.symm i))
    simpa [integralTuple, integralFamily,
      Finset.restrict] using hcoord
  simpa [e, es] using hcomp

/-- Finite-dimensional equality of the nonnegative test-integral tuples
forces equality of the full product-space law of the integral family. -/
private theorem map_integrals_eq
    {P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E)}
    (h :
      ∀ n : ℕ, ∀ fs : Fin n → CompactlySupportedContinuousMap E NNReal,
        Measure.map (integralTuple fs) (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (integralTuple fs) (Q : Measure (BoundedlyFiniteMeasure E))) :
    Measure.map (integralFamily (E := E))
        (P : Measure (BoundedlyFiniteMeasure E)) =
      Measure.map (integralFamily (E := E))
        (Q : Measure (BoundedlyFiniteMeasure E)) := by
  classical
  have hrestrict :
      ∀ I : Finset (CompactlySupportedContinuousMap E NNReal),
        Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (integralFamily (E := E) μ))
            (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (integralFamily (E := E) μ))
            (Q : Measure (BoundedlyFiniteMeasure E)) := by
    intro I
    let e : Fin I.card ≃ I :=
      (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
    let es : (Fin I.card → ℝ) ≃ᵐ (I → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
    let fs : Fin I.card → CompactlySupportedContinuousMap E NNReal :=
      fun i ↦ ((e i : I) : CompactlySupportedContinuousMap E NNReal)
    have hcomp :
        es ∘ integralTuple fs =
          fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (integralFamily (E := E) μ) :=
      restrict_integralFamily (E := E) I
    have htuple :
        Measure.map (integralTuple fs) (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (integralTuple fs)
            (Q : Measure (BoundedlyFiniteMeasure E)) :=
      h I.card fs
    have hmeasTuple : Measurable (integralTuple fs) :=
      measurable_integralTuple fs
    -- Proof comment: rewrite the finite restriction as a reindexed tuple law, then use the
    -- assumed finite-dimensional equality.
    calc
      Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
          I.restrict (integralFamily (E := E) μ))
          (P : Measure (BoundedlyFiniteMeasure E))
          = (Measure.map (integralTuple fs)
              (P : Measure (BoundedlyFiniteMeasure E))).map es := by
              rw [← hcomp, Measure.map_map es.measurable hmeasTuple]
      _ = (Measure.map (integralTuple fs)
            (Q : Measure (BoundedlyFiniteMeasure E))).map es := by
            exact congrArg (fun m : Measure (Fin I.card → ℝ) ↦ m.map es) htuple
      _ = Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (integralFamily (E := E) μ))
            (Q : Measure (BoundedlyFiniteMeasure E)) := by
            rw [← hcomp, Measure.map_map es.measurable hmeasTuple]
  have hprojP :
      IsProjectiveLimit
        (Measure.map (integralFamily (E := E))
          (P : Measure (BoundedlyFiniteMeasure E)))
        (fun I : Finset (CompactlySupportedContinuousMap E NNReal) ↦
          Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (integralFamily (E := E) μ))
            (P : Measure (BoundedlyFiniteMeasure E))) := by
    -- Proof comment: the full coordinate law is the projective limit of its finite restrictions.
    exact ProbabilityTheory.isProjectiveLimit_map
      (P := (P : Measure (BoundedlyFiniteMeasure E)))
      (X := fun f (μ : BoundedlyFiniteMeasure E) ↦ integralFamily (E := E) μ f)
      measurable_integralFamily.aemeasurable
  have hprojQ :
      IsProjectiveLimit
        (Measure.map (integralFamily (E := E))
          (Q : Measure (BoundedlyFiniteMeasure E)))
        (fun I : Finset (CompactlySupportedContinuousMap E NNReal) ↦
          Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (integralFamily (E := E) μ))
            (Q : Measure (BoundedlyFiniteMeasure E))) := by
    -- Proof comment: the same projective-limit description holds for `Q`.
    exact ProbabilityTheory.isProjectiveLimit_map
      (P := (Q : Measure (BoundedlyFiniteMeasure E)))
      (X := fun f (μ : BoundedlyFiniteMeasure E) ↦ integralFamily (E := E) μ f)
      measurable_integralFamily.aemeasurable
  -- Proof comment: equality of all finite restrictions determines the full product-space law.
  simp_rw [hrestrict] at hprojP
  exact hprojP.unique hprojQ

/-- The membership-pattern cell of a finite bounded-set family records
exactly which sets contain a point. -/
private def patternCell {m : ℕ} (As : Fin m → BoundedSet (E := E))
    (s : Finset (Fin m)) : Set E :=
  {x | ∀ i, x ∈ (As i).1 ↔ i ∈ s}

/-- Every membership-pattern cell is measurable. -/
private theorem measurableSet_patternCell {m : ℕ}
    (As : Fin m → BoundedSet (E := E)) (s : Finset (Fin m)) :
    MeasurableSet (patternCell As s) := by
  have hrepr :
      patternCell As s =
        ⋂ i, if i ∈ s then (As i).1 else ((As i).1)ᶜ := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_iInter]
      intro i
      by_cases hi : i ∈ s
      · simpa [hi] using (hx i).2 hi
      · have hnotin : x ∉ (As i).1 := by
          intro hxi
          exact hi ((hx i).1 hxi)
        simpa [hi, Set.mem_compl_iff, hnotin]
    · intro hx
      have hx' : ∀ i, x ∈ if i ∈ s then (As i).1 else ((As i).1)ᶜ := by
        simpa [Set.mem_iInter] using hx
      intro i
      constructor
      · intro hxi
        by_cases hi : i ∈ s
        · exact hi
        · have hcompl : x ∈ ((As i).1)ᶜ := by
            simpa [hi] using hx' i
          exact False.elim (hcompl hxi)
      · intro hi
        simpa [hi] using hx' i
  -- Proof comment: once the cell is written as a finite intersection of measurable sets and
  -- complements, measurability is immediate.
  rw [hrepr]
  exact MeasurableSet.iInter fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [hi] using (As i).2.1
    · simpa [hi] using (As i).2.1.compl

/-- A cell for a nonempty membership pattern stays bounded because it lies in
one of the original bounded sets. -/
private theorem isBounded_patternCell {m : ℕ}
    (As : Fin m → BoundedSet (E := E)) {s : Finset (Fin m)} (hs : s.Nonempty) :
    Bornology.IsBounded (patternCell As s) := by
  rcases hs with ⟨i, hi⟩
  -- Proof comment: points in the cell satisfy the defining membership pattern, hence belong to
  -- `As i`.
  exact (As i).2.2.subset fun x hx ↦ (hx i).2 hi

/-- Distinct membership patterns define disjoint cells. -/
private theorem disjoint_patternCell {m : ℕ}
    (As : Fin m → BoundedSet (E := E)) {s t : Finset (Fin m)} (hst : s ≠ t) :
    Disjoint (patternCell As s) (patternCell As t) := by
  -- Proof comment: a point in both cells would induce the same membership pattern twice.
  refine Set.disjoint_left.2 fun x hsx htx ↦ ?_
  apply hst
  ext i
  constructor
  · intro hi
    exact (htx i).1 ((hsx i).2 hi)
  · intro hi
    exact (hsx i).1 ((htx i).2 hi)

/-- Reindexing a finite bounded-set tuple identifies it with the
restriction of the full bounded-set evaluation family. -/
private theorem restrict_evalFamily
    (I : Finset (BoundedSet (E := E))) :
    let e : Fin I.card ≃ I :=
      (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
    let es : (Fin I.card → ENNReal) ≃ᵐ (I → ENNReal) :=
      MeasurableEquiv.piCongrLeft (fun _ : I ↦ ENNReal) e
    es ∘ evalTuple
      (fun i ↦ (((e i : I) : BoundedSet (E := E)).1 : Set E)) =
      fun μ : BoundedlyFiniteMeasure E ↦
        I.restrict (evalFamily (E := E) μ) := by
  classical
  let e : Fin I.card ≃ I :=
    (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
  let es : (Fin I.card → ENNReal) ≃ᵐ (I → ENNReal) :=
    MeasurableEquiv.piCongrLeft (fun _ : I ↦ ENNReal) e
  have hcomp :
      es ∘ evalTuple
        (fun i ↦ (((e i : I) : BoundedSet (E := E)).1 : Set E)) =
        fun μ : BoundedlyFiniteMeasure E ↦
          I.restrict (evalFamily (E := E) μ) := by
    funext μ
    ext i
    -- Proof comment: this reindexes the evaluation tuple by the corresponding finite set of coordinates.
    have hcoord :
        es (evalTuple
            (fun i ↦ (((e i : I) : BoundedSet (E := E)).1 : Set E)) μ) i =
          evalTuple
            (fun i ↦ (((e i : I) : BoundedSet (E := E)).1 : Set E)) μ (e.symm i) := by
      simpa only [es, Equiv.apply_symm_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ENNReal)
          (evalTuple
            (fun i ↦ (((e i : I) : BoundedSet (E := E)).1 : Set E)) μ)
          (e.symm i))
    simpa [evalTuple, evalFamily,
      Finset.restrict] using hcoord
  simpa [e, es] using hcomp

/-- Any bounded-set tuple factors through the disjoint tuple of cells indexed by
nonempty membership patterns. -/
private theorem evalTuple_factor {m : ℕ}
    (As : Fin m → BoundedSet (E := E)) :
    ∃ k : ℕ, ∃ Bs : Fin k → BoundedSet (E := E),
      Pairwise (fun i j ↦ Disjoint ((Bs i).1 : Set E) ((Bs j).1 : Set E)) ∧
      ∃ collapse : (Fin k → ENNReal) → Fin m → ENNReal,
        Measurable collapse ∧
        ∀ μ : BoundedlyFiniteMeasure E,
          evalTuple (fun i ↦ (As i).1) μ =
            collapse (evalTuple (fun j ↦ (Bs j).1) μ) := by
  classical
  let patterns : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty)
  let k : ℕ := patterns.card
  let e : Fin k ≃ patterns :=
    (Fintype.equivFinOfCardEq (show Fintype.card patterns = patterns.card by simp)).symm
  have hpattern_nonempty :
      ∀ j : Fin k, (((e j : patterns) : Finset (Fin m))).Nonempty := by
    intro j
    exact (Finset.mem_filter.mp (show (((e j : patterns) : Finset (Fin m))) ∈ patterns from (e j).2)).2
  -- Proof comment: package each nonempty Boolean pattern cell as a bounded measurable set.
  let Bs : Fin k → BoundedSet (E := E) := fun j ↦
    ⟨patternCell As ((e j : patterns) : Finset (Fin m)),
      measurableSet_patternCell As ((e j : patterns) : Finset (Fin m)),
      isBounded_patternCell As (hpattern_nonempty j)⟩
  have hBs_pairwise :
      Pairwise (fun i j ↦ Disjoint (((Bs i).1 : Set E)) (((Bs j).1 : Set E))) := by
    intro i j hij
    have hpatterns_ne :
        (((e i : patterns) : Finset (Fin m))) ≠ (((e j : patterns) : Finset (Fin m))) := by
      intro hEq
      apply hij
      apply e.injective
      apply Subtype.ext
      simpa using hEq
    simpa [Bs] using disjoint_patternCell As hpatterns_ne
  -- Proof comment: collapse the disjoint pattern-cell coordinates back to the original bounded
  -- tuple by summing all cells whose pattern contains the chosen index.
  let supportIndices : Fin m → Finset (Fin k) := fun i ↦
    Finset.univ.filter (fun j : Fin k ↦ i ∈ (((e j : patterns) : Finset (Fin m))))
  let collapse : (Fin k → ENNReal) → Fin m → ENNReal := fun z i ↦
    Finset.sum (supportIndices i) fun j ↦ z j
  have hcollapse_meas : Measurable collapse := by
    -- Proof comment: each coordinate is a finite sum of measurable coordinate projections.
    exact Measurable.of_eval fun i ↦
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hfactor :
      ∀ μ : BoundedlyFiniteMeasure E,
        evalTuple (fun i ↦ (As i).1) μ =
          collapse (evalTuple (fun j ↦ (Bs j).1) μ) := by
    intro μ
    ext i
    let Si : Finset (Fin k) := supportIndices i
    have hSi_disjoint :
        Set.PairwiseDisjoint (↑Si : Set (Fin k)) (fun j ↦ (((Bs j).1 : Set E))) := by
      intro a ha b hb hab
      exact hBs_pairwise hab
    have hAs_union :
        (As i).1 = ⋃ j ∈ Si, (((Bs j).1 : Set E)) := by
      ext x
      constructor
      · intro hx
        let sx : Finset (Fin m) :=
          (Finset.univ : Finset (Fin m)).filter fun j ↦ x ∈ (As j).1
        have hi_sx : i ∈ sx := by
          simp [sx, hx]
        have hsx_mem_patterns : sx ∈ patterns := by
          refine Finset.mem_filter.2 ?_
          constructor
          · exact Finset.mem_powerset.2 (by intro j _; simp)
          · exact ⟨i, hi_sx⟩
        let p : patterns := ⟨sx, hsx_mem_patterns⟩
        have hxcell : x ∈ patternCell As sx := by
          intro j
          by_cases hj : x ∈ (As j).1
          · simp [sx, hj]
          · simp [sx, hj]
        have hxBs : x ∈ (((Bs (e.symm p)).1 : Set E)) := by
          simpa [Bs, p] using hxcell
        have hmemSi : e.symm p ∈ Si := by
          simp [Si, supportIndices, p, sx, hi_sx]
        exact Set.mem_biUnion hmemSi hxBs
      · intro hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨j, hj⟩
        rcases hj with ⟨hjSi, hxBj⟩
        have hi_pattern : i ∈ (((e j : patterns) : Finset (Fin m))) := by
          simp [Si, supportIndices] at hjSi
          exact hjSi
        have hxcell :
            x ∈ patternCell As (((e j : patterns) : Finset (Fin m))) := by
          simpa [Bs] using hxBj
        exact (hxcell i).2 hi_pattern
    -- Proof comment: each original set is the finite disjoint union of the cells whose pattern
    -- contains the chosen index, so the corresponding measure is the finite sum of those cells.
    calc
      evalTuple (fun j ↦ (As j).1) μ i = (μ : Measure E) ((As i).1) := by
        rfl
      _ = (μ : Measure E) (⋃ j ∈ Si, (((Bs j).1 : Set E))) := by
        rw [hAs_union]
      _ = Finset.sum Si (fun j ↦ (μ : Measure E) (((Bs j).1 : Set E))) := by
        rw [measure_biUnion_finset hSi_disjoint]
        intro j hj
        exact (Bs j).2.1
      _ = collapse (evalTuple (fun j ↦ (Bs j).1) μ) i := by
        simp [collapse, Si, supportIndices, evalTuple]
  exact ⟨k, Bs, hBs_pairwise, collapse, hcollapse_meas, hfactor⟩

/-- Equality of the pairwise-disjoint bounded-set tuple laws implies
equality of the law of any bounded-set tuple. -/
private theorem map_evalTuple_eq
    {P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E)}
    (h :
      ∀ n : ℕ, ∀ As : Fin n → Set E,
        (∀ i, MeasurableSet (As i)) →
        (∀ i, Bornology.IsBounded (As i)) →
        Pairwise (fun i j ↦ Disjoint (As i) (As j)) →
        Measure.map (evalTuple As) (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (evalTuple As) (Q : Measure (BoundedlyFiniteMeasure E)))
    {m : ℕ} (As : Fin m → BoundedSet (E := E)) :
    Measure.map (evalTuple (fun i ↦ (As i).1))
        (P : Measure (BoundedlyFiniteMeasure E)) =
      Measure.map (evalTuple (fun i ↦ (As i).1))
        (Q : Measure (BoundedlyFiniteMeasure E)) := by
  obtain ⟨k, Bs, hBs_pairwise, collapse, hcollapse_meas, hfactor⟩ :=
    evalTuple_factor (E := E) As
  have hBs_map :
      Measure.map (evalTuple (fun j ↦ (Bs j).1))
          (P : Measure (BoundedlyFiniteMeasure E)) =
        Measure.map (evalTuple (fun j ↦ (Bs j).1))
          (Q : Measure (BoundedlyFiniteMeasure E)) := by
    -- Proof comment: the refined pattern-cell family is pairwise disjoint, so the hypothesis
    -- applies directly to its tuple law.
    exact h k (fun j ↦ (Bs j).1) (fun j ↦ (Bs j).2.1) (fun j ↦ (Bs j).2.2) hBs_pairwise
  have hmeasBs :
      Measurable (evalTuple (fun j ↦ (Bs j).1)) :=
    measurable_evalTuple (fun j ↦ (Bs j).1)
      (fun j ↦ (Bs j).2.1) (fun j ↦ (Bs j).2.2)
  -- Proof comment: push the disjoint-family equality through the measurable collapse map.
  calc
    Measure.map (evalTuple (fun i ↦ (As i).1))
        (P : Measure (BoundedlyFiniteMeasure E))
        = Measure.map (collapse ∘ evalTuple (fun j ↦ (Bs j).1))
            (P : Measure (BoundedlyFiniteMeasure E)) := by
            congr 1
            funext μ
            exact hfactor μ
    _ = (Measure.map (evalTuple (fun j ↦ (Bs j).1))
          (P : Measure (BoundedlyFiniteMeasure E))).map collapse := by
          rw [Measure.map_map hcollapse_meas hmeasBs]
    _ = (Measure.map (evalTuple (fun j ↦ (Bs j).1))
          (Q : Measure (BoundedlyFiniteMeasure E))).map collapse := by
          exact congrArg (fun m : Measure (Fin k → ENNReal) ↦ m.map collapse) hBs_map
    _ = Measure.map (collapse ∘ evalTuple (fun j ↦ (Bs j).1))
          (Q : Measure (BoundedlyFiniteMeasure E)) := by
          rw [Measure.map_map hcollapse_meas hmeasBs]
    _ = Measure.map (evalTuple (fun i ↦ (As i).1))
          (Q : Measure (BoundedlyFiniteMeasure E)) := by
          congr 1
          funext μ
          exact (hfactor μ).symm

/-- Equality of all pairwise-disjoint bounded-set tuple laws forces
equality of the full product-space law of the bounded-set evaluation family. -/
private theorem map_eval_eq
    {P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E)}
    (h :
      ∀ n : ℕ, ∀ As : Fin n → Set E,
        (∀ i, MeasurableSet (As i)) →
        (∀ i, Bornology.IsBounded (As i)) →
        Pairwise (fun i j ↦ Disjoint (As i) (As j)) →
        Measure.map (evalTuple As) (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (evalTuple As) (Q : Measure (BoundedlyFiniteMeasure E))) :
    Measure.map (evalFamily (E := E))
        (P : Measure (BoundedlyFiniteMeasure E)) =
      Measure.map (evalFamily (E := E))
        (Q : Measure (BoundedlyFiniteMeasure E)) := by
  classical
  have hrestrict :
      ∀ I : Finset (BoundedSet (E := E)),
        Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (evalFamily (E := E) μ))
            (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (evalFamily (E := E) μ))
            (Q : Measure (BoundedlyFiniteMeasure E)) := by
    intro I
    let e : Fin I.card ≃ I :=
      (Fintype.equivFinOfCardEq (show Fintype.card I = I.card by simp)).symm
    let es : (Fin I.card → ENNReal) ≃ᵐ (I → ENNReal) :=
      MeasurableEquiv.piCongrLeft (fun _ : I ↦ ENNReal) e
    let AsI : Fin I.card → BoundedSet (E := E) := fun i ↦ (e i : I)
    have htuple :
        Measure.map (evalTuple (fun i ↦ (AsI i).1))
            (P : Measure (BoundedlyFiniteMeasure E)) =
          Measure.map (evalTuple (fun i ↦ (AsI i).1))
            (Q : Measure (BoundedlyFiniteMeasure E)) :=
      map_evalTuple_eq (E := E) h AsI
    have hcomp :
        es ∘ evalTuple (fun i ↦ (AsI i).1) =
          fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (evalFamily (E := E) μ) :=
      restrict_evalFamily (E := E) I
    have hmeasTuple :
        Measurable (evalTuple (fun i ↦ (AsI i).1)) :=
      measurable_evalTuple (fun i ↦ (AsI i).1)
        (fun i ↦ (AsI i).2.1) (fun i ↦ (AsI i).2.2)
    -- Proof comment: as in the integral branch, finite restrictions are just reindexed tuple laws.
    calc
      Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
          I.restrict (evalFamily (E := E) μ))
          (P : Measure (BoundedlyFiniteMeasure E))
          = (Measure.map (evalTuple (fun i ↦ (AsI i).1))
              (P : Measure (BoundedlyFiniteMeasure E))).map es := by
              rw [← hcomp, Measure.map_map es.measurable hmeasTuple]
      _ = (Measure.map (evalTuple (fun i ↦ (AsI i).1))
            (Q : Measure (BoundedlyFiniteMeasure E))).map es := by
            exact congrArg (fun m : Measure (Fin I.card → ENNReal) ↦ m.map es) htuple
      _ = Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (evalFamily (E := E) μ))
            (Q : Measure (BoundedlyFiniteMeasure E)) := by
            rw [← hcomp, Measure.map_map es.measurable hmeasTuple]
  have hprojP :
      IsProjectiveLimit
        (Measure.map (evalFamily (E := E))
          (P : Measure (BoundedlyFiniteMeasure E)))
        (fun I : Finset (BoundedSet (E := E)) ↦
          Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (evalFamily (E := E) μ))
            (P : Measure (BoundedlyFiniteMeasure E))) := by
    -- Proof comment: the full bounded-set evaluation law is the projective limit of its finite
    -- restrictions.
    exact ProbabilityTheory.isProjectiveLimit_map
      (P := (P : Measure (BoundedlyFiniteMeasure E)))
      (X := fun A (μ : BoundedlyFiniteMeasure E) ↦ evalFamily (E := E) μ A)
      measurable_evalFamily.aemeasurable
  have hprojQ :
      IsProjectiveLimit
        (Measure.map (evalFamily (E := E))
          (Q : Measure (BoundedlyFiniteMeasure E)))
        (fun I : Finset (BoundedSet (E := E)) ↦
          Measure.map (fun μ : BoundedlyFiniteMeasure E ↦
            I.restrict (evalFamily (E := E) μ))
            (Q : Measure (BoundedlyFiniteMeasure E))) := by
    -- Proof comment: the same projective-limit description holds for `Q`.
    exact ProbabilityTheory.isProjectiveLimit_map
      (P := (Q : Measure (BoundedlyFiniteMeasure E)))
      (X := fun A (μ : BoundedlyFiniteMeasure E) ↦ evalFamily (E := E) μ A)
      measurable_evalFamily.aemeasurable
  -- Proof comment: equality of every finite bounded-set restriction determines the full law.
  simp_rw [hrestrict] at hprojP
  exact hprojP.unique hprojQ

/-- Two probability laws on boundedly finite measures on a locally compact Polish Hausdorff
space are equal if their joint pushforwards agree for all finite tuples of nonnegative compactly
supported continuous test integrals, or for all finite tuples of evaluations on pairwise disjoint
bounded Borel sets. -/
theorem law_ext
    {P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E)}
    (h :
      (∀ n : ℕ, ∀ fs : Fin n → CompactlySupportedContinuousMap E NNReal,
          Measure.map (integralTuple fs) (P : Measure (BoundedlyFiniteMeasure E)) =
            Measure.map (integralTuple fs) (Q : Measure (BoundedlyFiniteMeasure E))) ∨
      (∀ n : ℕ, ∀ As : Fin n → Set E,
          (∀ i, MeasurableSet (As i)) →
          (∀ i, Bornology.IsBounded (As i)) →
          Pairwise (fun i j ↦ Disjoint (As i) (As j)) →
          Measure.map (evalTuple As) (P : Measure (BoundedlyFiniteMeasure E)) =
            Measure.map (evalTuple As) (Q : Measure (BoundedlyFiniteMeasure E)))) :
    P = Q := by
  rcases randomMeasureMeasurableSpace_eq_borel_vagueTopology (E := E) with
    ⟨hrandom_borel, hborel_compact, hcompact_nonnegative⟩
  rcases h with hIntegral | hDisjoint
  · have hmap :
      Measure.map (integralFamily (E := E))
          (P : Measure (BoundedlyFiniteMeasure E)) =
        Measure.map (integralFamily (E := E))
          (Q : Measure (BoundedlyFiniteMeasure E)) :=
      map_integrals_eq (E := E) hIntegral
    -- The vague-measurability identification expresses the ambient sigma-algebra as the pullback
    -- sigma-algebra generated by the full nonnegative-integral family.
    refine
      law_eq_of_comap
        (ι := CompactlySupportedContinuousMap E NNReal)
        (α := fun _ ↦ ℝ)
        (X := integralFamily (E := E))
        ?_ hmap
    calc
        (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure E))
            = randomMeasureMeasurableSpace E := rfl
        _ = borel (BoundedlyFiniteMeasure E) := hrandom_borel
        _ = compactlySupportedContinuousIntegralMeasurableSpace E := hborel_compact
        _ = nonnegativeCompactlySupportedContinuousIntegralMeasurableSpace E := hcompact_nonnegative
        _ = MeasurableSpace.comap
              (integralFamily (E := E))
              (inferInstance :
                MeasurableSpace (CompactlySupportedContinuousMap E NNReal → ℝ)) :=
              integralSpace_eq_comap (E := E)
  · have hmap :
      Measure.map (evalFamily (E := E))
          (P : Measure (BoundedlyFiniteMeasure E)) =
        Measure.map (evalFamily (E := E))
          (Q : Measure (BoundedlyFiniteMeasure E)) :=
      map_eval_eq
        (E := E) hDisjoint
    -- Proof comment: the random-measure sigma-algebra is the pullback of the product sigma
    -- algebra along the full bounded-set evaluation family.
    refine
      law_eq_of_comap
        (ι := BoundedSet (E := E))
        (α := fun _ ↦ ENNReal)
        (X := evalFamily (E := E))
        ?_ hmap
    calc
        (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure E))
            = randomMeasureMeasurableSpace E := rfl
        _ = MeasurableSpace.comap
              (evalFamily (E := E))
              (inferInstance :
                MeasurableSpace (BoundedSet (E := E) → ENNReal)) :=
              evalSpace_eq_comap (E := E)

end Law

end BoundedlyFiniteMeasure
