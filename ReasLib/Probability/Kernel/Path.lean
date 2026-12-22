/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableSpace.Pi
public import ReasLib.Probability.Kernel.FiniteDimensional

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.GiryMonad
import ReasLib.MeasureTheory.Measure.ProjectiveLimit
import ReasLib.Order.Interval.Finset.Nat
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Markov kernels on path space

On a standard Borel state space, consistent transition kernels over linearly
ordered times with a least time determine a unique Markov kernel from initial
states to paths. The path law at a state has the iterated transition laws
as its finite-dimensional marginals along chains starting at the least time.
Projective extension constructs the path laws, and mixing the path kernel
against an initial probability measure gives the unique law with the
corresponding mixed marginals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

public section

open Finset MeasureTheory Preorder
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Kernel

universe u v

variable {I : Type u} [LinearOrder I]
variable {E : Type v} [MeasurableSpace E]

/-- A finite set containing `⊥` is nonempty. -/
private theorem finiteSetNonemptyOfBotMem [OrderBot I] (J : Finset I) (hJ0 : ⊥ ∈ J) :
    J.Nonempty :=
  ⟨⊥, hJ0⟩

/-- A finite set containing `⊥` can be read as an ordered chain of
length `J.card`. -/
private noncomputable def orderedFiniteSetOrderIso [OrderBot I] (J : Finset I) (hJ0 : ⊥ ∈ J) :
    Finset.Iic (J.card - 1) ≃o ↥J :=
  ((Finset.iicOrderIsoFin (J.card - 1)).trans
      (Fin.castOrderIso
        (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr (finiteSetNonemptyOfBotMem J hJ0))))).trans
    (J.orderIsoOfFin rfl)

/-- The increasing chain attached to a finite subset containing `⊥`. -/
private noncomputable def orderedFiniteSetChain [OrderBot I] (J : Finset I) (hJ0 : ⊥ ∈ J) :
    Π _ : Finset.Iic (J.card - 1), I :=
  fun i ↦ (orderedFiniteSetOrderIso J hJ0 i : I)

/-- The ordered-chain parametrization of a finite subset is strict. -/
private theorem orderedFiniteSetChain_strictMono [OrderBot I] (J : Finset I) (hJ0 : ⊥ ∈ J) :
    StrictMono (orderedFiniteSetChain J hJ0) := by
  -- Proof comment: the ordered chain is the coercion of the order isomorphism above.
  intro a b hab
  exact (orderedFiniteSetOrderIso J hJ0).strictMono hab

/-- The ordered chain of a finite set containing `⊥` starts at `⊥`. -/
private theorem orderedFiniteSetChain_zero [OrderBot I] (J : Finset I) (hJ0 : ⊥ ∈ J) :
    orderedFiniteSetChain J hJ0 ⟨0, Finset.mem_Iic.2 (Nat.zero_le (J.card - 1))⟩ = ⊥ := by
  have hJne : J.Nonempty := finiteSetNonemptyOfBotMem J hJ0
  have hmin : J.min' hJne = ⊥ := by
    rw [Finset.min'_eq_iff]
    exact ⟨hJ0, fun b hb ↦ bot_le⟩
  let i0 : Finset.Iic (J.card - 1) :=
    ⟨0, Finset.mem_Iic.2 (Nat.zero_le (J.card - 1))⟩
  have hi0_mem : orderedFiniteSetChain J hJ0 i0 ∈ J := by
    exact (orderedFiniteSetOrderIso J hJ0 i0).2
  have hi0_least : ∀ b : I, b ∈ J → orderedFiniteSetChain J hJ0 i0 ≤ b := by
    intro b hb
    change orderedFiniteSetOrderIso J hJ0 i0 ≤ (⟨b, hb⟩ : J)
    simpa only [OrderIso.apply_symm_apply] using
      (orderedFiniteSetOrderIso J hJ0).monotone
        (show i0 ≤ (orderedFiniteSetOrderIso J hJ0).symm ⟨b, hb⟩ from Nat.zero_le _)
  have hi0_eq_min : orderedFiniteSetChain J hJ0 i0 = J.min' hJne := by
    exact ((Finset.min'_eq_iff (s := J) (H := hJne) (a := orderedFiniteSetChain J hJ0 i0)).2
      ⟨hi0_mem, hi0_least⟩).symm
  -- Proof comment: the first point of the ordered enumeration is the minimum of `J`, which is
  -- exactly `⊥` because `⊥ ∈ J`.
  exact hi0_eq_min.trans hmin

/-- Inclusion of finite subsets induces the obvious subtype embedding. -/
private def finiteSetSubtypeEmbedding {L J : Finset I} (hLJ : L ⊆ J) : ↥L ↪o ↥J where
  toFun x := ⟨x.1, hLJ x.2⟩
  inj' := by
    intro x y hxy
    cases x
    cases y
    cases hxy
    rfl
  map_rel_iff' := by
    intro x y
    rfl

/-- A subset of a finite ordered chain is itself read off by a
bottom-preserving order embedding between the corresponding `Iic` index sets. -/
private noncomputable def orderedFiniteSetSubsetEmbedding [OrderBot I]
    (L J : Finset I) (hLJ : L ⊆ J) (hL0 : ⊥ ∈ L) (hJ0 : ⊥ ∈ J) :
    Finset.Iic (L.card - 1) ↪o Finset.Iic (J.card - 1) :=
  ((orderedFiniteSetOrderIso L hL0).toOrderEmbedding.trans
      (finiteSetSubtypeEmbedding hLJ)).trans
    (orderedFiniteSetOrderIso J hJ0).symm.toOrderEmbedding

/-- Evaluating the ordered chain of `J` along the canonical subset
embedding recovers the ordered chain of `L`. -/
private theorem orderedFiniteSetChain_comp_subsetEmbedding [OrderBot I]
    (L J : Finset I) (hLJ : L ⊆ J) (hL0 : ⊥ ∈ L) (hJ0 : ⊥ ∈ J) :
    ∀ i : Finset.Iic (L.card - 1),
      orderedFiniteSetChain J hJ0 (orderedFiniteSetSubsetEmbedding L J hLJ hL0 hJ0 i) =
        orderedFiniteSetChain L hL0 i := by
  intro i
  -- Proof comment: the subset embedding is defined by passing through the two ordered-set
  -- identifications, so applying the `J`-chain cancels the final inverse order isomorphism.
  simp [orderedFiniteSetSubsetEmbedding, orderedFiniteSetChain, finiteSetSubtypeEmbedding]
  rfl

omit [MeasurableSpace E] in
/-- Restricting the ordered `J`-tuple to `L` is the same as first
projecting to the ordered subchain corresponding to `L`. -/
private theorem restrict_orderedFiniteSetTuple_eq_comp_orderedSubchainProjection [OrderBot I]
    (L J : Finset I) (hLJ : L ⊆ J) (hL0 : ⊥ ∈ L) (hJ0 : ⊥ ∈ J) :
    (Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) ∘
        (fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
          fun j : J ↦ z ((orderedFiniteSetOrderIso J hJ0).symm j)) =
      (fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
        fun i : L ↦
          z (orderedFiniteSetSubsetEmbedding L J hLJ hL0 hJ0
            ((orderedFiniteSetOrderIso L hL0).symm i))) := by
  -- Proof comment: both descriptions pick the same `J`-coordinate for each `i : L`; the new
  -- statement isolates that transport before any measure argument is attempted.
  funext z i
  simp [orderedFiniteSetSubsetEmbedding, finiteSetSubtypeEmbedding]
  rfl

/-- The ordered-subchain coordinate projection is measurable. -/
private theorem measurable_orderedSubchainProjection [OrderBot I]
    (L J : Finset I) (hLJ : L ⊆ J) (hL0 : ⊥ ∈ L) (hJ0 : ⊥ ∈ J) :
    Measurable
      (fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
        fun i : Finset.Iic (L.card - 1) ↦
          z (orderedFiniteSetSubsetEmbedding L J hLJ hL0 hJ0 i)) := by
  -- Proof comment: every coordinate of the subchain projection is just one coordinate of the
  -- larger ordered tuple.
  refine Measurable.of_eval ?_
  intro i
  exact measurable_pi_apply (orderedFiniteSetSubsetEmbedding L J hLJ hL0 hJ0 i)

/-- Every finite subset sits inside its enlargement by `⊥`. -/
private theorem subset_insert_bot [OrderBot I] (J : Finset I) : J ⊆ insert ⊥ J := by
  intro i hi
  exact Finset.mem_insert_of_mem hi

/-- `⊥` belongs to the finite-set enlargement `insert ⊥ J`. -/
private theorem bot_mem_insert_bot [OrderBot I] (J : Finset I) : ⊥ ∈ insert ⊥ J := by
  simp

/-- Reindex a chain tuple by the ordered finite set it enumerates. -/
private theorem measurable_orderedFiniteSetTuple [OrderBot I]
    (J : Finset I) (hJ0 : ⊥ ∈ J) :
    Measurable
      (fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
        fun j : J ↦ z ((orderedFiniteSetOrderIso J hJ0).symm j)) := by
  -- Proof comment: every target coordinate is just one source coordinate picked out by the
  -- inverse ordered enumeration.
  refine Measurable.of_eval ?_
  intro j
  exact measurable_pi_apply ((orderedFiniteSetOrderIso J hJ0).symm j)

/-- The ordered finite-dimensional law on a finite set containing `⊥`. -/
private noncomputable def pathFamilyWithBot [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) (x : E)
    (J : Finset I) (hJ0 : ⊥ ∈ J) :
    Measure (Π j : J, E) :=
  (finiteDimensional K
      (orderedFiniteSetChain J hJ0)
      (orderedFiniteSetChain_strictMono J hJ0) x).map
    (fun z j ↦ z ((orderedFiniteSetOrderIso J hJ0).symm j))

/-- The finite-subset law obtained by first adjoining `⊥` and then
restricting back to the requested coordinates. -/
private noncomputable def pathFamilyAt [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) (x : E) (J : Finset I) :
    Measure (Π j : J, E) :=
  (pathFamilyWithBot K x (insert ⊥ J) (bot_mem_insert_bot J)).map
    (Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot J))

/-- The `⊥`-containing ordered finite-subset law is a probability
measure. -/
private theorem pathFamilyWithBot_isProbability [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (x : E) (J : Finset I) (hJ0 : ⊥ ∈ J) :
    IsProbabilityMeasure (pathFamilyWithBot K x J hJ0) := by
  have hMarkovChain := finiteDimensional_isMarkov K (hMarkov := hMarkov)
    (orderedFiniteSetChain J hJ0) (orderedFiniteSetChain_strictMono J hJ0)
  exact @Measure.isProbabilityMeasure_map _ _ _ _ _
    (hMarkovChain.isProbabilityMeasure x) _
    (measurable_orderedFiniteSetTuple (E := E) J hJ0).aemeasurable

/-- Every finite-subset law `pathFamilyAt` is a probability measure. -/
private theorem pathFamilyAt_isProbability [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (x : E) (J : Finset I) :
    IsProbabilityMeasure (pathFamilyAt K x J) := by
  exact @Measure.isProbabilityMeasure_map _ _ _ _
    (pathFamilyWithBot K x (insert ⊥ J) (bot_mem_insert_bot J))
    (pathFamilyWithBot_isProbability K hMarkov x (insert ⊥ J) (bot_mem_insert_bot J)) _
    (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) (subset_insert_bot J)).aemeasurable

/-- Finite-subset evaluations of `pathFamilyAt` are measurable in the
initial state. -/
private theorem measurable_pathFamilyAt_apply [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (J : Finset I) {A : Set (Π j : J, E)} (hA : MeasurableSet A) :
    Measurable (fun x ↦ pathFamilyAt K x J A) := by
  let Jbot : Finset I := insert ⊥ J
  let rJ : (Π i : Jbot, E) → Π j : J, E :=
    Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot J)
  have hRestrict :
      MeasurableSet (rJ ⁻¹' A) :=
    hA.preimage (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) (subset_insert_bot J))
  have hOrdered :
      MeasurableSet
        ((fun z : (Π _ : Finset.Iic (Jbot.card - 1), E) ↦
            fun j : Jbot ↦
              z ((orderedFiniteSetOrderIso Jbot (bot_mem_insert_bot J)).symm j))
          ⁻¹' (rJ ⁻¹' A)) :=
    hRestrict.preimage
      (measurable_orderedFiniteSetTuple (E := E) Jbot (bot_mem_insert_bot J))
  -- Proof comment: expand `pathFamilyAt` into the ordered chain law and use the owner
  -- measurability of finite-dimensional kernel evaluations.
  have hPathFamilyAt :
      (fun x ↦ pathFamilyAt K x J A) =
        fun x ↦ pathFamilyWithBot K x Jbot (bot_mem_insert_bot J) (rJ ⁻¹' A) := by
    funext x
    rw [pathFamilyAt, Measure.map_apply
      (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) (subset_insert_bot J)) hA]
  rw [hPathFamilyAt]
  have hPathFamilyWithBot :
      (fun x ↦ pathFamilyWithBot K x Jbot (bot_mem_insert_bot J) (rJ ⁻¹' A)) =
        fun x ↦
          finiteDimensional K
              (orderedFiniteSetChain Jbot (bot_mem_insert_bot J))
              (orderedFiniteSetChain_strictMono Jbot (bot_mem_insert_bot J)) x
            ((fun z : (Π _ : Finset.Iic (Jbot.card - 1), E) ↦
                fun j : Jbot ↦ z ((orderedFiniteSetOrderIso Jbot (bot_mem_insert_bot J)).symm j))
              ⁻¹' (rJ ⁻¹' A)) := by
    funext x
    rw [pathFamilyWithBot, Measure.map_apply
      (measurable_orderedFiniteSetTuple (E := E) Jbot (bot_mem_insert_bot J)) hRestrict]
  rw [hPathFamilyWithBot]
  exact measurable_finiteDimensional_apply K hMarkov
    (orderedFiniteSetChain Jbot (bot_mem_insert_bot J))
    (orderedFiniteSetChain_strictMono Jbot (bot_mem_insert_bot J)) hOrdered

/-- The image of a strict finite chain has the expected cardinality. -/
private theorem card_image_strictChain [OrderBot I]
    {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) :
    (Finset.image j (Finset.Iic n).attach).card = n + 1 := by
  classical
  rw [Finset.card_image_of_injective _ hj.injective]
  simp

/-- If a strict chain starts at `⊥`, then the canonical ordered
enumeration of its image recovers the original chain after the obvious index cast. -/
private theorem orderedFiniteSetChain_image_eq [OrderBot I]
    {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j)
    (h0 : j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = ⊥) :
    let J : Finset I := Finset.image j Finset.univ
    let hJ0 : ⊥ ∈ J :=
      Finset.mem_image.mpr
        ⟨⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩, Finset.mem_univ _, h0⟩
    ∀ i : Finset.Iic n,
      orderedFiniteSetChain J hJ0
          ⟨i.1, by
            dsimp [J]
            rw [card_image_strictChain (I := I) j hj]
            simp⟩ = j i := by
  classical
  intro J hJ0 i
  let jFin : Fin (n + 1) → I := fun k ↦ j ((Finset.iicOrderIsoFin n).symm k)
  have hjFin_mem : ∀ x, jFin x ∈ J := by
    intro x
    dsimp [jFin, J]
    exact Finset.mem_image.mpr ⟨(Finset.iicOrderIsoFin n).symm x, Finset.mem_univ _, rfl⟩
  have hjFin_strictMono : StrictMono jFin :=
    hj.comp (Finset.iicOrderIsoFin n).symm.strictMono
  have hjFin_eq : jFin = J.orderEmbOfFin (by
      dsimp [J]
      exact card_image_strictChain (I := I) j hj) := by
    exact Finset.orderEmbOfFin_unique _ hjFin_mem hjFin_strictMono
  -- Proof comment: `orderedFiniteSetChain` is built from `J.orderEmbOfFin`; once the image of
  -- `j` is identified with `J`, uniqueness of increasing enumerations reduces the claim to index
  -- equality.
  dsimp [orderedFiniteSetChain, orderedFiniteSetOrderIso]
  simp [Finset.iicOrderIsoFin]
  rw [show j i = jFin ((Finset.iicOrderIsoFin n) i) by rfl, hjFin_eq]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).2 rfl

/-- Restricting the law on a finite set of times containing the least time to a subset that
also contains the least time yields the law on that subset. -/
private theorem pathFamilyWithBot_map_eq_of_subset [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K) (x : E)
    (L J : Finset I) (hLJ : L ⊆ J) (hL0 : ⊥ ∈ L) (hJ0 : ⊥ ∈ J) :
    (pathFamilyWithBot K x J hJ0).map (Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) =
      pathFamilyWithBot K x L hL0 := by
  let e : Finset.Iic (L.card - 1) ↪o Finset.Iic (J.card - 1) :=
    orderedFiniteSetSubsetEmbedding L J hLJ hL0 hJ0
  let subchainProjection :
      (Π _ : Finset.Iic (J.card - 1), E) → Π _ : Finset.Iic (L.card - 1), E :=
    fun z i ↦ z (e i)
  have hSubchainProjection :
      Measurable subchainProjection :=
    measurable_orderedSubchainProjection (E := E) L J hLJ hL0 hJ0
  have hzero :
      e ⟨0, Finset.mem_Iic.2 (Nat.zero_le (L.card - 1))⟩ =
        ⟨0, Finset.mem_Iic.2 (Nat.zero_le (J.card - 1))⟩ := by
    apply (orderedFiniteSetChain_strictMono J hJ0).injective
    -- Proof comment: both candidate indices correspond to the bottom time `⊥` in the ordered
    -- chains of `L` and `J`.
    calc
      orderedFiniteSetChain J hJ0
          (e ⟨0, Finset.mem_Iic.2 (Nat.zero_le (L.card - 1))⟩) =
          orderedFiniteSetChain L hL0 ⟨0, Finset.mem_Iic.2 (Nat.zero_le (L.card - 1))⟩ := by
            simpa [e, subchainProjection] using
              orderedFiniteSetChain_comp_subsetEmbedding (I := I) L J hLJ hL0 hJ0
                ⟨0, Finset.mem_Iic.2 (Nat.zero_le (L.card - 1))⟩
      _ = ⊥ :=
        orderedFiniteSetChain_zero (I := I) L hL0
      _ = orderedFiniteSetChain J hJ0 ⟨0, Finset.mem_Iic.2 (Nat.zero_le (J.card - 1))⟩ := by
        symm
        exact orderedFiniteSetChain_zero (I := I) J hJ0
  have hTransport :
      (Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) ∘
          (fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
            fun j : J ↦ z ((orderedFiniteSetOrderIso J hJ0).symm j)) =
        (fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
          fun i : L ↦ subchainProjection z ((orderedFiniteSetOrderIso L hL0).symm i)) := by
    -- Proof comment: this is exactly the previously extracted reindexing identity between the
    -- ambient tuple restriction and the selected ordered subchain.
    simpa [subchainProjection, e] using
      restrict_orderedFiniteSetTuple_eq_comp_orderedSubchainProjection (E := E)
        L J hLJ hL0 hJ0
  -- Proof comment: once the transport is normalized, the remaining content is the ordered
  -- subchain marginal theorem for `finiteDimensional`.
  let μJ :=
    (finiteDimensional K
      (orderedFiniteSetChain J hJ0)
      (orderedFiniteSetChain_strictMono J hJ0) x)
  let tupleJ :
      (Π _ : Finset.Iic (J.card - 1), E) → Π j : J, E :=
    fun z j ↦ z ((orderedFiniteSetOrderIso J hJ0).symm j)
  let tupleL :
      (Π _ : Finset.Iic (L.card - 1), E) → Π j : L, E :=
    fun z j ↦ z ((orderedFiniteSetOrderIso L hL0).symm j)
  have hMapLeft :
      Measure.map (Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) (Measure.map tupleJ μJ) =
        Measure.map ((Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) ∘ tupleJ) μJ := by
    simpa [μJ, tupleJ] using
      (Measure.map_map
        (μ := μJ)
        (f := tupleJ)
        (g := Finset.restrict₂ (π := fun _ : I ↦ E) hLJ)
        (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) hLJ)
        (measurable_orderedFiniteSetTuple (E := E) J hJ0))
  have hMapRight :
      Measure.map ((fun z : (Π _ : Finset.Iic (J.card - 1), E) ↦
          fun i : L ↦ subchainProjection z ((orderedFiniteSetOrderIso L hL0).symm i))) μJ =
        Measure.map tupleL (Measure.map subchainProjection μJ) := by
    exact
      (Measure.map_map
        (μ := μJ)
        (f := subchainProjection)
        (g := tupleL)
        (measurable_orderedFiniteSetTuple (E := E) L hL0)
        hSubchainProjection).symm
  rw [pathFamilyWithBot, pathFamilyWithBot, hMapLeft, hTransport, hMapRight]
  have hChainEq :
      (fun i : Finset.Iic (L.card - 1) ↦ orderedFiniteSetChain J hJ0 (e i)) =
        orderedFiniteSetChain L hL0 := by
    funext i
    exact orderedFiniteSetChain_comp_subsetEmbedding (I := I) L J hLJ hL0 hJ0 i
  congr 1
  simpa [μJ, subchainProjection, e, hChainEq] using
    finiteDimensional_map_subchain (I := I) (E := E) K hMarkov
      hConsistent x (orderedFiniteSetChain J hJ0)
      (orderedFiniteSetChain_strictMono J hJ0) e hzero

/-- The finite-subset family `pathFamilyAt` is projective. -/
private theorem pathFamilyAt_isProjectiveMeasureFamily [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K) (x : E) :
    IsProjectiveMeasureFamily (α := fun _ : I ↦ E) (pathFamilyAt K x) := by
  intro J L hLJ
  have hInsert : insert ⊥ L ⊆ insert ⊥ J := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiL
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hLJ hiL)
  have hComp :
      (Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) ∘
          (Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot J)) =
        (Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot L)) ∘
          (Finset.restrict₂ (π := fun _ : I ↦ E) hInsert) := by
    funext z i
    rfl
  -- Proof comment: projectivity is exactly the previously isolated subset-marginal theorem after
  -- one normalization of the two restriction maps through `insert ⊥`.
  calc
    pathFamilyAt K x L =
        Measure.map
          (Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot L))
          (pathFamilyWithBot K x (insert ⊥ L) (bot_mem_insert_bot L)) := by
      rw [pathFamilyAt]
    _ =
        Measure.map
          (Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot L))
          (Measure.map
            (Finset.restrict₂ (π := fun _ : I ↦ E) hInsert)
            (pathFamilyWithBot K x (insert ⊥ J) (bot_mem_insert_bot J))) := by
      rw [pathFamilyWithBot_map_eq_of_subset (E := E) K hMarkov hConsistent x
        (insert ⊥ L) (insert ⊥ J) hInsert (bot_mem_insert_bot L) (bot_mem_insert_bot J)]
    _ =
        Measure.map
          ((Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot L)) ∘
            (Finset.restrict₂ (π := fun _ : I ↦ E) hInsert))
          (pathFamilyWithBot K x (insert ⊥ J) (bot_mem_insert_bot J)) := by
      rw [Measure.map_map
        (f := Finset.restrict₂ (π := fun _ : I ↦ E) hInsert)
        (g := Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot L))
        (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) (subset_insert_bot L))
        (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) hInsert)]
    _ =
        Measure.map
          ((Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) ∘
            (Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot J)))
          (pathFamilyWithBot K x (insert ⊥ J) (bot_mem_insert_bot J)) := by
      rw [hComp]
    _ =
        Measure.map (Finset.restrict₂ (π := fun _ : I ↦ E) hLJ) (pathFamilyAt K x J) := by
      rw [pathFamilyAt, Measure.map_map
        (f := Finset.restrict₂ (π := fun _ : I ↦ E) (subset_insert_bot J))
        (g := Finset.restrict₂ (π := fun _ : I ↦ E) hLJ)
        (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) hLJ)
        (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) (subset_insert_bot J))]

/-- If `J` already contains `⊥`, then `pathFamilyAt` is just the
ordered finite-subset law on `J`. -/
private theorem pathFamilyAt_eq_pathFamilyWithBot_of_bot_mem [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K) (x : E) (J : Finset I) (hJ0 : ⊥ ∈ J) :
    pathFamilyAt K x J = pathFamilyWithBot K x J hJ0 := by
  -- Proof comment: once `⊥` is already present, adjoining it does nothing and the required
  -- equality is the subset-marginal theorem with `L = J`.
  simpa [pathFamilyAt] using
    pathFamilyWithBot_map_eq_of_subset (E := E) K hMarkov hConsistent x J (insert ⊥ J)
      (subset_insert_bot J) hJ0 (bot_mem_insert_bot J)

/-- The lookup map from the image-indexed tuple back to the original
strict chain is measurable. -/
private theorem measurable_lookup_imageChain [OrderBot I]
    {n : ℕ} (j : Π _ : Finset.Iic n, I) :
    let J : Finset I := Finset.image j Finset.univ
    let lookup : (Π y : J, E) → Π _ : Finset.Iic n, E :=
      fun y i ↦ y ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    Measurable lookup := by
  intro J lookup
  -- Proof comment: each output coordinate is evaluation at the corresponding image point.
  refine Measurable.of_eval ?_
  intro i
  exact measurable_pi_apply
    ((⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : J))

omit [MeasurableSpace E] in
/-- The lookup map composed with the full path restriction is exactly the
finite-coordinate projection associated to `j`. -/
private theorem lookup_comp_restrict_image_eq_finiteCoordinateProjection [OrderBot I]
    {n : ℕ} (j : Π _ : Finset.Iic n, I) :
    let J : Finset I := Finset.image j Finset.univ
    let lookup : (Π y : J, E) → Π _ : Finset.Iic n, E :=
      fun y i ↦ y ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    lookup ∘ J.restrict = MeasureTheory.finiteCoordinateProjection j := by
  intro J lookup
  -- Proof comment: both sides evaluate the path at the same time `j i`.
  funext ω i
  simp [lookup, MeasureTheory.finiteCoordinateProjection]

/-- Transporting an `Iic`-indexed measure across an equality of lengths
only changes the codomain type by the canonical cast. -/
private theorem measure_map_iicCast {n m : ℕ}
    (h : n = m) (μ : Measure (Π _ : Finset.Iic n, E)) :
    μ.map (cast (by cases h; rfl :
      (Π _ : Finset.Iic n, E) = (Π _ : Finset.Iic m, E))) = h ▸ μ := by
  cases h
  change μ.map _root_.id = μ
  exact Measure.map_id

/-- Equal `Iic` lengths give a canonical order isomorphism. -/
private def iicCongrOrderIso {n m : ℕ} (h : n = m) : Finset.Iic n ≃o Finset.Iic m where
  toFun i := ⟨i.1, by simpa [h] using i.2⟩
  invFun i := ⟨i.1, by simp [h]⟩
  left_inv i := by
    cases i
    rfl
  right_inv i := by
    cases i
    rfl
  map_rel_iff' := by
    intro i j
    rfl

/-- `piCongrLeft` along an equality of `Iic` lengths is the canonical
cast between the two tuple types. -/
private theorem piCongrLeft_iicCongr_eq_cast {n m : ℕ} (h : n = m) :
    ((MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic m ↦ E) (iicCongrOrderIso h).toEquiv) :
        (Π _ : Finset.Iic n, E) → Π _ : Finset.Iic m, E) =
      cast (by cases h; rfl : (Π _ : Finset.Iic n, E) = (Π _ : Finset.Iic m, E)) := by
  -- Proof comment: after rewriting by the index equality, the reindexing map is literally the
  -- identity on tuple spaces.
  cases h
  rfl

/-- Transporting the finite-dimensional kernel across an equality of
`Iic` lengths reindexes the chain by the canonical order isomorphism. -/
private theorem finiteDimensional_iicCongr
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n m : ℕ}
    (h : n = m) (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) (x : E) :
    h ▸ finiteDimensional K j hj x =
      finiteDimensional K
        (fun i : Finset.Iic m ↦ j ((iicCongrOrderIso h).symm i))
        (hj.comp (iicCongrOrderIso h).symm.strictMono) x := by
  -- Proof comment: when the two `Iic` lengths coincide, the transported kernel is definitionally
  -- the same recursion seen through the canonical order isomorphism.
  cases h
  rfl

/-- The ordered image chain reindexed by the canonical cardinality
order isomorphism is exactly the original strict chain. -/
private theorem orderedFiniteSetChain_reindex_eq [OrderBot I]
    {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j)
    (h0 : j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = ⊥) :
    let J : Finset I := Finset.image j Finset.univ
    let hJ0 : ⊥ ∈ J :=
      Finset.mem_image.mpr
        ⟨⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩, Finset.mem_univ _, h0⟩
    let hcard : J.card - 1 = n := by
      dsimp [J]
      rw [card_image_strictChain (I := I) j hj]
      simp
    let e : Finset.Iic (J.card - 1) ≃o Finset.Iic n := iicCongrOrderIso hcard
    (fun i : Finset.Iic n ↦ orderedFiniteSetChain J hJ0 (e.symm i)) = j := by
  intro J hJ0 hcard e
  -- Proof comment: `orderedFiniteSetChain_image_eq` already identifies the ordered image
  -- enumeration with `j`; the new order isomorphism packages the old cast into one reindex map.
  funext i
  exact orderedFiniteSetChain_image_eq (I := I) (j := j) hj h0 i

/-- The lookup map after ordered-tuple reindexing is the canonical
`piCongrLeft` transport induced by the image-cardinality order isomorphism. -/
private theorem lookupCompOrderedFiniteSetTuple_eq_piCongrLeft [OrderBot I]
    {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j)
    (h0 : j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = ⊥) :
    let J : Finset I := Finset.image j Finset.univ
    let hJ0 : ⊥ ∈ J :=
      Finset.mem_image.mpr
        ⟨⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩, Finset.mem_univ _, h0⟩
    let hcard : J.card - 1 = n := by
      dsimp [J]
      rw [card_image_strictChain (I := I) j hj]
      simp
    let e : Finset.Iic (J.card - 1) ≃o Finset.Iic n := iicCongrOrderIso hcard
    let tupleJ :
        (Π _ : Finset.Iic (J.card - 1), E) → Π y : J, E :=
      fun z y ↦ z ((orderedFiniteSetOrderIso J hJ0).symm y)
    let lookup : (Π y : J, E) → Π _ : Finset.Iic n, E :=
      fun y i ↦ y ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    lookup ∘ tupleJ = MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n ↦ E) e := by
  intro J hJ0 hcard e tupleJ lookup
  -- Proof comment: both maps read the ordered-image tuple at the unique index corresponding to
  -- `j i`; the new route expresses that index transport via `piCongrLeft` instead of a raw cast.
  funext z i
  have hIndex :
      (orderedFiniteSetOrderIso J hJ0).symm
          ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ =
        e.symm i := by
    have hOrdered :
        orderedFiniteSetChain J hJ0 (e.symm i) = j i := by
      exact congrFun
        (orderedFiniteSetChain_reindex_eq (I := I) (j := j) hj h0 : _) i
    apply (orderedFiniteSetChain_strictMono J hJ0).injective
    simpa [orderedFiniteSetChain] using hOrdered.symm
  have hValue :
      tupleJ z ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ = z (e.symm i) := by
    simpa [tupleJ] using congrArg z hIndex
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  exact hValue

/-- Mapping the ordered-image finite-dimensional kernel through the
canonical `piCongrLeft` reindex recovers the original `j`-indexed finite-dimensional kernel. -/
private theorem orderedImageKernel_map_piCongrLeft_eq [OrderBot I]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E) {n : ℕ}
    (j : Π _ : Finset.Iic n, I) (hj : StrictMono j) (x : E)
    (h0 : j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = ⊥) :
    let J : Finset I := Finset.image j Finset.univ
    let hJ0 : ⊥ ∈ J :=
      Finset.mem_image.mpr
        ⟨⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩, Finset.mem_univ _, h0⟩
    let hcard : J.card - 1 = n := by
      dsimp [J]
      rw [card_image_strictChain (I := I) j hj]
      simp
    Measure.map
        (MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n ↦ E) (iicCongrOrderIso hcard))
        (finiteDimensional K
          (orderedFiniteSetChain J hJ0)
          (orderedFiniteSetChain_strictMono J hJ0) x) =
      finiteDimensional K j hj x := by
  -- Proof comment: after eliminating the cardinality equality, the reindexing order isomorphism
  -- becomes the identity and only the ordered-image chain identification remains.
  intro J hJ0 hcard
  let μ :=
    finiteDimensional K
      (orderedFiniteSetChain J hJ0)
      (orderedFiniteSetChain_strictMono J hJ0) x
  let jReindexed : Π _ : Finset.Iic n, I :=
    fun i ↦ orderedFiniteSetChain J hJ0 ((iicCongrOrderIso hcard).symm i)
  let hjReindexed : StrictMono jReindexed :=
    (orderedFiniteSetChain_strictMono J hJ0).comp (iicCongrOrderIso hcard).symm.strictMono
  have hPiCast :
      ((MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n ↦ E) (iicCongrOrderIso hcard)) :
          (Π _ : Finset.Iic (J.card - 1), E) → Π _ : Finset.Iic n, E) =
        cast (congrArg (fun t => (Π _ : Finset.Iic t, E)) hcard) := by
    exact piCongrLeft_iicCongr_eq_cast (E := E) hcard
  have hTransport :
      hcard ▸ μ =
        finiteDimensional K jReindexed hjReindexed x := by
    -- Proof comment: package the tuple-length transport once so the final theorem only sees the
    -- reindexed chain.
    simpa [μ, jReindexed, hjReindexed] using
      (finiteDimensional_iicCongr
        (I := I) (E := E) (K := K) hcard
        (orderedFiniteSetChain J hJ0) (orderedFiniteSetChain_strictMono J hJ0) x)
  have hChain :
      jReindexed = j := by
    -- Proof comment: the ordered image chain, reindexed by the cardinality cast, is the original
    -- chain `j`.
    exact orderedFiniteSetChain_reindex_eq (I := I) (j := j) hj h0
  calc
    Measure.map
        (MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n ↦ E) (iicCongrOrderIso hcard))
        μ =
        Measure.map
          (cast (congrArg (fun t => (Π _ : Finset.Iic t, E)) hcard)
            : (Π _ : Finset.Iic (J.card - 1), E) → Π _ : Finset.Iic n, E)
          μ := by
            rw [hPiCast]
    _ = hcard ▸ μ := by
          simpa [μ] using measure_map_iicCast (E := E) hcard μ
    _ = finiteDimensional K jReindexed hjReindexed x := hTransport
    _ = finiteDimensional K j hj x := by
          rw [finiteDimensional_apply_congr
            (K := K) (hj := hjReindexed) (hj' := hj) (hjj' := hChain) (x := x)]

-- Proof sketch: for each initial state `x`, the measures
-- `finiteDimensional K j hj x` form a projective family by the
-- consistency hypothesis. Apply Kolmogorov's extension theorem on the product space `I → E`, then
-- verify measurability in `x` on finite cylinders and extend to all measurable sets.
/-- A consistent family of stochastic kernels on the standard Borel state space `E`
produces a kernel on the path space `E^I` whose finite-dimensional marginals along every strictly
increasing chain `⊥ = j₀ < j₁ < ··· < jₙ` are the iterated kernel laws
`δ_x ⊗ \bigotimes_{k=0}^{n-1} κ_{j_k,j_{k+1}}`. -/
theorem exists_pathKernel [hBot : OrderBot I] [StandardBorelSpace E]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K) :
    ∃ κ : Kernel E (I → E),
      IsMarkovKernel κ ∧
        ∀ (x : E) {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j),
          j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
          (κ x).map (MeasureTheory.finiteCoordinateProjection j) =
            finiteDimensional K j hj x := by
  classical
  have hProjective :
      ∀ x : E, IsProjectiveMeasureFamily (α := fun _ : I ↦ E) (pathFamilyAt K x) := by
    intro x
    exact pathFamilyAt_isProjectiveMeasureFamily (E := E) K hMarkov hConsistent x
  have hProjectiveLimit :
      ∀ x : E, ∃ μ : Measure (I → E),
        IsProjectiveLimit (α := fun _ : I ↦ E) μ (pathFamilyAt K x) := by
    intro x
    exact @exists_projectiveLimit_of_isProjectiveMeasureFamily I (fun _ : I ↦ E) _ _
      (pathFamilyAt K x) (pathFamilyAt_isProbability K hMarkov x) (hProjective x)
  choose μ hμ using hProjectiveLimit
  have hμProb (x : E) : IsProbabilityMeasure (μ x) := by
    exact @IsProjectiveLimit.isProbabilityMeasure _ _ _ (pathFamilyAt K x) (μ x)
      (pathFamilyAt_isProbability K hMarkov x) (hμ x)
  let κ : Kernel E (I → E) := {
    toFun := μ
    measurable' := by
      -- Proof comment: cylinder evaluations are exactly the finite-subset laws `pathFamilyAt`,
      -- whose dependence on the initial state is already measurable.
      refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure E (I → E) _ _ μ hμProb
        (S := measurableCylinders (fun _ : I ↦ E))
        generateFrom_measurableCylinders.symm
        isPiSystem_measurableCylinders ?_
      intro s hs
      rcases (mem_measurableCylinders _).1 hs with ⟨J, A, hA, rfl⟩
      have hCylinderEval :
          (fun x ↦ μ x (cylinder J A)) = fun x ↦ pathFamilyAt K x J A := by
        funext x
        simpa using (hμ x).measure_cylinder J hA
      rw [hCylinderEval]
      exact measurable_pathFamilyAt_apply (E := E) K hMarkov J hA }
  refine ⟨κ, ?_, ?_⟩
  · exact ⟨hμProb⟩
  · intro x n j hj h0
    let J : Finset I := Finset.image j Finset.univ
    let hJ0 : ⊥ ∈ J :=
      Finset.mem_image.mpr
        ⟨⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩, Finset.mem_univ _, h0⟩
    let lookup : (Π y : J, E) → Π _ : Finset.Iic n, E :=
      fun y i ↦ y ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hRestrict :
        (μ x).map J.restrict = pathFamilyAt K x J := by
      simpa [J] using (hμ x J)
    have hLookupMeas : Measurable lookup := by
      simpa [J, lookup] using
        measurable_lookup_imageChain (E := E) (I := I) (j := j)
    have hRestrictMeas : Measurable (J.restrict : (I → E) → Π y : J, E) := by
      fun_prop
    have hProjection :
        lookup ∘ J.restrict = MeasureTheory.finiteCoordinateProjection j := by
      simpa [J, lookup] using
        lookup_comp_restrict_image_eq_finiteCoordinateProjection (E := E) (I := I) (j := j)
    have hPathLookup :
        (pathFamilyAt K x J).map lookup =
          finiteDimensional K j hj x := by
      have hcard : J.card - 1 = n := by
        dsimp [J]
        rw [card_image_strictChain (I := I) j hj]
        simp
      let e : Finset.Iic (J.card - 1) ≃o Finset.Iic n := iicCongrOrderIso hcard
      let tupleJ :
          (Π _ : Finset.Iic (J.card - 1), E) → Π y : J, E :=
        fun z y ↦ z ((orderedFiniteSetOrderIso J hJ0).symm y)
      have hLookupTuple :
          lookup ∘ tupleJ =
            MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n ↦ E) e := by
        -- Proof comment: `lookup` after the ordered-image tuple map is exactly the canonical
        -- `piCongrLeft` reindex coming from the image-cardinality order isomorphism.
        simpa [J, hJ0, hcard, e, tupleJ, lookup] using
          lookupCompOrderedFiniteSetTuple_eq_piCongrLeft
            (I := I) (E := E) (j := j) hj h0
      -- Proof comment: rewrite the image-indexed marginal through the ordered enumeration of
      -- `J`, then collapse the remaining reindexing by the single `piCongrLeft` bridge.
      rw [pathFamilyAt_eq_pathFamilyWithBot_of_bot_mem (E := E) K hMarkov hConsistent x J hJ0]
      rw [pathFamilyWithBot]
      rw [Measure.map_map hLookupMeas (measurable_orderedFiniteSetTuple (E := E) J hJ0)]
      rw [hLookupTuple]
      simpa [J, hJ0, hcard, e] using
        orderedImageKernel_map_piCongrLeft_eq
          (I := I) (E := E) K (j := j) hj x h0
    -- Proof comment: the projective-limit marginal on `J = image j univ` becomes the requested
    -- finite-dimensional law after one `map_map` normalization and the ordered-image reindexing.
    change (μ x).map (MeasureTheory.finiteCoordinateProjection j) =
      finiteDimensional K j hj x
    calc
      (μ x).map (MeasureTheory.finiteCoordinateProjection j) =
          ((μ x).map J.restrict).map lookup := by
            symm
            rw [Measure.map_map hLookupMeas hRestrictMeas, hProjection]
      _ = (pathFamilyAt K x J).map lookup := by
            rw [hRestrict]
      _ = finiteDimensional K j hj x := hPathLookup

/-- Equality of all ordered chain marginals starting at `⊥` implies equality of all
finite restrictions, by enumerating each finite set after adjoining `⊥`. -/
private theorem map_restrict_eq_of_chain_marginals [OrderBot I]
    (P Q : Measure (I → E))
    (hChain :
      ∀ {n : ℕ} (j : Π _ : Finset.Iic n, I) (_ : StrictMono j),
        j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
          P.map (finiteCoordinateProjection j) = Q.map (finiteCoordinateProjection j)) :
    ∀ J : Finset I, P.map J.restrict = Q.map J.restrict := by
  intro J
  let Jbot : Finset I := insert ⊥ J
  have hJbot0 : ⊥ ∈ Jbot := bot_mem_insert_bot J
  let j : Finset.Iic (Jbot.card - 1) → I := orderedFiniteSetChain Jbot hJbot0
  have hj : StrictMono j := orderedFiniteSetChain_strictMono Jbot hJbot0
  have h0 : j ⟨0, mem_Iic.2 (Nat.zero_le (Jbot.card - 1))⟩ = ⊥ :=
    orderedFiniteSetChain_zero Jbot hJbot0
  let tuple : (Finset.Iic (Jbot.card - 1) → E) → (Jbot → E) :=
    fun z y ↦ z ((orderedFiniteSetOrderIso Jbot hJbot0).symm y)
  have hCompTuple : tuple ∘ finiteCoordinateProjection j = Jbot.restrict := by
    funext ω y
    simp [tuple, j, finiteCoordinateProjection, orderedFiniteSetChain]
  have hMapTuple (M : Measure (I → E)) :
      (M.map (finiteCoordinateProjection j)).map tuple = M.map Jbot.restrict := by
    rw [Measure.map_map (measurable_orderedFiniteSetTuple (E := E) Jbot hJbot0)
      (measurable_finiteCoordinateProjection j), hCompTuple]
  have hJbot : P.map Jbot.restrict = Q.map Jbot.restrict := by
    rw [← hMapTuple P, ← hMapTuple Q, hChain j hj h0]
  have hSubset : J ⊆ Jbot := subset_insert_bot J
  have hMapRestrict (M : Measure (I → E)) :
      (M.map Jbot.restrict).map (Finset.restrict₂ (π := fun _ : I ↦ E) hSubset) =
        M.map J.restrict := by
    rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : I ↦ E) hSubset)
      (Finset.measurable_restrict (X := fun _ : I ↦ E) Jbot),
      Finset.restrict₂_comp_restrict]
  rw [← hMapRestrict P, ← hMapRestrict Q, hJbot]

/-- A path measure is determined by its ordered chain marginals from `⊥` when the
comparison measure is finite. -/
private theorem eq_of_chain_marginals [OrderBot I]
    (P Q : Measure (I → E)) (hQ : IsFiniteMeasure Q)
    (hChain :
      ∀ {n : ℕ} (j : Π _ : Finset.Iic n, I) (_ : StrictMono j),
        j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
          P.map (finiteCoordinateProjection j) = Q.map (finiteCoordinateProjection j)) :
    P = Q := by
  have hPlimit : IsProjectiveLimit P (fun J ↦ Q.map J.restrict) :=
    map_restrict_eq_of_chain_marginals P Q hChain
  have hQlimit : IsProjectiveLimit Q (fun J ↦ Q.map J.restrict) := fun _ ↦ rfl
  exact @IsProjectiveLimit.unique _ _ _ _ _ _
    (fun J ↦ @Measure.isFiniteMeasure_map _ _ _ _ Q hQ J.restrict) hPlimit hQlimit

/-- A consistent family of Markov transition kernels on a standard Borel state space
determines a unique Markov path kernel whose row marginals along every strictly increasing
finite chain from `⊥` are the corresponding iterated transition laws. -/
theorem existsUnique_pathKernel [hBot : OrderBot I] [StandardBorelSpace E]
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K) :
    ∃! κ : Kernel E (I → E),
      IsMarkovKernel κ ∧
        ∀ (x : E) {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j),
          j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
          (κ x).map (finiteCoordinateProjection j) = finiteDimensional K j hj x := by
  obtain ⟨κ, hκ, hMarginals⟩ := exists_pathKernel K hMarkov hConsistent
  refine ⟨κ, ⟨hκ, hMarginals⟩, ?_⟩
  intro η hη
  apply Kernel.ext
  intro x
  have hκfinite : IsFiniteMeasure (κ x) :=
    ⟨by rw [(hκ.isProbabilityMeasure x).measure_univ]; exact ENNReal.one_lt_top⟩
  exact eq_of_chain_marginals (η x) (κ x) hκfinite
    (fun j hj h0 ↦ (hη.2 x j hj h0).trans (hMarginals x j hj h0).symm)

/-- Composing a Markov path kernel with an initial probability measure gives the unique
probability law with the prescribed mixed marginals along finite increasing chains from `⊥`,
provided the kernel has the corresponding pointwise marginals at every initial state. -/
theorem existsUnique_pathMeasure_of_marginalKernel [hBot : OrderBot I]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (κpath : Kernel E (I → E))
    (hκpath :
      IsMarkovKernel κpath ∧
        ∀ (x : E) {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j),
          j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
            (κpath x).map (finiteCoordinateProjection j) = finiteDimensional κ j hj x) :
    ∃! P : Measure (I → E),
      IsProbabilityMeasure P ∧
        ∀ {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j),
          j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
            P.map (finiteCoordinateProjection j) = finiteDimensionalMeasure μ κ j hj := by
  let P0 : Measure (I → E) := κpath ∘ₘ μ
  have hP0prob : IsProbabilityMeasure P0 := by
    -- Local instance justification (proof-local temporary data): The composition probability instance needs the supplied Markov proof as a typeclass argument.
    let : IsMarkovKernel κpath := hκpath.1
    dsimp [P0]
    infer_instance
  have hP0marginals :
      ∀ {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j),
        j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⊥ →
          P0.map (finiteCoordinateProjection j) = finiteDimensionalMeasure μ κ j hj := by
    intro n j hj h0
    have hMapKernel :
        κpath.map (finiteCoordinateProjection j) = finiteDimensional κ j hj := by
      apply Kernel.ext
      intro x
      rw [Kernel.map_apply _ (measurable_finiteCoordinateProjection j)]
      exact hκpath.2 x j hj h0
    change (κpath ∘ₘ μ).map (finiteCoordinateProjection j) = finiteDimensionalMeasure μ κ j hj
    rw [Measure.map_comp μ κpath (measurable_finiteCoordinateProjection j), hMapKernel]
    rfl
  refine ⟨P0, ⟨hP0prob, hP0marginals⟩, ?_⟩
  intro Q hQ
  have hP0finite : IsFiniteMeasure P0 :=
    ⟨by rw [hP0prob.measure_univ]; exact ENNReal.one_lt_top⟩
  exact eq_of_chain_marginals Q P0 hP0finite
    (fun j hj h0 ↦ (hQ.2 j hj h0).trans (hP0marginals j hj h0).symm)

/-- On a standard Borel state space, consistent Markov transition kernels on a set of nonnegative
times containing zero and an initial probability measure determine a unique path probability law.
Its marginals along every finite increasing chain from zero are the iterated transition laws
mixed against the initial measure. -/
theorem existsUnique_pathMeasure [StandardBorelSpace E] {I : Set NNReal}
    (h0I : (0 : NNReal) ∈ I)
    (K : ∀ ⦃s t : I⦄, s < t → Kernel E E)
    (hMarkov : ∀ {s t} (hst : s < t), IsMarkovKernel (K hst))
    (hConsistent : IsConsistentKernelFamily K)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃! P : Measure (I → E),
      IsProbabilityMeasure P ∧
        ∀ {n : ℕ} (j : Π _ : Finset.Iic n, I) (hj : StrictMono j),
          j ⟨0, mem_Iic.2 (Nat.zero_le n)⟩ = ⟨0, h0I⟩ →
            P.map (finiteCoordinateProjection j) = finiteDimensionalMeasure μ K j hj := by
  obtain ⟨κpath, hMarkovPath, hMarginals⟩ :=
    exists_pathKernel (hBot := Subtype.orderBot h0I) K hMarkov hConsistent
  exact existsUnique_pathMeasure_of_marginalKernel (hBot := Subtype.orderBot h0I)
    μ K κpath ⟨hMarkovPath, hMarginals⟩

end ProbabilityTheory.Kernel
