/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.UniformOn
public import ReasLib.Probability.Exchangeability

import Mathlib.Logic.Equiv.Fintype

/-!
# Uniform laws on binary words of fixed weight

The weight of a binary word is the number of true coordinates. Coordinate
permutations preserve both the set of words of a given weight and its uniform
measure. Consequently, the process that reads the coordinates under this
measure is exchangeable, as in sampling black and white entries without
replacement.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- The set of binary words of length `N` containing exactly `M` black entries. -/
@[expose] def binaryWordsWithWeight (N M : ℕ) : Set (Fin N → Bool) :=
  {x | (Finset.univ.filter fun i : Fin N ↦ x i).card = M}

/-- A binary word has weight `M` precisely when exactly `M` of its coordinates are true. -/
@[simp] theorem mem_binaryWordsWithWeight {N M : ℕ} (x : Fin N → Bool) :
    x ∈ binaryWordsWithWeight N M ↔ (Finset.univ.filter fun i : Fin N ↦ x i).card = M :=
  Iff.rfl

/-- A coordinate permutation acts on binary words by precomposing with its inverse. -/
@[expose] def permuteBinaryWord {N : ℕ} (ρ : Equiv.Perm (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  Equiv.piCongrLeft' (fun _ ↦ Bool) ρ x

/-- The coordinate at `i` after applying `ρ` is the original coordinate at `ρ.symm i`. -/
@[simp] theorem permuteBinaryWord_apply {N : ℕ} (ρ : Equiv.Perm (Fin N))
    (x : Fin N → Bool) (i : Fin N) : permuteBinaryWord ρ x i = x (ρ.symm i) :=
  rfl

/-- Permuting coordinates preserves membership in the set of binary words of fixed weight. -/
private theorem permuteBinaryWord_mem_binaryWordsWithWeight_iff {N M : ℕ}
    (ρ : Equiv.Perm (Fin N)) (x : Fin N → Bool) :
    permuteBinaryWord ρ x ∈ binaryWordsWithWeight N M ↔ x ∈ binaryWordsWithWeight N M := by
  classical
  have hcard :
      (Finset.univ.filter fun i : Fin N ↦ x (ρ.symm i)).card =
        (Finset.univ.filter fun i : Fin N ↦ x i).card := by
    refine Finset.card_nbij (fun i : Fin N ↦ ρ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      exact hi
    · intro i hi j hj hij
      exact ρ.symm.injective hij
    · intro j hj
      refine ⟨ρ j, ?_, by simp⟩
      simpa using hj
  -- Proof comment: the finite filter selecting the black positions is carried bijectively onto the
  -- original one by `ρ.symm`.
  simpa [binaryWordsWithWeight, permuteBinaryWord, Equiv.piCongrLeft'_apply] using
    congrArg (fun n ↦ n = M) hcard

/-- The uniform measure on binary words with exactly `M` black entries is invariant under
coordinate permutations. -/
private theorem map_permuteBinaryWord_uniformOn_eq_self {N M : ℕ}
    (ρ : Equiv.Perm (Fin N)) :
    Measure.map (permuteBinaryWord ρ) (uniformOn (binaryWordsWithWeight N M)) =
      uniformOn (binaryWordsWithWeight N M) := by
  classical
  let s : Finset (Fin N → Bool) :=
    Finset.univ.filter fun x ↦ x ∈ binaryWordsWithWeight N M
  have hs :
      (binaryWordsWithWeight N M : Set (Fin N → Bool)) = (s : Set (Fin N → Bool)) := by
    ext z
    simp [s]
  -- Proof comment: on the countable space `Fin N → Bool`, it is enough to compare singleton
  -- masses. The permutation sends a singleton back to the singleton of the inverse image, and the
  -- previous support-invariance lemma shows that both singleton masses coincide.
  apply Measure.ext_of_singleton
  intro x
  have hpreimage :
      (permuteBinaryWord ρ) ⁻¹' ({x} : Set (Fin N → Bool)) =
        {permuteBinaryWord ρ.symm x} := by
    ext z
    constructor
    · intro hz
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
      ext i
      have hzi := congrArg (fun f : Fin N → Bool ↦ f (ρ i)) hz
      simpa [permuteBinaryWord, Equiv.piCongrLeft'_apply] using hzi
    · intro hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      ext i
      simp [permuteBinaryWord, Equiv.piCongrLeft'_apply]
  have hmem : permuteBinaryWord ρ.symm x ∈ s ↔ x ∈ s := by
    simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using
      permuteBinaryWord_mem_binaryWordsWithWeight_iff (N := N) (M := M) ρ.symm x
  rw [Measure.map_apply (Measurable.of_discrete : Measurable (permuteBinaryWord ρ))
      (measurableSet_singleton x), hpreimage]
  rw [hs]
  rw [show ({permuteBinaryWord ρ.symm x} : Set (Fin N → Bool)) =
      ((({permuteBinaryWord ρ.symm x} : Finset (Fin N → Bool)) : Set (Fin N → Bool))) by
        ext y
        simp,
    show ({x} : Set (Fin N → Bool)) = ((({x} : Finset (Fin N → Bool)) : Set (Fin N → Bool))) by
        ext y
        simp]
  rw [uniformOn_apply_finset, uniformOn_apply_finset]
  by_cases hx : x ∈ s <;>
    simp [Finset.inter_singleton, hmem, hx]

/-- Drawing without replacement from an urn with `M` black entries among `N` total entries
gives an exchangeable coordinate process under the uniform law on the fixed-weight words. -/
theorem isExchangeable_uniformOn_binaryWordsWithWeight (N M : ℕ) :
    IsExchangeable (fun i (x : Fin N → Bool) ↦ x i)
      (uniformOn (binaryWordsWithWeight N M)) := by
  classical
  refine (isExchangeable_iff_identDistrib_of_pairwise_distinct
    (X := fun i (x : Fin N → Bool) ↦ x i)
    (μ := uniformOn (binaryWordsWithWeight N M))).2 ?_
  intro n u v
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair v u v.injective u.injective
  let τ : (Fin N → Bool) → (Fin N → Bool) := permuteBinaryWord ρ
  have hτ_measure :
      Measure.map τ (uniformOn (binaryWordsWithWeight N M)) =
        uniformOn (binaryWordsWithWeight N M) :=
    map_permuteBinaryWord_uniformOn_eq_self (N := N) (M := M) ρ
  have htuple :
      (fun x i ↦ (τ x) (u i)) = fun x i ↦ x (v i) := by
    funext x
    ext i
    have hρi := congrArg ρ.symm (hρ i)
    simpa [τ, permuteBinaryWord, Equiv.piCongrLeft'_apply] using (congrArg x hρi).symm
  refine ⟨(Measurable.of_discrete :
      Measurable (fun x : Fin N → Bool ↦ fun i ↦ x (u i))).aemeasurable,
    (Measurable.of_discrete :
      Measurable (fun x : Fin N → Bool ↦ fun i ↦ x (v i))).aemeasurable,
    ?_⟩
  -- Proof comment: transport the sample-space law by the permutation matching `v` to `u`, then
  -- rewrite the tuple extractor along the pointwise identity `hρ`.
  calc
    Measure.map (fun x : Fin N → Bool ↦ fun i ↦ x (u i))
        (uniformOn (binaryWordsWithWeight N M))
      =
        Measure.map (fun x : Fin N → Bool ↦ fun i ↦ x (u i))
          (Measure.map τ (uniformOn (binaryWordsWithWeight N M))) := by
            rw [hτ_measure]
    _ =
        Measure.map (fun x : Fin N → Bool ↦ fun i ↦ (τ x) (u i))
          (uniformOn (binaryWordsWithWeight N M)) := by
            exact Measure.map_map
              (Measurable.of_discrete : Measurable (fun x : Fin N → Bool ↦ fun i ↦ x (u i)))
              (Measurable.of_discrete : Measurable τ)
    _ =
        Measure.map (fun x : Fin N → Bool ↦ fun i ↦ x (v i))
          (uniformOn (binaryWordsWithWeight N M)) := by
            rw [htuple]

end ProbabilityTheory
