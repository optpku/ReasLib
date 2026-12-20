/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.IdentDistrib
public import ReasLib.Probability.Independence.IID

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Equiv.Fintype

/-!
# Exchangeable families of random variables

A family is exchangeable when permuting any finite tuple of distinct
coordinates preserves its joint law. Equivalently, any two tuples indexed
by injections from the same finite set have identical distributions.
In particular, all coordinates have the same marginal law.

Exchangeability is preserved by injective reindexing, by applying a common
measurable function to the coordinates, and by pulling the family back
along a map with the prescribed law. Every i.i.d. family is exchangeable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory ProbabilityTheory

universe u v w

variable {I : Type u} {Ω : Type v} {E : Type w}

variable {J : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- A family `X` is exchangeable under `μ` if every finite injective coordinate tuple
has the same law after permuting its coordinates. Both tuple maps are almost everywhere
measurable under `μ`. -/
@[expose]
def IsExchangeable (X : I → Ω → E) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ ⦃n : ℕ⦄ (u : Fin n ↪ I) (σ : Equiv.Perm (Fin n)),
    IdentDistrib (fun ω i ↦ X (u (σ i)) ω) (fun ω i ↦ X (u i) ω) μ μ

namespace IsExchangeable

variable {X : I → Ω → E} {μ : Measure Ω}

/-- For an exchangeable family, a finite injective coordinate tuple has the same joint law
after any permutation of its coordinates. -/
theorem identDistrib_comp_perm (hX : IsExchangeable X μ) {n : ℕ} (u : Fin n ↪ I)
    (σ : Equiv.Perm (Fin n)) :
    IdentDistrib (fun ω i ↦ X (u (σ i)) ω) (fun ω i ↦ X (u i) ω) μ μ := by
  exact hX u σ

/-- Every pair of coordinates in an exchangeable family has the same marginal law. -/
theorem identDistrib (hX : IsExchangeable X μ) (i j : I) :
    IdentDistrib (X i) (X j) μ μ := by
  classical
  by_cases hij : i = j
  · let u : Fin 1 ↪ I :=
      ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
    -- Restrict the one-point tuple law to recover the scalar marginal.
    have htuple :
        IdentDistrib (fun ω k ↦ X (u ((1 : Equiv.Perm (Fin 1)) k)) ω) (fun ω k ↦ X (u k) ω) μ μ :=
      hX.identDistrib_comp_perm u 1
    have hproj :
        IdentDistrib (fun ω ↦ X (u ((1 : Equiv.Perm (Fin 1)) 0)) ω) (fun ω ↦ X (u 0) ω) μ μ :=
      htuple.comp (measurable_pi_apply 0)
    subst j
    exact hproj
  · let u : Fin 2 ↪ I := Function.Embedding.embFinTwo hij
    -- The swap on a two-point tuple exchanges the laws of `X i` and `X j`.
    have htuple :
        IdentDistrib (fun ω k ↦ X (u ((Equiv.swap 0 1) k)) ω) (fun ω k ↦ X (u k) ω) μ μ :=
      hX.identDistrib_comp_perm u (Equiv.swap 0 1)
    have hproj :
        IdentDistrib (fun ω ↦ X (u ((Equiv.swap 0 1) 0)) ω) (fun ω ↦ X (u 0) ω) μ μ :=
      htuple.comp (measurable_pi_apply 0)
    simpa only [u, Equiv.swap_apply_left, Function.Embedding.embFinTwo_apply_zero,
      Function.Embedding.embFinTwo_apply_one] using hproj.symm

/-- Injectively reindexing an exchangeable family preserves exchangeability under the same
measure. -/
theorem comp_embedding (hX : IsExchangeable X μ) (u : J ↪ I) :
    IsExchangeable (fun j ↦ X (u j)) μ := by
  intro n v σ
  -- Reindex the original exchangeable family along the composite embedding.
  exact hX (v.trans u) σ

end IsExchangeable

/-- Pulling identically distributed observables back along random
variables with the corresponding laws preserves identical distribution. -/
private theorem identDistrib_comp_hasLaw
    {Ω₁ Ω₂ Ξ₁ Ξ₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    [MeasurableSpace E]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {P : Measure Ξ₁} {Q : Measure Ξ₂}
    {f : Ω₁ → E} {g : Ω₂ → E} {X : Ξ₁ → Ω₁} {Y : Ξ₂ → Ω₂}
    (hfg : IdentDistrib f g μ ν) (hX : HasLaw X μ P) (hY : HasLaw Y ν Q) :
    IdentDistrib (f ∘ X) (g ∘ Y) P Q := by
  -- Proof comment: realize both pullbacks through the common law `Measure.map f μ`.
  let κ : Measure E := Measure.map f μ
  have hf : HasLaw f κ μ := ⟨hfg.aemeasurable_fst, rfl⟩
  have hg : HasLaw g κ ν := by
    refine ⟨hfg.aemeasurable_snd, ?_⟩
    simpa [κ] using hfg.map_eq.symm
  exact (hf.comp hX).identDistrib (hg.comp hY)

/-- Pulling an exchangeable family back along a map with the
prescribed law preserves exchangeability. -/
theorem IsExchangeable.comp_hasLaw
    {I Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure Ω'} {X : I → Ω → E} {T : Ω' → Ω}
    (hX : IsExchangeable X μ) (hT : HasLaw T μ ν) :
    IsExchangeable (fun i ω ↦ X i (T ω)) ν := by
  intro n u σ
  -- Proof comment: each finite tuple is pulled back from the source space along the same map.
  simpa only [Function.comp_def] using identDistrib_comp_hasLaw (hX u σ) hT hT

/-- Applying the same measurable map to every coordinate preserves exchangeability. -/
theorem IsExchangeable.comp_measurable {I T : Type*} [MeasurableSpace T]
    {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : I → Ω → E} {μ : Measure Ω} {f : E → T}
    (hX : IsExchangeable X μ) (hf : Measurable f) :
    IsExchangeable (fun i ω ↦ f (X i ω)) μ := by
  intro n u σ
  -- Proof comment: apply the tuple-law invariance of `X` and postcompose coordinatewise by `f`.
  have hIdent := hX u σ
  have hPost : Measurable (fun z : Fin n → E ↦ fun i ↦ f (z i)) := by
    refine Measurable.of_eval fun i ↦ ?_
    exact hf.comp (measurable_pi_apply i)
  simpa only [Function.comp_def] using hIdent.comp hPost

/-- Restricting two identically distributed finite tuples along the same coordinate embedding
preserves identical distribution. -/
private theorem identDistribRestrictTuple {μ : Measure Ω} {m n : ℕ} {F G : Ω → Fin m → E}
    (hFG : IdentDistrib F G μ μ) (a : Fin n ↪ Fin m) :
    IdentDistrib (fun ω i ↦ F ω (a i)) (fun ω i ↦ G ω (a i)) μ μ := by
  -- Compose the ambient tuple law with the measurable restriction map.
  have hrestrict : Measurable (fun z : Fin m → E ↦ fun i ↦ z (a i)) := by
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_pi_apply (a i)
  exact hFG.comp hrestrict

/-- A family is exchangeable if and only if every two injective tuples of indices of the same
finite length yield random vectors with the same joint law. -/
theorem isExchangeable_iff_identDistrib_of_pairwise_distinct (X : I → Ω → E)
    (μ : Measure Ω := by volume_tac) :
    IsExchangeable X μ ↔
      ∀ n, ∀ u v : Fin n ↪ I,
        IdentDistrib (fun ω i ↦ X (u i) ω) (fun ω i ↦ X (v i) ω) μ μ := by
  constructor
  · intro hX n u v
    classical
    -- Enumerate the union of both tuple ranges by a single finite embedding.
    let s : Set I := Set.range u ∪ Set.range v
    have hs : s.Finite := (Set.finite_range u).union (Set.finite_range v)
    obtain ⟨m, w, hw⟩ := hs.fin_embedding
    let aFun : Fin n → Fin m := fun i ↦
      w.invOfMemRange ⟨u i, by
        rw [hw]
        exact Or.inl (Set.mem_range_self i)⟩
    have haFun_injective : Function.Injective aFun := by
      intro i j hij
      apply u.injective
      simpa [aFun] using congrArg w hij
    let a : Fin n ↪ Fin m := ⟨aFun, haFun_injective⟩
    let bFun : Fin n → Fin m := fun i ↦
      w.invOfMemRange ⟨v i, by
        rw [hw]
        exact Or.inr (Set.mem_range_self i)⟩
    have hbFun_injective : Function.Injective bFun := by
      intro i j hij
      apply v.injective
      simpa [bFun] using congrArg w hij
    let b : Fin n ↪ Fin m := ⟨bFun, hbFun_injective⟩
    have ha_apply : ∀ i, w (a i) = u i := by
      intro i
      simp [a, aFun]
    have hb_apply : ∀ i, w (b i) = v i := by
      intro i
      simp [b, bFun]
    obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair b a b.injective a.injective
    -- Reorder the ambient tuple indexed by `w`, then restrict back to the chosen coordinates.
    have hambient : IdentDistrib (fun ω i ↦ X (w (ρ i)) ω) (fun ω i ↦ X (w i) ω) μ μ :=
      hX.identDistrib_comp_perm w ρ
    have hrestricted :
        IdentDistrib (fun ω i ↦ X (w (ρ (b i))) ω) (fun ω i ↦ X (w (b i)) ω) μ μ :=
      identDistribRestrictTuple hambient b
    simpa [hρ, ha_apply, hb_apply] using hrestricted
  · intro h n u σ
    -- Specialize the injective-index criterion to the tuple `u` and its permuted version.
    exact h n (σ.toEmbedding.trans u) u

/-- An independent, identically distributed family of random variables is exchangeable. -/
theorem IsIID.isExchangeable {X : I → Ω → E} {μ : Measure Ω} (hX : IsIID X μ) :
    IsExchangeable X μ := by
  refine (isExchangeable_iff_identDistrib_of_pairwise_distinct X μ).2 ?_
  intro n u v
  exact IdentDistrib.pi (fun i ↦ hX.identDistrib (u i) (v i))
    (hX.iIndepFun.precomp u.injective) (hX.iIndepFun.precomp v.injective)
