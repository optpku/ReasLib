/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.AddContent.Continuity
public import ReasLib.MeasureTheory.SetAlgebra.FiniteCofinite
import Mathlib.Tactic.Push
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# An additive content on finite and cofinite sets

The content assigns zero to finite sets and infinity to infinite sets. On a
countably infinite carrier it is continuous at the empty set, since a
decreasing sequence with empty intersection and a finite-mass stage is
eventually empty. Countable subadditivity fails on the cover of the carrier
by its singletons, each of which has mass zero.
-/

public section

open Set Filter
open scoped Classical ENNReal Topology

universe u

namespace MeasureTheory.AddContent

variable {Ω : Type u}

/-- The set function that assigns mass `0` to finite sets and mass `∞` to infinite sets. -/
private noncomputable def finiteCofiniteValue (Ω : Type u) (s : Set Ω) : ENNReal :=
  if s.Finite then (0 : ENNReal) else ∞

private theorem finiteCofiniteValue_empty (Ω : Type u) :
    finiteCofiniteValue Ω ∅ = 0 := by
  simp [finiteCofiniteValue]

/-- A decreasing sequence with empty intersection and one finite stage is eventually empty. -/
private theorem eventually_eq_empty_of_antitone_iInter_eq_empty_of_finite
    {s : ℕ → Set Ω} (hanti : Antitone s) (hInter : (⋂ n, s n) = (∅ : Set Ω))
    {N : ℕ} (hfinite : (s N).Finite) :
    ∃ M, ∀ n ≥ M, s n = ∅ := by
  classical
  have hEventuallyNotMem : ∀ x ∈ s N, ∃ m ≥ N, x ∉ s m := by
    intro x hx
    by_contra hx'
    push Not at hx'
    have hxInter : x ∈ ⋂ n, s n := by
      refine mem_iInter.mpr ?_
      intro n
      by_cases hn : n < N
      · exact hanti (Nat.le_of_lt hn) hx
      · exact hx' n (le_of_not_gt hn)
    simp [hInter] at hxInter
  let witness : Ω → ℕ := fun x ↦
    if hx : x ∈ s N then Nat.find (hEventuallyNotMem x hx) else N
  let M := max N (hfinite.toFinset.sup witness)
  refine ⟨M, ?_⟩
  intro n hn
  ext x
  constructor
  · intro hx
    -- Any point in a sufficiently late set lies in the finite stage `s N`.
    have hNn : N ≤ n := le_trans (Nat.le_max_left _ _) hn
    have hxN : x ∈ s N := hanti hNn hx
    have hxFinset : x ∈ hfinite.toFinset := by
      simpa using hxN
    have hw_le : witness x ≤ n := by
      exact le_trans (Finset.le_sup hxFinset) (le_trans (Nat.le_max_right _ _) hn)
    have hxWitnessNot : x ∉ s (witness x) := by
      rw [show witness x = Nat.find (hEventuallyNotMem x hxN) by simp [witness, hxN]]
      exact (Nat.find_spec (hEventuallyNotMem x hxN)).2
    exact (hxWitnessNot (hanti hw_le hx)).elim
  · simp

-- Proof sketch: if the finite disjoint union is finite, then every summand is finite and both sides
-- are `0`. If the union is infinite and cofinite, an infinite cofinite summand forces both
-- sides to be `∞`.
private theorem finiteCofiniteValue_sUnion (Ω : Type u) (I : Finset (Set Ω))
    (hI : ↑I ⊆ MeasureTheory.finiteOrCofiniteFamily Ω)
    (hdis : PairwiseDisjoint (I : Set (Set Ω)) id)
    (hmem : ⋃₀ ↑I ∈ MeasureTheory.finiteOrCofiniteFamily Ω) :
    finiteCofiniteValue Ω (⋃₀ ↑I) =
      ∑ u ∈ I, finiteCofiniteValue Ω u := by
  classical
  set U : Set Ω := ⋃₀ (↑I : Set (Set Ω))
  by_cases hfinite : U.Finite
  · -- If the union is finite, every summand is finite as a subset of that union.
    have hSummandFinite : ∀ u ∈ I, u.Finite := by
      intro u hu
      refine hfinite.subset ?_
      simpa [U] using (subset_sUnion_of_mem hu : u ⊆ ⋃₀ (↑I : Set (Set Ω)))
    have hsum_zero :
        ∑ u ∈ I, finiteCofiniteValue Ω u = 0 := by
      refine Finset.sum_eq_zero ?_
      intro u hu
      simp [finiteCofiniteValue, hSummandFinite u hu]
    calc
      finiteCofiniteValue Ω U = 0 := by
        simp [finiteCofiniteValue, hfinite]
      _ = ∑ u ∈ I, finiteCofiniteValue Ω u := hsum_zero.symm
  · -- If the union is infinite but still finite-or-cofinite, its complement is finite.
    have hUnionCofinite : Uᶜ.Finite := by
      simpa [MeasureTheory.finiteOrCofiniteFamily, hfinite] using hmem
    have hUnionFiniteOfAllFinite :
        ∀ {J : Finset (Set Ω)}, (∀ u ∈ J, u.Finite) → (⋃₀ (↑J : Set (Set Ω))).Finite := by
      intro J hAllFinite
      induction J using Finset.induction with
      | empty =>
          simp
      | insert u J huJ ih =>
          have huFinite : u.Finite := hAllFinite u (by simp)
          have hJFinite : (⋃₀ (↑J : Set (Set Ω))).Finite := by
            apply ih
            intro t ht
            exact hAllFinite t (by simp [ht])
          simpa [Finset.coe_insert, Set.sUnion_insert] using huFinite.union hJFinite
    have hNotAllFinite : ¬ ∀ u ∈ I, u.Finite := by
      intro hAllFinite
      exact hfinite (hUnionFiniteOfAllFinite hAllFinite)
    have hExistsInfinite : ∃ u ∈ I, ¬ u.Finite := by
      by_contra h
      exact hNotAllFinite <| by
        intro u hu
        by_contra hu_not_finite
        exact h ⟨u, hu, hu_not_finite⟩
    rcases hExistsInfinite with ⟨u0, hu0, hu0_not_finite⟩
    have hu0ComplFinite : u0ᶜ.Finite := by
      simpa [MeasureTheory.finiteOrCofiniteFamily, hu0_not_finite] using hI hu0
    have hOtherFinite : ∀ u ∈ I, u ≠ u0 → u.Finite := by
      intro u hu hne
      have hdisjoint : ∀ ⦃x : Ω⦄, x ∈ u → x ∈ u0 → False := by
        simpa [Set.disjoint_left] using hdis hu hu0 hne
      refine hu0ComplFinite.subset ?_
      intro x hx
      rw [Set.mem_compl_iff]
      exact fun hxu0 ↦ hdisjoint hx hxu0
    have hsum_eq_top :
        ∑ u ∈ I, finiteCofiniteValue Ω u = ∞ := by
      rw [Finset.sum_eq_single_of_mem u0 hu0]
      · simp [finiteCofiniteValue, hu0_not_finite]
      · intro u hu hne
        simp [finiteCofiniteValue, hOtherFinite u hu hne]
    calc
      finiteCofiniteValue Ω U = ∞ := by
        simp [finiteCofiniteValue, hfinite]
      _ = ∑ u ∈ I, finiteCofiniteValue Ω u := hsum_eq_top.symm

/-- The content on the finite-or-cofinite family that assigns `0` to finite sets and `∞` to
infinite sets. -/
noncomputable def finiteCofinite (Ω : Type u) :
    AddContent ENNReal (MeasureTheory.finiteOrCofiniteFamily Ω) where
  toFun := finiteCofiniteValue Ω
  empty' := finiteCofiniteValue_empty Ω
  sUnion' := finiteCofiniteValue_sUnion Ω

/-- The finite-or-cofinite content evaluates to `0` on finite sets and `∞` on infinite sets. -/
@[simp] theorem finiteCofinite_apply (Ω : Type u) (s : Set Ω) :
    finiteCofinite Ω s = if s.Finite then (0 : ENNReal) else ∞ := by
  unfold finiteCofinite
  rfl

-- A finite mass implies a finite stage. Antitonicity and the empty intersection then force
-- eventual emptiness, so the values are eventually `0` and converge to `0`.
/-- The finite-or-cofinite content is `∅`-continuous on a countably infinite ambient set. -/
instance finiteCofinite_isContinuousAtEmpty (Ω : Type u) [Countable Ω]
    [Infinite Ω] :
    AddContent.IsContinuousAtEmpty (finiteCofinite Ω) := by
  refine ⟨?_⟩
  intro s hs hdecr hfin
  rcases hfin with ⟨N, hN⟩
  -- A finite value can only occur on a finite set because the content takes values `0` and `∞`.
  have hsNFinite : (s N).Finite := by
    by_contra hsN_not_finite
    simp [finiteCofinite_apply, hsN_not_finite] at hN
  -- Once the decreasing tail is eventually empty, the content sequence is eventually constant `0`.
  obtain ⟨M, hM⟩ :=
    eventually_eq_empty_of_antitone_iInter_eq_empty_of_finite
      hdecr.antitone hdecr.iInter_eq hsNFinite
  have hEventuallyZero :
      (finiteCofinite Ω ∘ s) =ᶠ[atTop] fun _ ↦ (0 : ENNReal) := by
    refine Filter.eventually_atTop.2 ⟨M, ?_⟩
    intro n hn
    rw [Function.comp_apply, hM n hn, finiteCofinite_apply]
    simp
  exact Tendsto.congr' hEventuallyZero.symm tendsto_const_nhds

-- Proof sketch: apply σ-subadditivity to a countable cover of the ambient space by
-- singletons; the left-hand side is `∞` while the right-hand side is `0`.
/-- The finite-or-cofinite content is not σ-subadditive on a countably infinite ambient set. -/
theorem finiteCofinite_not_isSigmaSubadditive (Ω : Type u) [Countable Ω]
    [Infinite Ω] :
    ¬ (finiteCofinite Ω).IsSigmaSubadditive := by
  intro hsub
  obtain ⟨g, hsurj⟩ := exists_surjective_nat Ω
  let f : ℕ → Set Ω := fun n ↦ {g n}
  have hf : ∀ n, f n ∈ MeasureTheory.finiteOrCofiniteFamily Ω := by
    intro n
    simp [f, MeasureTheory.finiteOrCofiniteFamily]
  have hUnion_eq : (⋃ n, f n) = Set.univ := by
    rw [show (⋃ n, f n) = Set.range g from Set.iUnion_singleton_eq_range g,
      hsurj.range_eq]
  have hUnion_mem : (⋃ n, f n) ∈ MeasureTheory.finiteOrCofiniteFamily Ω := by
    rw [hUnion_eq]
    simp [MeasureTheory.finiteOrCofiniteFamily]
  have hineq := hsub hf hUnion_mem
  -- The singleton values are zero and the value on the whole space is infinite.
  have huniv_value : finiteCofinite Ω Set.univ = ∞ := by
    have huniv_not_finite : ¬ (Set.univ : Set Ω).Finite := by
      simpa using (Set.infinite_univ : (Set.univ : Set Ω).Infinite)
    simp [finiteCofinite_apply, huniv_not_finite]
  have hsingleton_value : ∀ n, finiteCofinite Ω (f n) = 0 := by
    intro n
    rw [finiteCofinite_apply]
    simp [f]
  have htsum_zero : ∑' n, finiteCofinite Ω (f n) = 0 := by
    calc
      ∑' n, finiteCofinite Ω (f n) = ∑' n, (0 : ENNReal) := by
        refine tsum_congr hsingleton_value
      _ = 0 := tsum_zero
  rw [hUnion_eq, huniv_value, htsum_zero] at hineq
  exact (not_le_of_gt (by simp : (0 : ENNReal) < ∞)) hineq

/-- An `ENNReal`-valued additive content on a set semiring can fail countable subadditivity. -/
theorem exists_not_isSigmaSubadditive :
    ∃ (α : Type u) (C : Set (Set α)), IsSetSemiring C ∧
      ∃ m : AddContent ENNReal C, ¬ m.IsSigmaSubadditive := by
  refine ⟨ULift.{u} ℕ, finiteOrCofiniteFamily (ULift.{u} ℕ), ?_,
    finiteCofinite (ULift.{u} ℕ), ?_⟩
  · exact (finiteOrCofiniteFamily_isSetAlgebra (ULift.{u} ℕ)).isSetRing.isSetSemiring
  · exact finiteCofinite_not_isSigmaSubadditive (ULift.{u} ℕ)

/-- On a countably infinite set, the content assigning mass `0` to finite sets and
mass `∞` to infinite sets is `∅`-continuous and fails the canonical premeasure predicate
`AddContent.IsSigmaSubadditive`. -/
theorem finiteCofinite_continuousAtEmpty_not_isSigmaSubadditive (Ω : Type u)
    [Countable Ω] [Infinite Ω] :
    AddContent.IsContinuousAtEmpty (finiteCofinite Ω) ∧
      ¬ (finiteCofinite Ω).IsSigmaSubadditive := by
  exact ⟨inferInstance, finiteCofinite_not_isSigmaSubadditive Ω⟩

end MeasureTheory.AddContent
