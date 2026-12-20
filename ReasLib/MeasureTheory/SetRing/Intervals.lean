/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.SetAlgebra
public import ReasLib.MeasureTheory.MeasurableSpace.Generate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Rings and algebras of intervals

Order-connected sets, and their bounded versions in a nonempty linear
order, form semirings of sets. On the real line, half-open intervals of
the form `(a, b]` can have a union outside that family, so they fail to
form a ring of sets.

Finite unions of bounded intervals form a ring but fail to form an algebra
because their complements can be unbounded. Allowing unbounded intervals
gives an algebra. Its generated σ-algebra also contains the set of natural
numbers, which cannot be written as a finite union of intervals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 1.
-/

@[expose] public section

open Set MeasureTheory MeasurableSpace
open scoped MeasureTheory

universe u

/-- The family of half-open intervals `(a, b]` with `a ≤ b` in a linear order. -/
def Set.IocFamily (α : Type u) [LinearOrder α] : Set (Set α) :=
  {s : Set α | ∃ a b : α, a ≤ b ∧ s = Ioc a b}

/-- The family of finite unions of bounded intervals in `ℝ`, expressed as finite unions of bounded
order-connected sets. -/
def Set.boundedIntervalUnionFamily : Set (Set ℝ) :=
  {s : Set ℝ |
    ∃ S : Finset (Set ℝ),
      (∀ t ∈ S, t.OrdConnected ∧ BddBelow t ∧ BddAbove t) ∧
        s = ⋃₀ (↑S : Set (Set ℝ))}

/-- The family of finite unions of arbitrary intervals in `ℝ`, expressed as finite unions of
order-connected sets. -/
def Set.intervalUnionFamily : Set (Set ℝ) :=
  {s : Set ℝ |
    ∃ S : Finset (Set ℝ),
      (∀ t ∈ S, t.OrdConnected) ∧ s = ⋃₀ (↑S : Set (Set ℝ))}

/-- The family of intervals `(a, b]` is not a ring of sets. -/
theorem MeasureTheory.not_isSetRing_IocFamily_real :
    ¬ IsSetRing (Set.IocFamily ℝ) := by
  intro hRing
  have h01 : Ioc (0 : ℝ) 1 ∈ (Set.IocFamily ℝ) := by
    refine ⟨0, 1, ?_, rfl⟩
    norm_num
  have h23 : Ioc (2 : ℝ) 3 ∈ (Set.IocFamily ℝ) := by
    exact ⟨2, 3, by norm_num, rfl⟩
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3 ∈ (Set.IocFamily ℝ) :=
    hRing.union_mem h01 h23
  rcases hUnion with ⟨a, b, _, hEq⟩
  -- The interval representation would force every point between `1` and `2` to belong as well.
  have h1 : (1 : ℝ) ∈ Ioc a b := by
    have hLeft : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3 := Or.inl hLeft
    rw [← hEq]
    exact this
  have h3 : (3 : ℝ) ∈ Ioc a b := by
    have hRight : (3 : ℝ) ∈ Ioc (2 : ℝ) 3 := by
      constructor <;> norm_num
    have : (3 : ℝ) ∈ Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3 := Or.inr hRight
    rw [← hEq]
    exact this
  have hMid : (2 : ℝ) ∈ Ioc a b := by
    rcases h1 with ⟨ha1, h1b⟩
    rcases h3 with ⟨ha3, h3b⟩
    constructor
    · linarith
    · linarith
  have hNotMid : (2 : ℝ) ∉ Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3 := by
    norm_num
  exact hNotMid <| by simpa [hEq] using hMid

/-- The order-connected subsets of a linear order form a semiring of sets. -/
lemma MeasureTheory.isSetSemiring_ordConnected {α : Type u} [LinearOrder α] :
    IsSetSemiring {s : Set α | s.OrdConnected} := by
  refine
    { empty_mem := ordConnected_empty
      inter_mem := ?_
      sdiff_eq_sUnion' := ?_ }
  · -- Intersections of ord-connected sets remain ord-connected.
    intro s hs t ht
    exact hs.inter ht
  · intro s hs t ht
    classical
    by_cases htEmpty : t = ∅
    · -- If the right operand is empty, the difference is just the left generator.
      refine ⟨{s}, ?_, ?_, ?_⟩
      · intro u hu
        have hu' : u = s := by simpa using hu
        simpa [hu'] using hs
      · intro u hu v hv hne
        have hu' : u = s := by simpa using hu
        have hv' : v = s := by simpa using hv
        exact False.elim (hne (hu'.trans hv'.symm))
      · simp [htEmpty]
    · -- Decompose `s \ t` using the two closure cuts of `t`.
      let upperCut : Set α := s ∩ ((↑(upperClosure t) : Set α)ᶜ)
      let lowerCut : Set α := s ∩ ((↑(lowerClosure t) : Set α)ᶜ)
      have hUpperCut : upperCut.OrdConnected := by
        -- The upper-cut is the intersection of `s` with a lower set.
        have hLower : IsLowerSet ((↑(upperClosure t) : Set α)ᶜ) := by
          exact isLowerSet_compl.mpr (UpperSet.upper _)
        exact hs.inter hLower.ordConnected
      have hLowerCut : lowerCut.OrdConnected := by
        -- The lower-cut is the intersection of `s` with an upper set.
        have hUpper : IsUpperSet ((↑(lowerClosure t) : Set α)ᶜ) := by
          exact isUpperSet_compl.mpr (LowerSet.lower _)
        exact hs.inter hUpper.ordConnected
      have hDisjCuts :
          Disjoint ((↑(upperClosure t) : Set α)ᶜ) ((↑(lowerClosure t) : Set α)ᶜ) := by
        -- A nonempty ord-connected set cannot lie simultaneously strictly above and strictly below
        -- the same point.
        rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff] at hx
        rcases Set.nonempty_iff_ne_empty.mpr htEmpty with ⟨y, hy⟩
        have hxy : x ≤ y := by
          exact le_of_lt (lt_of_not_ge fun hyx ↦ hx.1 ⟨y, hy, hyx⟩)
        exact hx.2 ⟨y, hy, hxy⟩
      have hUpperCutSubset : upperCut ⊆ s \ t := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        exact fun hxt ↦ hx.2 (subset_upperClosure hxt)
      have hLowerCutSubset : lowerCut ⊆ s \ t := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        exact fun hxt ↦ hx.2 (subset_lowerClosure hxt)
      have hDiffToCuts : ∀ ⦃x : α⦄, x ∈ s \ t → x ∈ upperCut ∨ x ∈ lowerCut := by
        intro x hx
        by_cases hxUpper : x ∈ (↑(upperClosure t) : Set α)
        · right
          refine ⟨hx.1, ?_⟩
          rw [Set.mem_compl_iff]
          intro hxLower
          have hx_mem_t : x ∈ t := by
            simpa only [ht.upperClosure_inter_lowerClosure] using
              show x ∈ (↑(upperClosure t) : Set α) ∩ ↑(lowerClosure t) from ⟨hxUpper, hxLower⟩
          exact hx.2 hx_mem_t
        · left
          exact ⟨hx.1, by simpa [Set.mem_compl_iff] using hxUpper⟩
      by_cases hCuts : upperCut = lowerCut
      · refine ⟨{upperCut}, ?_, ?_, ?_⟩
        · -- If the two cuts coincide, a singleton witness suffices.
          intro u hu
          have huEq : u = upperCut := by simpa using hu
          simpa [huEq] using hUpperCut
        · intro u hu v hv hne
          have huEq : u = upperCut := by simpa using hu
          have hvEq : v = upperCut := by simpa using hv
          exact False.elim (hne (huEq.trans hvEq.symm))
        · ext x
          constructor
          · intro hx
            rcases hDiffToCuts hx with hxCut | hxCut
            · exact Set.mem_sUnion.mpr ⟨upperCut, by simp, hxCut⟩
            · exact Set.mem_sUnion.mpr ⟨upperCut, by simp, hCuts ▸ hxCut⟩
          · intro hx
            rcases Set.mem_sUnion.mp hx with ⟨u, hu, hxu⟩
            have huEq : u = upperCut := by simpa using hu
            exact hUpperCutSubset (huEq ▸ hxu)
      · refine ⟨{upperCut, lowerCut}, ?_, ?_, ?_⟩
        · -- With distinct cuts, both members lie in the generator family.
          intro u hu
          have huEq : u = upperCut ∨ u = lowerCut := by
            simpa [hCuts] using hu
          rcases huEq with rfl | rfl
          · exact hUpperCut
          · exact hLowerCut
        · -- The distinct closure cuts are disjoint.
          intro u hu v hv hne
          have huEq : u = upperCut ∨ u = lowerCut := by
            simpa [hCuts] using hu
          have hvEq : v = upperCut ∨ v = lowerCut := by
            simpa [hCuts] using hv
          rcases huEq with rfl | rfl <;> rcases hvEq with rfl | rfl
          · exact False.elim (hne rfl)
          · exact Disjoint.mono inter_subset_right inter_subset_right hDisjCuts
          · exact Disjoint.symm <| Disjoint.mono inter_subset_right inter_subset_right hDisjCuts
          · exact False.elim (hne rfl)
        · -- The two closure cuts cover the whole difference.
          ext x
          constructor
          · intro hx
            rcases hDiffToCuts hx with hxCut | hxCut
            · exact Set.mem_sUnion.mpr ⟨upperCut, by simp [hCuts], hxCut⟩
            · exact Set.mem_sUnion.mpr ⟨lowerCut, by simp, hxCut⟩
          · intro hx
            rcases Set.mem_sUnion.mp hx with ⟨u, hu, hxu⟩
            have huEq : u = upperCut ∨ u = lowerCut := by
              simpa [hCuts] using hu
            rcases huEq with rfl | rfl
            · exact hUpperCutSubset hxu
            · exact hLowerCutSubset hxu

/-- The bounded order-connected subsets of a nonempty linear order form a semiring of sets. -/
lemma MeasureTheory.isSetSemiring_boundedOrdConnected {α : Type u} [LinearOrder α] [Nonempty α] :
    IsSetSemiring {s : Set α | s.OrdConnected ∧ BddBelow s ∧ BddAbove s} := by
  refine
    { empty_mem := by
        obtain ⟨a⟩ := ‹Nonempty α›
        exact ⟨ordConnected_empty, ⟨a, by simp⟩, ⟨a, by simp⟩⟩
      inter_mem := ?_
      sdiff_eq_sUnion' := ?_ }
  · -- Intersections preserve ord-connectedness and inherit both bounds.
    intro s hs t ht
    refine ⟨hs.1.inter ht.1, hs.2.1.mono inter_subset_left, hs.2.2.mono inter_subset_left⟩
  · intro s hs t ht
    classical
    obtain ⟨I, hI, hPairwise, hEq⟩ :=
      MeasureTheory.isSetSemiring_ordConnected.sdiff_eq_sUnion' s hs.1 t ht.1
    refine ⟨I, ?_, hPairwise, hEq⟩
    intro u hu
    have huSubset : u ⊆ s := by
      intro x hx
      have hxUnion : x ∈ ⋃₀ (↑I : Set (Set α)) := Set.mem_sUnion.mpr ⟨u, by simpa using hu, hx⟩
      have hxDiff : x ∈ s \ t := by simpa [hEq] using hxUnion
      exact hxDiff.1
    exact ⟨hI hu, hs.2.1.mono huSubset, hs.2.2.mono huSubset⟩

/-- `Set.intervalUnionFamily` is the `supClosure` of ord-connected
subsets of `ℝ`. -/
lemma Set.intervalUnionFamily_eq_supClosure :
    Set.intervalUnionFamily = supClosure {s : Set ℝ | s.OrdConnected} := by
  ext s
  constructor
  · intro hs
    rcases hs with ⟨S, hS, hEq⟩
    by_cases hne : S.Nonempty
    · -- A nonempty finite union is already one of the finite suprema in `supClosure`.
      have hSup : S.sup' hne id = s := by
        calc
          S.sup' hne id = S.sup id := Finset.sup'_eq_sup hne id
          _ = ⋃₀ (↑S : Set (Set ℝ)) := Finset.sup_id_set_eq_sUnion S
          _ = s := hEq.symm
      exact ⟨S, hne, hS, hSup⟩
    · -- The empty finite union is `∅`, which we repackage as the singleton family `{∅}`.
      have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hsEmpty : s = ∅ := by simpa [hS0] using hEq
      refine ⟨{∅}, by simp, ?_, ?_⟩
      · intro t ht
        have ht0 : t = ∅ := by simpa using ht
        simpa [ht0] using (ordConnected_empty : (∅ : Set ℝ).OrdConnected)
      · simp [hsEmpty]
  · intro hs
    rcases hs with ⟨S, hne, hS, hEq⟩
    -- Every finite sup in the closure is literally a finite union of generators.
    have hUnion : ⋃₀ (↑S : Set (Set ℝ)) = s := by
      calc
        ⋃₀ (↑S : Set (Set ℝ)) = S.sup id := (Finset.sup_id_set_eq_sUnion S).symm
        _ = S.sup' hne id := (Finset.sup'_eq_sup hne id).symm
        _ = s := hEq
    exact ⟨S, hS, hUnion.symm⟩

/-- `Set.boundedIntervalUnionFamily` is the `supClosure` of bounded
ord-connected subsets of `ℝ`. -/
lemma Set.boundedIntervalUnionFamily_eq_supClosure :
    Set.boundedIntervalUnionFamily =
      supClosure {s : Set ℝ | s.OrdConnected ∧ BddBelow s ∧ BddAbove s} := by
  ext s
  constructor
  · intro hs
    rcases hs with ⟨S, hS, hEq⟩
    by_cases hne : S.Nonempty
    · -- A nonempty bounded finite union is already one of the finite suprema in `supClosure`.
      have hSup : S.sup' hne id = s := by
        calc
          S.sup' hne id = S.sup id := Finset.sup'_eq_sup hne id
          _ = ⋃₀ (↑S : Set (Set ℝ)) := Finset.sup_id_set_eq_sUnion S
          _ = s := hEq.symm
      exact ⟨S, hne, hS, hSup⟩
    · -- The empty finite union is again reindexed by the singleton family `{∅}`.
      have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hsEmpty : s = ∅ := by simpa [hS0] using hEq
      refine ⟨{∅}, by simp, ?_, ?_⟩
      · intro t ht
        have ht0 : t = ∅ := by simpa using ht
        simp [ht0, ordConnected_empty]
      · simp [hsEmpty]
  · intro hs
    rcases hs with ⟨S, hne, hS, hEq⟩
    -- Every finite sup in the closure is literally a finite union of bounded generators.
    have hUnion : ⋃₀ (↑S : Set (Set ℝ)) = s := by
      calc
        ⋃₀ (↑S : Set (Set ℝ)) = S.sup id := (Finset.sup_id_set_eq_sUnion S).symm
        _ = S.sup' hne id := (Finset.sup'_eq_sup hne id).symm
        _ = s := hEq
    exact ⟨S, hS, hUnion.symm⟩

/-- The finite unions of bounded intervals form a ring on `ℝ`. -/
theorem MeasureTheory.isSetRing_boundedIntervalUnionFamily :
    IsSetRing Set.boundedIntervalUnionFamily := by
  -- Pass to the generator semiring of bounded ord-connected sets and use the
  -- canonical ring structure on its `supClosure`.
  simpa [Set.boundedIntervalUnionFamily_eq_supClosure] using
    (MeasureTheory.isSetSemiring_boundedOrdConnected (α := ℝ)).isSetRing_supClosure

/-- The finite unions of bounded intervals do not
form an algebra of sets. -/
theorem MeasureTheory.not_isSetAlgebra_boundedIntervalUnionFamily :
    ¬ IsSetAlgebra Set.boundedIntervalUnionFamily := by
  intro hA
  have hIcc : Icc (0 : ℝ) 1 ∈ Set.boundedIntervalUnionFamily := by
    -- A single bounded interval is one of the allowed generators.
    refine ⟨{Icc (0 : ℝ) 1}, ?_, ?_⟩
    · intro t ht
      have htIcc : t = Icc (0 : ℝ) 1 := by simpa using ht
      rcases htIcc with rfl
      exact
        ⟨ordConnected_Icc,
          ⟨⟨0, fun x hx ↦ hx.1⟩,
            ⟨1, fun x hx ↦ hx.2⟩⟩⟩
    · simp
  have hComplMem : (Icc (0 : ℝ) 1 : Set ℝ)ᶜ ∈ Set.boundedIntervalUnionFamily := hA.compl_mem hIcc
  have hNotBddAbove : ¬ BddAbove ((Icc (0 : ℝ) 1 : Set ℝ)ᶜ) := by
    intro hBdd
    rcases hBdd with ⟨M, hM⟩
    let x : ℝ := max (M + 1) 2
    have hBig : x ∈ (Icc (0 : ℝ) 1 : Set ℝ)ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_Icc]
      intro hx
      have hTwo : (2 : ℝ) ≤ x := le_max_right _ _
      linarith [hx.2, hTwo]
    have hLe : x ≤ M := hM hBig
    have hLt : M < x := by
      have hStep : M < M + 1 := by linarith
      exact lt_of_lt_of_le hStep (le_max_left _ _)
    exact not_lt_of_ge hLe hLt
  -- Every member of the bounded family is bounded above, so the complement of `Icc 0 1` cannot lie
  -- in the family.
  rcases hComplMem with ⟨S, hS, hEq⟩
  have hBddAbove : BddAbove (⋃₀ (↑S : Set (Set ℝ))) := by
    have hAll : ∀ t ∈ (↑S : Set (Set ℝ)), BddAbove t := by
      intro t ht
      exact (hS t (by simpa using ht)).2.2
    simpa [Set.sUnion_eq_biUnion] using
      (Set.Finite.bddAbove_biUnion (S := id) S.finite_toSet).2 hAll
  exact hNotBddAbove (hEq ▸ hBddAbove)

/-- Finite unions of ord-connected subsets of `ℝ` form a ring of sets. -/
lemma MeasureTheory.isSetRing_intervalUnionFamily :
    IsSetRing Set.intervalUnionFamily := by
  -- The unbounded interval family is the ring generated by the ord-connected semiring.
  simpa [Set.intervalUnionFamily_eq_supClosure] using
    (MeasureTheory.isSetSemiring_ordConnected (α := ℝ)).isSetRing_supClosure

/-- The finite unions of arbitrary intervals form an algebra on `ℝ`. -/
theorem MeasureTheory.isSetAlgebra_intervalUnionFamily :
    IsSetAlgebra Set.intervalUnionFamily := by
  -- Recover complements from the ring structure by subtracting from `univ`.
  have hRing : IsSetRing Set.intervalUnionFamily := MeasureTheory.isSetRing_intervalUnionFamily
  have hUniv : (univ : Set ℝ) ∈ Set.intervalUnionFamily := by
    refine ⟨{univ}, ?_, by simp⟩
    intro t ht
    have htUniv : t = univ := by simpa using ht
    simpa [htUniv] using (ordConnected_univ : (univ : Set ℝ).OrdConnected)
  exact isSetAlgebra_iff_univ_mem_and_isSetRing.mpr ⟨hUniv, hRing⟩

/-- An ord-connected subset of `ℝ` contained in the natural-number image
is finite. -/
private lemma MeasureTheory.ordConnected_subset_natCastRange_finite {s : Set ℝ} (hs : s.OrdConnected)
    (hsubset : s ⊆ Set.range fun n : ℕ ↦ (n : ℝ)) : s.Finite := by
  have hSubsingleton : s.Subsingleton := by
    intro x hx y hy
    rcases hsubset hx with ⟨m, rfl⟩
    rcases hsubset hy with ⟨n, rfl⟩
    by_contra hmn
    rcases lt_or_gt_of_ne hmn with hmn' | hnm'
    · -- A midpoint between two distinct natural points would lie in `s`, contradicting the
      -- discreteness of the natural-number image.
      have hmnNat : m < n := Nat.cast_lt.mp hmn'
      let z : ℝ := m + 1 / 2
      have hz_mem : z ∈ s := by
        refine hs.out hx hy ⟨?_, ?_⟩
        · norm_num [z]
        · have hsucc : ((m + 1 : ℕ) : ℝ) ≤ n := by
            exact_mod_cast Nat.succ_le_of_lt hmnNat
          have hz_lt : z < (n : ℝ) := by
            have hz_lt_succ : z < ((m + 1 : ℕ) : ℝ) := by
              dsimp [z]
              norm_num
            exact lt_of_lt_of_le hz_lt_succ hsucc
          exact le_of_lt hz_lt
      rcases hsubset hz_mem with ⟨k, hk⟩
      have hkLower : m < k := by
        have hmz : (m : ℝ) < z := by
          dsimp [z]
          norm_num
        have : (m : ℝ) < (k : ℝ) := by
          simpa [hk] using hmz
        exact_mod_cast this
      have hkUpper : k < m + 1 := by
        have : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by
          simpa [hk, z] using (show z < ((m + 1 : ℕ) : ℝ) by norm_num [z])
        exact_mod_cast this
      omega
    · -- The same midpoint contradiction works with the endpoints reversed.
      have hnmNat : n < m := Nat.cast_lt.mp hnm'
      let z : ℝ := n + 1 / 2
      have hz_mem : z ∈ s := by
        refine hs.out hy hx ⟨?_, ?_⟩
        · norm_num [z]
        · have hsucc : ((n + 1 : ℕ) : ℝ) ≤ m := by
            exact_mod_cast Nat.succ_le_of_lt hnmNat
          have hz_lt : z < (m : ℝ) := by
            have hz_lt_succ : z < ((n + 1 : ℕ) : ℝ) := by
              dsimp [z]
              norm_num
            exact lt_of_lt_of_le hz_lt_succ hsucc
          exact le_of_lt hz_lt
      rcases hsubset hz_mem with ⟨k, hk⟩
      have hkLower : n < k := by
        have hnz : (n : ℝ) < z := by
          dsimp [z]
          norm_num
        have : (n : ℝ) < (k : ℝ) := by
          simpa [hk] using hnz
        exact_mod_cast this
      have hkUpper : k < n + 1 := by
        have : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          simpa [hk, z] using (show z < ((n + 1 : ℕ) : ℝ) by norm_num [z])
        exact_mod_cast this
      omega
  exact hSubsingleton.finite

/-- The sigma-algebra generated by `Set.intervalUnionFamily`
strictly contains the family itself. -/
theorem MeasureTheory.generateFrom_intervalUnionFamily_ne_self :
    {s : Set ℝ | MeasurableSet[generateFrom Set.intervalUnionFamily] s} ≠
      Set.intervalUnionFamily := by
  let natCastRange : Set ℝ := Set.range fun n : ℕ ↦ (n : ℝ)
  have hSingletonMem : ∀ n : ℕ, ({(n : ℝ)} : Set ℝ) ∈ Set.intervalUnionFamily := by
    intro n
    -- A singleton is a one-piece finite union of ord-connected generators.
    refine ⟨{{(n : ℝ)}}, ?_, by simp⟩
    intro t ht
    have htSingleton : t = ({(n : ℝ)} : Set ℝ) := by simpa using ht
    simpa [htSingleton] using (ordConnected_singleton : ({(n : ℝ)} : Set ℝ).OrdConnected)
  have hNatRangeMeas :
      MeasurableSet[generateFrom Set.intervalUnionFamily] natCastRange := by
    -- The natural-number image is a countable union of singleton generators.
    have hEq : natCastRange = ⋃ n : ℕ, ({(n : ℝ)} : Set ℝ) := by
      ext x
      simp [natCastRange]
    rw [hEq]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom (hSingletonMem n)
  have hNatRangeNotMem : natCastRange ∉ Set.intervalUnionFamily := by
    intro hMem
    rcases hMem with ⟨S, hS, hEq⟩
    have hFinitePiece : ∀ t ∈ S, t.Finite := by
      intro t ht
      have htSubset : t ⊆ natCastRange := by
        intro x hx
        have hxUnion : x ∈ ⋃₀ (↑S : Set (Set ℝ)) := Set.mem_sUnion.mpr ⟨t, by simpa using ht, hx⟩
        simpa [natCastRange, hEq] using hxUnion
      exact MeasureTheory.ordConnected_subset_natCastRange_finite (hS t ht) htSubset
    have hFiniteUnion : (⋃₀ (↑S : Set (Set ℝ))).Finite :=
      S.finite_toSet.sUnion (by
        intro t ht
        exact hFinitePiece t (by simpa using ht))
    have hNatRangeFinite : natCastRange.Finite := by
      simpa [hEq] using hFiniteUnion
    have hNatRangeInfinite : natCastRange.Infinite := by
      simpa [natCastRange] using
        (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)) :
          (Set.range fun n : ℕ ↦ (n : ℝ)).Infinite)
    exact hNatRangeInfinite.not_finite hNatRangeFinite
  intro hEq
  have hNatRangeMem : natCastRange ∈ Set.intervalUnionFamily := by
    rw [← hEq]
    exact hNatRangeMeas
  exact hNatRangeNotMem hNatRangeMem

/-- The finite unions of arbitrary intervals do not
form a sigma-algebra. -/
theorem MeasureTheory.not_isSigmaAlgebra_intervalUnionFamily :
    ¬ MeasureTheory.IsSigmaAlgebra Set.intervalUnionFamily := by
  -- If the family were already a sigma-algebra, generation would not enlarge it.
  intro hSigma
  exact MeasureTheory.generateFrom_intervalUnionFamily_ne_self
    hSigma.generateFrom_eq
