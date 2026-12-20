/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.Blocker
public import ReasLib.Combinatorics.BlockingPair
public import ReasLib.Optimization.IntegerProgramming.SetFamily
public import ReasLib.Optimization.MinimumWeightSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Defs

/-!
# Set covering and blockers

A binary vector satisfies the incidence-matrix covering constraints exactly when its support
meets every set in the given family. The support-minimal feasible vectors are the
characteristic vectors of the minimal transversals, which form the blocker.

For a blocking pair and nonnegative weights, the module relates the covering problem to
minimum-weight selection from a family whose minimal members form the other side of the pair.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.3.
-/

open scoped BigOperators

public section

namespace SetTransversal

section SetCovering

variable {α : Type}

/-- The characteristic vector `χ_s` of a finite subset `s` of the ground set. -/
def characteristicVector [DecidableEq α] (s : Finset α) : α → ℤ :=
  fun e ↦ if e ∈ s then 1 else 0

namespace SetCoveringNotation

/-- Lean surface for the textbook characteristic vector `χ_s`, written as `χ_{s}`. -/
scoped macro:max "χ_{" s:term "}" : term =>
  `(characteristicVector $s)

end SetCoveringNotation

open scoped SetCoveringNotation

/-- The support of the characteristic vector `χ_s` is exactly `s`, viewed canonically as a set. -/
theorem support_characteristicVector [DecidableEq α] (s : Finset α) :
    Function.support (χ_{s}) = (s : Set α) := by
  ext e
  simp [characteristicVector, Function.mem_support]

/-- A member `x` of a family of vectors is minimal for support inclusion when every competing
member whose support is contained in the support of `x` has the same support. -/
def IsMinimalSupportMember (X : Set (α → ℤ)) (x : α → ℤ) : Prop :=
  x ∈ X ∧
    ∀ ⦃y : α → ℤ⦄,
      y ∈ X →
        Function.support y ⊆ Function.support x →
          Function.support x ⊆ Function.support y

/-- Unfolding specification for `IsMinimalSupportMember`. -/
theorem isMinimalSupportMember_iff
    {X : Set (α → ℤ)} {x : α → ℤ} :
    IsMinimalSupportMember X x ↔
      x ∈ X ∧
        ∀ ⦃y : α → ℤ⦄,
          y ∈ X →
            Function.support y ⊆ Function.support x →
              Function.support x ⊆ Function.support y :=
  Iff.rfl

section FiniteGround

variable {n : ℕ}

/-- The finite family of binary integer vectors satisfying the covering inequalities indexed by `T`. -/
def incidenceSetCoveringFamily (T : Finset (Finset (Fin n))) : Set (Fin n → ℤ) :=
  {x | (∀ e, x e = 0 ∨ x e = 1) ∧ ∀ t ∈ T, 1 ≤ t.sum x}

/-- Membership in `S^C(incidenceMatrix T)` is exactly the binary condition together with the
covering inequalities indexed by the members of `T`. -/
theorem mem_incidenceSetCoveringFamily_iff
    {T : Finset (Finset (Fin n))} {x : Fin n → ℤ} :
    x ∈ incidenceSetCoveringFamily T ↔
      (∀ e, x e = 0 ∨ x e = 1) ∧ ∀ t ∈ T, 1 ≤ t.sum x :=
  Iff.rfl

namespace SetCoveringNotation

/-- Lean surface for the textbook notation `S^C(incidenceMatrix T)`. -/
scoped macro:max "S^C(incidenceMatrix " T:term ")" : term =>
  `(incidenceSetCoveringFamily $T)

end SetCoveringNotation

open scoped SetCoveringNotation

/-- the support filter on `Finset.univ` is exactly `Function.support`
for a vector on `Fin n`. -/
theorem supportFilter_eq_support (x : Fin n → ℤ) :
    ((Finset.univ.filter fun e ↦ x e ≠ 0 : Finset (Fin n)) : Set (Fin n)) =
      Function.support x := by
  -- On a finite ground set, support is just the filter of nonzero coordinates.
  ext e
  simp [Function.mem_support]

/-- a binary integer-valued vector is pointwise nonnegative. -/
theorem binary_nonneg
    {x : Fin n → ℤ} (hx01 : ∀ e, x e = 0 ∨ x e = 1) :
    ∀ e, 0 ≤ x e := by
  intro e
  rcases hx01 e with h0 | h1
  · simp [h0]
  · simp [h1]

/-- for a binary vector, the covering inequality on a row `t` is
equivalent to the support of `x` meeting `t`. -/
theorem one_le_sum_iff_supportInter_nonempty
    {t : Finset (Fin n)} {x : Fin n → ℤ}
    (hx01 : ∀ e, x e = 0 ∨ x e = 1) :
    1 ≤ t.sum x ↔ (Function.support x ∩ (t : Set (Fin n))).Nonempty := by
  classical
  constructor
  · intro hsum
    -- If no support point lies on `t`, then every term in the row sum vanishes.
    by_contra hEmpty
    have hZero : ∀ e ∈ t, x e = 0 := by
      intro e he
      by_contra hxne
      exact hEmpty ⟨e, hxne, he⟩
    have hsumZero : t.sum x = 0 := by
      refine Finset.sum_eq_zero ?_
      intro e he
      exact hZero e he
    have hFalse : ¬ ((1 : ℤ) ≤ 0) := by
      decide
    have hOneLeZero : (1 : ℤ) ≤ 0 := by
      rwa [hsumZero] at hsum
    exact hFalse hOneLeZero
  · rintro ⟨e, heSupport, heMem⟩
    have hxe : x e = 1 := by
      rcases hx01 e with h0 | h1
      · exact False.elim (heSupport h0)
      · exact h1
    -- A support witness contributes at least `1` to the row sum,
    -- and all other terms are nonnegative.
    have hSingle :
        x e ≤ t.sum x := by
      exact Finset.single_le_sum (fun i hi ↦ binary_nonneg hx01 i) heMem
    simpa [hxe] using hSingle

/-- the support filter of a vector is a transversal exactly when the
support of the vector meets every member of `T`. -/
theorem supportFilter_isTransversal_of_hits
    {T : Finset (Finset (Fin n))} {x : Fin n → ℤ}
    (hxHits : ∀ t ∈ T, (Function.support x ∩ (t : Set (Fin n))).Nonempty) :
    Clutter.IsTransversal Finset.univ (T : Set (Finset (Fin n)))
      (Finset.univ.filter fun e ↦ x e ≠ 0) := by
  refine Clutter.IsTransversal.ofSubsetGroundAndHits (Finset.filter_subset _ _) ?_
  intro t ht
  rcases hxHits t ht with ⟨e, heSupport, heMem⟩
  -- A support witness for `x` becomes a concrete point of the filtered transversal.
  refine ⟨e, ?_⟩
  rw [Finset.mem_inter]
  exact ⟨heMem, by simpa [Function.mem_support] using heSupport⟩

/-- a binary vector is exactly the characteristic vector of its
support filter. -/
theorem eq_characteristicVector_supportFilter_of_binary
    {x : Fin n → ℤ} (hx01 : ∀ e, x e = 0 ∨ x e = 1) :
    x = χ_{Finset.univ.filter fun e ↦ x e ≠ 0} := by
  -- Each coordinate is either the zero branch or the one branch of the characteristic vector.
  funext e
  by_cases hx0 : x e = 0
  · have heNotMem : e ∉ Finset.univ.filter fun a ↦ x a ≠ 0 := by
      simp [hx0]
    simp [characteristicVector, heNotMem, hx0]
  · have hxe : x e = 1 := by
      rcases hx01 e with h0 | h1
      · exact False.elim (hx0 h0)
      · exact h1
    have heMem : e ∈ Finset.univ.filter fun a ↦ x a ≠ 0 := by
      simp [hx0]
    simp [characteristicVector, heMem, hxe]

/-- For the incidence matrix of `T`, membership in `S^C(incidenceMatrix T)` is exactly the
condition that `x` is binary and that its support meets every member of `T`. -/
theorem mem_setCoveringFamily_incidenceMatrix_iff
    {T : Finset (Finset (Fin n))} {x : Fin n → ℤ} :
    x ∈ S^C(incidenceMatrix T) ↔
      (∀ e, x e = 0 ∨ x e = 1) ∧
        ∀ t ∈ T, (Function.support x ∩ (t : Set (Fin n))).Nonempty := by
  constructor
  · intro hx
    rw [mem_incidenceSetCoveringFamily_iff] at hx
    rcases hx with ⟨hx01, hxCover⟩
    refine ⟨hx01, ?_⟩
    intro t ht
    -- Rewrite each covering inequality into the support-hitting condition on `t`.
    exact (one_le_sum_iff_supportInter_nonempty hx01).mp (hxCover t ht)
  · rintro ⟨hx01, hxHits⟩
    rw [mem_incidenceSetCoveringFamily_iff]
    refine ⟨hx01, ?_⟩
    intro t ht
    -- The support-hitting condition on `t` is exactly the row inequality for binary vectors.
    exact (one_le_sum_iff_supportInter_nonempty hx01).mpr (hxHits t ht)

/-- the characteristic vector of a transversal of `T` lies in
`S^C(incidenceMatrix T)`. -/
theorem characteristicVector_mem_setCoveringFamily_of_transversal
    {T : Finset (Finset (Fin n))} {s : Finset (Fin n)}
    (hs : Clutter.IsTransversal Finset.univ (T : Set (Finset (Fin n))) s) :
    χ_{s} ∈ S^C(incidenceMatrix T) := by
  refine (mem_setCoveringFamily_incidenceMatrix_iff).mpr ?_
  refine ⟨?_, ?_⟩
  · intro e
    by_cases he : e ∈ s
    · right
      simp [characteristicVector, he]
    · left
      simp [characteristicVector, he]
  · intro t ht
    rcases hs.hits t ht with ⟨e, he⟩
    refine ⟨e, ?_⟩
    refine ⟨?_, Finset.mem_of_mem_inter_left he⟩
    -- A point of `s` is exactly a point of the support of `χ_s`.
    simpa [support_characteristicVector] using Finset.mem_of_mem_inter_right he

/-- For the incidence matrix of a finite family `T` on `Fin n`, the minimal-support members of
`S^C(incidenceMatrix T)` are exactly the characteristic vectors `χ_s` of the members of the
blocker of `T`. -/
theorem isMinimalSupportMember_setCoveringFamily_incidenceMatrix_iff_mem_blocker
    {T : Finset (Finset (Fin n))} {x : Fin n → ℤ} :
    IsMinimalSupportMember (S^C(incidenceMatrix T)) x ↔
      ∃ s ∈ Clutter.blocker Finset.univ (T : Set (Finset (Fin n))),
        x = χ_{s} := by
  constructor
  · intro hxMin
    rcases (isMinimalSupportMember_iff.mp hxMin) with ⟨hxMem, hxMinimal⟩
    rcases (mem_setCoveringFamily_incidenceMatrix_iff.mp hxMem) with ⟨hx01, hxHits⟩
    let u : Finset (Fin n) := Finset.univ.filter fun e ↦ x e ≠ 0
    have huTrans :
        Clutter.IsTransversal Finset.univ (T : Set (Finset (Fin n))) u := by
      -- The support-hitting description makes the filtered support into a transversal.
      exact supportFilter_isTransversal_of_hits hxHits
    have huBlocker :
        u ∈ Clutter.blocker Finset.univ (T : Set (Finset (Fin n))) := by
      refine Clutter.mem_blocker_iff.mpr ?_
      refine ⟨huTrans, ?_⟩
      intro v hvTrans hvSubset
      have hvMem :
          χ_{v} ∈ S^C(incidenceMatrix T) :=
        characteristicVector_mem_setCoveringFamily_of_transversal hvTrans
      have hvSupportSubset :
          Function.support (χ_{v}) ⊆ Function.support x := by
        -- A smaller transversal gives a competitor with smaller support.
        intro e he
        have heV : e ∈ v := by
          simpa [support_characteristicVector] using he
        have heU : e ∈ u := hvSubset heV
        simpa [u, supportFilter_eq_support] using heU
      have hxSupportSubset :
          Function.support x ⊆ Function.support (χ_{v}) :=
        hxMinimal hvMem hvSupportSubset
      -- Minimality of `x` forces its support to be contained in every transversal competitor.
      intro e he
      have heSupport : e ∈ Function.support x := by
        simpa [u, supportFilter_eq_support] using he
      have heVSupport : e ∈ Function.support (χ_{v}) := hxSupportSubset heSupport
      simpa [support_characteristicVector] using heVSupport
    refine ⟨u, huBlocker, ?_⟩
    -- A binary vector is the characteristic vector of its support filter.
    simpa [u] using eq_characteristicVector_supportFilter_of_binary hx01
  · rintro ⟨s, hsBlocker, rfl⟩
    have hsMin :
        Minimal
          (fun u ↦ Clutter.IsTransversal Finset.univ (T : Set (Finset (Fin n))) u)
          s :=
      Clutter.mem_blocker_iff.mp hsBlocker
    refine (isMinimalSupportMember_iff).mpr ?_
    refine ⟨characteristicVector_mem_setCoveringFamily_of_transversal hsMin.prop, ?_⟩
    intro y hyMem hySupportSubset
    rcases (mem_setCoveringFamily_incidenceMatrix_iff.mp hyMem) with ⟨hy01, hyHits⟩
    let u : Finset (Fin n) := Finset.univ.filter fun e ↦ y e ≠ 0
    have huTrans :
        Clutter.IsTransversal Finset.univ (T : Set (Finset (Fin n))) u := by
      -- Any competing covering vector again yields a transversal through its support filter.
      exact supportFilter_isTransversal_of_hits hyHits
    have huSubset :
        u ⊆ s := by
      -- Support inclusion translates directly into filtered-support inclusion.
      intro e he
      have heSupport : e ∈ Function.support y := by
        simpa [u, supportFilter_eq_support] using he
      have heChi : e ∈ Function.support (χ_{s}) := hySupportSubset heSupport
      simpa [support_characteristicVector] using heChi
    have hsSubset :
        s ⊆ u := hsMin.le_of_le huTrans huSubset
    -- The blocker minimality of `s` upgrades the competitor support inclusion
    -- to equality of supports.
    intro e he
    have heS : e ∈ s := by
      simpa [support_characteristicVector] using he
    have heU : e ∈ u := hsSubset heS
    simpa [u, supportFilter_eq_support] using heU

/-- For a blocking pair of clutters on the finite ground set `Fin n`, the
minimal-support members of `S^C(incidenceMatrix T)` are exactly the characteristic
vectors `χ_{s}` of members `s ∈ S`. -/
theorem isMinimalSupportMember_setCoveringFamily_incidenceMatrix_iff
    {n : ℕ} {S T : Finset (Finset (Fin n))}
    (hST : IsBlockingPair S T) {x : Fin n → ℤ} :
    IsMinimalSupportMember (S^C(incidenceMatrix T)) x ↔
      ∃ s ∈ S, x = χ_{s} := by
  have hBlocker :
      Clutter.blocker Finset.univ (T : Set (Finset (Fin n))) = (S : Set (Finset (Fin n))) := by
    calc
      Clutter.blocker Finset.univ (T : Set (Finset (Fin n))) =
          Clutter.blocker Finset.univ
            (Clutter.blocker Finset.univ (S : Set (Finset (Fin n)))) := by
        rw [hST.blocker_eq]
      _ = (S : Set (Finset (Fin n))) := by
        simpa using
          Clutter.blocker_blocker_eq Finset.univ
            (S : Set (Finset (Fin n))) hST.left_isClutter.toIsClutterOn
  have hMinimal :
      IsMinimalSupportMember (S^C(incidenceMatrix T)) x ↔
        ∃ s ∈ Clutter.blocker Finset.univ (T : Set (Finset (Fin n))), x = χ_{s} :=
    isMinimalSupportMember_setCoveringFamily_incidenceMatrix_iff_mem_blocker
  simpa [hBlocker] using hMinimal

end FiniteGround

end SetCovering


open scoped SetCoveringNotation

/-- The characteristic vector has value one precisely on its underlying finite set and value zero elsewhere. -/
theorem characteristicVector_apply
    {n : ℕ} (U : Finset (Fin n)) (e : Fin n) :
    χ_{U} e = if e ∈ U then 1 else 0 := by
  have hTransversal :
      Clutter.IsTransversal Finset.univ
        ((∅ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) U := by
    refine Clutter.IsTransversal.ofSubsetGroundAndHits (Finset.subset_univ U) ?_
    intro t ht
    simp at ht
  have hBinary : ∀ a, χ_{U} a = 0 ∨ χ_{U} a = 1 :=
    (mem_setCoveringFamily_incidenceMatrix_iff.mp
      (characteristicVector_mem_setCoveringFamily_of_transversal
        (T := (∅ : Finset (Finset (Fin n)))) hTransversal)).1
  have hSupport : χ_{U} e ≠ 0 ↔ e ∈ U := by
    -- The public support theorem supplies the pointwise behavior of the opaque imported vector.
    change e ∈ Function.support (χ_{U}) ↔ e ∈ U
    rw [support_characteristicVector]
    rfl
  by_cases he : e ∈ U
  · rcases hBinary e with hZero | hOne
    · exact False.elim (hSupport.mpr he hZero)
    · simp [he, hOne]
  · rcases hBinary e with hZero | hOne
    · simp [he, hZero]
    · have hNonzero : χ_{U} e ≠ 0 := by
        simp [hOne]
      exact False.elim (he (hSupport.mp hNonzero))

/-- The covering objective of the characteristic vector `χ_{U}` matches the minimum-weight set
objective of `U`. -/
theorem vectorObjective_characteristicVector_eq
    {n : ℕ} (w : Fin n → NNReal) (U : Finset (Fin n)) :
    SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) =
      (MinimumWeightSet.objective w U : ℝ) := by
  -- Expanding both objectives leaves exactly the weighted sum over the support `U`.
  simp [SetFamilyOptimization.objective_def, MinimumWeightSet.objective_def,
    characteristicVector_apply, Finset.sum_ite_mem]

/-- The vector objective of a binary vector is the set objective of its finite support. -/
private theorem vectorObjective_supportFilter_eq_of_binary
    {n : ℕ} (w : Fin n → NNReal) {x : Fin n → ℤ}
    (hx01 : ∀ e, x e = 0 ∨ x e = 1) :
    SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) x =
      (MinimumWeightSet.objective w
        (Finset.univ.filter fun e ↦ x e ≠ 0) : ℝ) := by
  -- Replace the binary vector by the characteristic vector of its support, then use the bridge.
  have hSupportRepresentation :
      x = χ_{Finset.univ.filter fun e ↦ x e ≠ 0} :=
    eq_characteristicVector_supportFilter_of_binary hx01
  calc
    SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) x =
        SetFamilyOptimization.objective (fun i ↦ (w i : ℝ))
          (χ_{Finset.univ.filter fun e ↦ x e ≠ 0}) :=
      congrArg (SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)))
        hSupportRepresentation
    _ = (MinimumWeightSet.objective w
          (Finset.univ.filter fun e ↦ x e ≠ 0) : ℝ) :=
      vectorObjective_characteristicVector_eq w _

/-- Any feasible covering vector yields a feasible characteristic vector of an inclusion-minimal
member of `R` with no larger objective value. -/
theorem exists_minimalMemberCover_le_of_mem
    {n : ℕ} (w : Fin n → NNReal)
    {R : Set (Finset (Fin n))} {S T : Finset (Finset (Fin n))}
    (hS_min : ∀ U : Finset (Fin n), U ∈ S ↔ U ∈ R ∧ Minimal (· ∈ R) U)
    (hST : IsBlockingPair S T)
    {x : Fin n → ℤ} (hx : x ∈ S^C(incidenceMatrix T)) :
    ∃ U : Finset (Fin n),
      U ∈ R ∧
      Minimal (· ∈ R) U ∧
      χ_{U} ∈ S^C(incidenceMatrix T) ∧
      SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) ≤
        SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) x := by
  rcases mem_setCoveringFamily_incidenceMatrix_iff.mp hx with ⟨hx01, hxHits⟩
  let support : Finset (Fin n) := Finset.univ.filter fun e ↦ x e ≠ 0
  have hSupportTransversal :
      Clutter.IsTransversal Finset.univ (T : Set (Finset (Fin n))) support := by
    -- Feasibility says exactly that the support of `x` meets every member of `T`.
    exact supportFilter_isTransversal_of_hits hxHits
  obtain ⟨U, hUBlocker, hUSubset⟩ :=
    Clutter.exists_blocker_subset_of_transversal Finset.univ
      (T : Set (Finset (Fin n))) hSupportTransversal
  have hBlocker :
      Clutter.blocker Finset.univ (T : Set (Finset (Fin n))) =
        (S : Set (Finset (Fin n))) := by
    -- The double-blocker theorem reverses the blocking-pair identity `T = blocker S`.
    calc
      Clutter.blocker Finset.univ (T : Set (Finset (Fin n))) =
          Clutter.blocker Finset.univ
            (Clutter.blocker Finset.univ (S : Set (Finset (Fin n)))) := by
        rw [hST.blocker_eq]
      _ = (S : Set (Finset (Fin n))) := by
        simpa using
          Clutter.blocker_blocker_eq Finset.univ
            (S : Set (Finset (Fin n))) hST.left_isClutter.toIsClutterOn
  have hUS : U ∈ S := by
    change U ∈ (S : Set (Finset (Fin n)))
    rw [← hBlocker]
    exact hUBlocker
  have hURMin : U ∈ R ∧ Minimal (· ∈ R) U := (hS_min U).mp hUS
  have hUCover : χ_{U} ∈ S^C(incidenceMatrix T) := by
    -- A blocker member is itself a transversal, hence its characteristic vector is feasible.
    exact characteristicVector_mem_setCoveringFamily_of_transversal
      (Clutter.mem_blocker_iff.mp hUBlocker).prop
  refine ⟨U, hURMin.1, hURMin.2, hUCover, ?_⟩
  have hObjectiveSupport :
      MinimumWeightSet.objective w U ≤ MinimumWeightSet.objective w support :=
    (MinimumWeightSet.objective_mono w) hUSubset
  -- Monotonicity on the extracted subset gives the desired comparison after both bridges.
  calc
    SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) =
        (MinimumWeightSet.objective w U : ℝ) :=
      vectorObjective_characteristicVector_eq w U
    _ ≤ (MinimumWeightSet.objective w support : ℝ) := by
      exact_mod_cast hObjectiveSupport
    _ = SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) x := by
      exact (vectorObjective_supportFilter_eq_of_binary w hx01).symm

/-- The minimum-weight set problem over `R` and the covering problem on
`S^C(incidenceMatrix T)` have a common optimal characteristic vector coming from an
inclusion-minimal member of `R`, together with its covering feasibility and the equality of the
set and vector objectives. -/
theorem exists_commonOptimalPair
    {n : ℕ} (w : Fin n → NNReal)
    {R : Set (Finset (Fin n))} {S T : Finset (Finset (Fin n))}
    (hR : R.Nonempty)
    (hS_min : ∀ U : Finset (Fin n), U ∈ S ↔ U ∈ R ∧ Minimal (· ∈ R) U)
    (hST : IsBlockingPair S T) :
    ∃ U : Finset (Fin n),
      ∃ _hOptimal : MinimumWeightSet.IsOptimal w R U,
        ∃ _hU_min : Minimal (· ∈ R) U,
          ∃ _hU_cover : χ_{U} ∈ S^C(incidenceMatrix T),
            ∃ _hObjective :
              SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) =
                (MinimumWeightSet.objective w U : ℝ),
              ∀ y ∈ S^C(incidenceMatrix T),
                SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) ≤
                  SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) y := by
  obtain ⟨U, hOptimal, hU_min⟩ :=
    MinimumWeightSet.exists_isOptimal_minimalMember w hR
  have hUS : U ∈ S := (hS_min U).mpr ⟨hOptimal.mem, hU_min⟩
  have hU_cover : χ_{U} ∈ S^C(incidenceMatrix T) := by
    -- Proposition 2.9 identifies members of `S` with minimal feasible characteristic vectors.
    have hMinimalSupport :
        IsMinimalSupportMember (S^C(incidenceMatrix T)) (χ_{U}) :=
      (isMinimalSupportMember_setCoveringFamily_incidenceMatrix_iff hST).mpr
        ⟨U, hUS, rfl⟩
    exact (isMinimalSupportMember_iff.mp hMinimalSupport).1
  refine ⟨U, hOptimal, hU_min, hU_cover,
    vectorObjective_characteristicVector_eq w U, ?_⟩
  intro y hy
  obtain ⟨V, hVR, _, hV_cover, hV_le_y⟩ :=
    exists_minimalMemberCover_le_of_mem w hS_min hST hy
  have hUV : MinimumWeightSet.objective w U ≤ MinimumWeightSet.objective w V :=
    hOptimal.objective_le hVR
  -- Compare through the extracted minimal member `V`, which is no more expensive than `y`.
  calc
    SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) =
        (MinimumWeightSet.objective w U : ℝ) :=
      vectorObjective_characteristicVector_eq w U
    _ ≤ (MinimumWeightSet.objective w V : ℝ) := by
      exact_mod_cast hUV
    _ = SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{V}) := by
      exact (vectorObjective_characteristicVector_eq w V).symm
    _ ≤ SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) y := hV_le_y

/-- From any feasible set `F ∈ R`, one can obtain an optimal feasible
covering vector in `S^C(incidenceMatrix T)` without increasing the objective value. -/
theorem exists_optimalCover_le_of_mem
    {n : ℕ} (w : Fin n → NNReal)
    {R : Set (Finset (Fin n))} {S T : Finset (Finset (Fin n))}
    (hS_min : ∀ U : Finset (Fin n), U ∈ S ↔ U ∈ R ∧ Minimal (· ∈ R) U)
    (hST : IsBlockingPair S T)
    {F : Finset (Fin n)} (hF : F ∈ R) :
    ∃ y : Fin n → ℤ,
      ∃ _hy : y ∈ S^C(incidenceMatrix T),
        ∃ _hy_opt :
          ∀ z ∈ S^C(incidenceMatrix T),
            SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) y ≤
              SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) z,
          SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) y ≤
            (MinimumWeightSet.objective w F : ℝ) := by
  have hR : R.Nonempty := ⟨F, hF⟩
  obtain ⟨U, hOptimal, _, hU_cover, hObjective, hCoverOptimal⟩ :=
    exists_commonOptimalPair w hR hS_min hST
  refine ⟨χ_{U}, hU_cover, hCoverOptimal, ?_⟩
  have hUF : MinimumWeightSet.objective w U ≤ MinimumWeightSet.objective w F :=
    hOptimal.objective_le hF
  -- The common objective is bounded by the objective of the given feasible set `F`.
  calc
    SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) =
        (MinimumWeightSet.objective w U : ℝ) := hObjective
    _ ≤ (MinimumWeightSet.objective w F : ℝ) := by
      exact_mod_cast hUF

/-- From any feasible covering vector in `S^C(incidenceMatrix T)`, one can
obtain an optimal solution of the minimum-weight set problem over `R` without increasing the
objective value. -/
theorem exists_isOptimal_le_of_cover
    {n : ℕ} (w : Fin n → NNReal)
    {R : Set (Finset (Fin n))} {S T : Finset (Finset (Fin n))}
    (hR : R.Nonempty)
    (hS_min : ∀ U : Finset (Fin n), U ∈ S ↔ U ∈ R ∧ Minimal (· ∈ R) U)
    (hST : IsBlockingPair S T)
    {x : Fin n → ℤ} (hx : x ∈ S^C(incidenceMatrix T)) :
    ∃ U : Finset (Fin n),
      MinimumWeightSet.IsOptimal w R U ∧
      (MinimumWeightSet.objective w U : ℝ) ≤
        SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) x := by
  obtain ⟨U, hOptimal, _, _, hObjective, hCoverOptimal⟩ :=
    exists_commonOptimalPair w hR hS_min hST
  refine ⟨U, hOptimal, ?_⟩
  -- Evaluate cover optimality at the supplied feasible vector and rewrite the common objective.
  calc
    (MinimumWeightSet.objective w U : ℝ) =
        SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) (χ_{U}) := hObjective.symm
    _ ≤ SetFamilyOptimization.objective (fun i ↦ (w i : ℝ)) x :=
      hCoverOptimal x hx

end SetTransversal
