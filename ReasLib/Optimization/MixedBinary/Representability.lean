/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Optimization.IntegerProgramming.Representability
public import ReasLib.Optimization.MixedBinary.SharedRecession
import ReasLib.Analysis.Convex.RationalPolytope
import ReasLib.Analysis.Convex.RecessionCone.BoundedSum
import ReasLib.Optimization.IntegerProgramming.ZeroOne
import ReasLib.Optimization.MixedInteger.Flattening
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith

/-!
# Mixed-binary and mixed-integer representability

A mixed-binary linear representation gives a mixed-integer linear
representation after concatenating the integer and real coordinates.
Each binary auxiliary variable becomes an integer variable with bounds
`0 ≤ z ≤ 1`.

For a bounded subset of the mixed lattice the converse holds. A finite
cover by rational polytopes gives a formulation using binary variables
to select a member of the cover.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.12.
-/

open scoped BigOperators Matrix MixedIntegerNotation

public section

/-- The pullback of a subset of the flattened image of a mixed-lattice set consists
entirely of mixed-integer points. -/
private lemma mixedIntegerPointsSymmImageEqOfSubsetAppendEquivImage
    {n p : ℕ}
    {S : Set (MixedRealPoint n p)}
    {Q : Set (Fin (n + p) → ℝ)}
    (hQ_subset : Q ⊆ (Fin.appendEquiv n p '' S))
    (hS_mixed : S ⊆ (ℤ^n×ℝ^p)) :
    mixed_integer_points ((Fin.appendEquiv n p).symm '' Q) =
      (Fin.appendEquiv n p).symm '' Q := by
  -- One inclusion is tautological; the reverse pulls a flat witness back to `S` and uses that
  -- every point of `S` is already mixed-integer.
  ext x
  constructor
  · intro hx
    exact (mem_mixed_integer_points_iff).1 hx |>.1
  · rintro ⟨u, huQ, rfl⟩
    refine (mem_mixed_integer_points_iff).2 ?_
    constructor
    · exact ⟨u, huQ, rfl⟩
    · rcases hQ_subset huQ with ⟨s, hsS, hus⟩
      have hsFlat :
          Fin.appendEquiv n p ((Fin.appendEquiv n p).symm u) = Fin.appendEquiv n p s := by
        calc
          Fin.appendEquiv n p ((Fin.appendEquiv n p).symm u) = u := by
            simpa using (Fin.appendEquiv n p).apply_symm_apply u
          _ = Fin.appendEquiv n p s := hus.symm
      exact (Fin.appendEquiv n p).injective hsFlat ▸ hS_mixed hsS

/-- The pullback of a rational polyhedron along coordinate concatenation is a rational
mixed polyhedron. -/
private lemma pullbackRationalPolyhedronIsRationalMixedPolyhedron
    {n p : ℕ}
    {Q : Set (Fin (n + p) → ℝ)}
    (hQ : is_rational_polyhedron Q) :
    is_rational_mixed_polyhedron ((Fin.appendEquiv n p).symm '' Q) := by
  change is_rational_polyhedron (Fin.appendEquiv n p '' ((Fin.appendEquiv n p).symm '' Q))
  rwa [(Fin.appendEquiv n p).image_symm_image]

/-- The pullback of a rational polytope along coordinate concatenation is a rational
mixed polyhedron. -/
private lemma pullbackRationalPolytopeIsRationalMixedPolyhedron
    {n p : ℕ}
    {Q : Set (Fin (n + p) → ℝ)}
    (hQ : Q.IsRationalPolytope) :
    is_rational_mixed_polyhedron ((Fin.appendEquiv n p).symm '' Q) := by
  apply pullbackRationalPolyhedronIsRationalMixedPolyhedron
  exact is_rational_polyhedron_iff.mpr (rationalPolytope_eq_rationalMatrixPolyhedron hQ)

/-- The pullback of a bounded nonempty set along coordinate concatenation has recession
cone `{0}`. -/
private lemma pullbackRecessionConeEqSingletonZeroOfNonemptyBounded
    {n p : ℕ}
    {Q : Set (Fin (n + p) → ℝ)}
    (hQ_nonempty : Set.Nonempty Q)
    (hQ_bounded : Bornology.IsBounded Q) :
    recessionCone ℝ ((Fin.appendEquiv n p).symm '' Q) = ({0} : Set (MixedRealPoint n p)) := by
  -- Transport recession directions to the flat side, collapse the bounded flat cone there,
  -- and then pull the resulting zero direction back through the equivalence.
  have hQ_cone :
      recessionCone ℝ Q = ({0} : Set (Fin (n + p) → ℝ)) :=
    hQ_bounded.recessionCone_eq_singleton_zero hQ_nonempty
  ext d
  constructor
  · intro hd
    rw [Set.mem_singleton_iff]
    have hflat :
        Fin.appendEquiv n p d ∈ recessionCone ℝ Q := by
      have himage :
          Fin.appendEquiv n p '' ((Fin.appendEquiv n p).symm '' Q) = Q :=
        (Fin.appendEquiv n p).image_symm_image Q
      have hflat' :
          Fin.appendEquiv n p d ∈
            recessionCone ℝ (Fin.appendEquiv n p '' ((Fin.appendEquiv n p).symm '' Q)) :=
        (mem_recessionCone_flatten_iff
          (Q := (Fin.appendEquiv n p).symm '' Q) (d := d)).2 hd
      rw [himage] at hflat'
      exact hflat'
    have hzero : Fin.appendEquiv n p d = 0 := by
      simpa [hQ_cone] using hflat
    have hzero0 : Fin.appendEquiv n p (0 : MixedRealPoint n p) = 0 := by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [Fin.appendEquiv]
      · intro j
        simp [Fin.appendEquiv]
    have hzero' : Fin.appendEquiv n p d = Fin.appendEquiv n p (0 : MixedRealPoint n p) := by
      rw [hzero0]
      exact hzero
    exact (Fin.appendEquiv n p).injective hzero'
  · rintro rfl
    exact zero_mem_recessionCone

/-- A nonempty bounded mixed-lattice set is mixed-binary linear representable if its
flattened image is mixed-integer linear representable. -/
private lemma mixedBinaryRepresentableOfBoundedFlatMixedIntegerRepresentable
    {n p : ℕ}
    (S : Set (MixedRealPoint n p))
    (hS_nonempty : Set.Nonempty S)
    (hS_mixed : S ⊆ (ℤ^n×ℝ^p))
    (hS_bounded : Bornology.IsBounded S)
    (hrepr : is_mixed_integer_linear_representable ((Fin.appendEquiv n p) '' S)) :
    is_mixed_binary_linear_representable S := by
  classical
  rcases exists_rationalPolytope_cover_of_bounded_mixedInteger_repr
      S hS_nonempty hS_mixed hS_bounded hrepr with
    ⟨K, Q, hQ, hflat_eq⟩
  let Q0 : Fin K → Set (MixedRealPoint n p) := fun i ↦ (Fin.appendEquiv n p).symm '' Q i
  have hQsubset : ∀ i : Fin K, Q i ⊆ (Fin.appendEquiv n p '' S) := by
    intro i u hu
    rw [hflat_eq]
    exact Set.mem_iUnion.2 ⟨i, hu⟩
  have hQ0_points :
      ∀ i : Fin K, mixed_integer_points (Q0 i) = Q0 i := by
    intro i
    -- Every pullback piece already lies inside `S ⊆ ℤ^n × ℝ^p`, so no extra mixed-integer
    -- filtering remains.
    exact mixedIntegerPointsSymmImageEqOfSubsetAppendEquivImage (hQsubset i) hS_mixed
  have hUnionQ0 : S = ⋃ i : Fin K, mixed_integer_points (Q0 i) := by
    -- Pull the finite flat cover back through `Fin.appendEquiv` and rewrite each piece through
    -- the mixed-lattice normalization above.
    ext x
    constructor
    · intro hx
      have hx_flat : Fin.appendEquiv n p x ∈ ⋃ i : Fin K, Q i := by
        rw [← hflat_eq]
        exact ⟨x, hx, rfl⟩
      rcases Set.mem_iUnion.mp hx_flat with ⟨i, hxi⟩
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [hQ0_points i]
      exact ⟨Fin.appendEquiv n p x, hxi, by simp⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      rw [hQ0_points i] at hxi
      rcases hxi with ⟨u, huQ, rfl⟩
      have huS_flat : u ∈ Fin.appendEquiv n p '' S := by
        rw [hflat_eq]
        exact Set.mem_iUnion.2 ⟨i, huQ⟩
      rcases huS_flat with ⟨x, hxS, hxEq⟩
      have hx_symm : x = (Fin.appendEquiv n p).symm u := by
        apply (Fin.appendEquiv n p).injective
        calc
          Fin.appendEquiv n p x = u := hxEq
          _ = Fin.appendEquiv n p ((Fin.appendEquiv n p).symm u) := by
            symm
            simpa using (Fin.appendEquiv n p).apply_symm_apply u
      simpa [hx_symm] using hxS
  have hUnion_nonempty :
      Set.Nonempty (⋃ i : Fin K, mixed_integer_points (Q0 i)) := by
    simpa [hUnionQ0] using hS_nonempty
  obtain ⟨i0, hi0_nonempty⟩ :=
    Set.nonempty_iUnion.mp hUnion_nonempty
  let P : Fin K → Set (MixedRealPoint n p) := fun i ↦
    if h : Set.Nonempty (mixed_integer_points (Q0 i)) then Q0 i else Q0 i0
  have hQ0_flat_nonempty :
      ∀ i : Fin K, Set.Nonempty (mixed_integer_points (Q0 i)) →
        Set.Nonempty (Q i) := by
    intro i hi
    have hi' : Set.Nonempty (Q0 i) := by
      simpa [hQ0_points i] using hi
    rcases hi' with ⟨x, hx⟩
    rcases hx with ⟨u, hu, rfl⟩
    exact ⟨u, hu⟩
  have hQ0_nonempty_flat : Set.Nonempty (Q i0) :=
    hQ0_flat_nonempty i0 hi0_nonempty
  refine
    (mixed_binary_linear_representable_iff_union_shared_recession
      S hS_mixed hS_nonempty).2 ?_
  refine ⟨K, P, ?_, ?_, ?_, ?_⟩
  · intro i
    -- Each retained component is the pullback of one flat rational polytope.
    by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
    · have hPi : P i = Q0 i := by simp [P, hi]
      rw [hPi]
      exact pullbackRationalPolytopeIsRationalMixedPolyhedron (hQ i)
    · have hPi : P i = Q0 i0 := by simp [P, hi]
      rw [hPi]
      exact pullbackRationalPolytopeIsRationalMixedPolyhedron (hQ i0)
  · intro i
    -- Empty components are replaced by the fixed nonempty one `i0`.
    dsimp [P]
    by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
    · simpa [hi] using hi
    · simpa [hi] using hi0_nonempty
  · -- Replacing empty components does not change the represented union.
    ext x
    constructor
    · intro hx
      rw [hUnionQ0] at hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      have hi_nonempty : Set.Nonempty (mixed_integer_points (Q0 i)) := ⟨x, hxi⟩
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      simpa [P, hi_nonempty] using hxi
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
      · rw [hUnionQ0]
        exact Set.mem_iUnion.2 ⟨i, by simpa [P, hi] using hxi⟩
      · rw [hUnionQ0]
        exact Set.mem_iUnion.2 ⟨i0, by simpa [P, hi] using hxi⟩
  · intro i j
    have hPi_zero :
        recessionCone ℝ (P i) = ({0} : Set (MixedRealPoint n p)) := by
      by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
      · have hQi_nonempty : Set.Nonempty (Q i) := hQ0_flat_nonempty i hi
        have hPi : P i = Q0 i := by simp [P, hi]
        rw [hPi]
        exact
          pullbackRecessionConeEqSingletonZeroOfNonemptyBounded
            (n := n) (p := p) (Q := Q i) hQi_nonempty
            (hQ i).isPolytope.isBounded
      · have hPi : P i = Q0 i0 := by simp [P, hi]
        rw [hPi]
        exact
          pullbackRecessionConeEqSingletonZeroOfNonemptyBounded
            (n := n) (p := p) (Q := Q i0) hQ0_nonempty_flat
            (hQ i0).isPolytope.isBounded
    have hPj_zero :
        recessionCone ℝ (P j) = ({0} : Set (MixedRealPoint n p)) := by
      by_cases hj : Set.Nonempty (mixed_integer_points (Q0 j))
      · have hQj_nonempty : Set.Nonempty (Q j) := hQ0_flat_nonempty j hj
        have hPj : P j = Q0 j := by simp [P, hj]
        rw [hPj]
        exact
          pullbackRecessionConeEqSingletonZeroOfNonemptyBounded
            (n := n) (p := p) (Q := Q j) hQj_nonempty
            (hQ j).isPolytope.isBounded
      · have hPj : P j = Q0 i0 := by simp [P, hj]
        rw [hPj]
        exact
          pullbackRecessionConeEqSingletonZeroOfNonemptyBounded
            (n := n) (p := p) (Q := Q i0) hQ0_nonempty_flat
            (hQ i0).isPolytope.isBounded
    exact hPi_zero.trans hPj_zero.symm

/-- The rational one-hot row picks out the
selected integer coordinate after casting to `ℝ`. -/
private lemma sum_oneHotRatCast_mul
    {q : ℕ}
    (z : Fin q → ℤ)
    (j : Fin q) :
    ∑ k : Fin q, (((if k = j then (1 : ℚ) else 0) : ℚ) : ℝ) * (z k : ℝ) = (z j : ℝ) := by
  -- Isolate the unique nonzero coefficient in the one-hot row.
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · simp

/-- The rational negative one-hot row
records the negated selected integer coordinate after casting to `ℝ`. -/
private lemma sum_negOneHotRatCast_mul
    {q : ℕ}
    (z : Fin q → ℤ)
    (j : Fin q) :
    ∑ k : Fin q, (((if k = j then (-1 : ℚ) else 0) : ℚ) : ℝ) * (z k : ℝ) = -(z j : ℝ) := by
  -- Isolate the unique nonzero coefficient in the negative one-hot row.
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · simp

/-- For an integer vector, the `0/1` condition is equivalent to the
coordinatewise bounds `0 ≤ z ≤ 1`. -/
private lemma isZeroOneVector_iff_realBounds
    {q : ℕ}
    {z : Fin q → ℤ} :
    ReasLib.Optimization.IntegerProgramming.is_zero_one_vector (fun j ↦ (z j : ℝ)) ↔
      ∀ j : Fin q, (0 : ℝ) ≤ z j ∧ (z j : ℝ) ≤ 1 := by
  constructor
  · intro hz j
    rcases ReasLib.Optimization.IntegerProgramming.is_zero_one_vector.apply hz j with hzj | hzj
    · constructor
      · simpa [hzj]
      · simpa [hzj]
    · constructor
      · linarith
      · simpa [hzj]
  · intro hz
    apply ReasLib.Optimization.IntegerProgramming.is_zero_one_vector_iff.mpr
    intro j
    have hz_nonneg : 0 ≤ z j := by
      exact_mod_cast (hz j).1
    have hz_le_one : z j ≤ 1 := by
      exact_mod_cast (hz j).2
    have hz_cases : z j = 0 ∨ z j = 1 := by
      omega
    rcases hz_cases with hzj | hzj
    · left
      simpa [hzj]
    · right
      simpa [hzj]

/-- The flattened image of a mixed-binary linear representable set is mixed-integer
linear representable. Each binary auxiliary coordinate can be represented by an integer
coordinate with the bounds `0 ≤ z ≤ 1`. -/
theorem mixedInteger_repr_of_mixedBinary_repr
    {n p : ℕ}
    (S : Set (MixedRealPoint n p))
    (hrepr : is_mixed_binary_linear_representable S) :
    is_mixed_integer_linear_representable ((Fin.appendEquiv n p) '' S) := by
  rcases hrepr with ⟨r, m, q, Aint, Areal, B, C, d, hS_eq⟩
  have hS_mixed : S ⊆ (ℤ^n×ℝ^p) := by
    intro x hx
    rw [hS_eq] at hx
    exact (mem_mixed_binary_linear_projection_iff.mp hx).1
  let Aint' : Matrix (Fin (r + (q + q))) (Fin n) ℚ :=
    fun i ↦
      Fin.addCases
        (fun i' ↦ Aint i')
        (Fin.addCases (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        i
  let Areal' : Matrix (Fin (r + (q + q))) (Fin p) ℚ :=
    fun i ↦
      Fin.addCases
        (fun i' ↦ Areal i')
        (Fin.addCases (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        i
  let B' : Matrix (Fin (r + (q + q))) (Fin m) ℚ :=
    fun i ↦
      Fin.addCases
        (fun i' ↦ B i')
        (Fin.addCases (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        i
  let C' : Matrix (Fin (r + (q + q))) (Fin q) ℚ :=
    fun i ↦
      Fin.addCases
        (fun i' ↦ C i')
        (Fin.addCases
          (fun i' j ↦ if j = i' then 1 else 0)
          (fun i' j ↦ if j = i' then -1 else 0))
        i
  let d' : Fin (r + (q + q)) → ℚ :=
    Fin.addCases d (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0))
  -- Replace each binary auxiliary variable by an integer auxiliary variable together with the
  -- explicit bounds `0 ≤ z ≤ 1`.
  refine (is_mixed_integer_linear_representable_append_iff
    (S := S) hS_mixed).2 ?_
  refine ⟨r + (q + q), m, q, Aint', Areal', B', C', d', ?_⟩
  ext x
  constructor
  · intro hx
    rw [hS_eq] at hx
    rw [mem_mixed_binary_linear_projection_iff] at hx
    rcases hx with ⟨hxMixed, y, z, hz_binary, hineq⟩
    refine ⟨hxMixed, y, z, ?_⟩
    intro i
    -- Split the extended system into original rows, upper bounds, and lower bounds.
    refine Fin.addCases ?_ ?_ i
    · intro i'
      simpa [Aint', Areal', B', C', d'] using hineq i'
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro j'
        have hz_bounds := (isZeroOneVector_iff_realBounds (z := z)).1 hz_binary j'
        have hz_upper : (z j' : ℝ) ≤ 1 := hz_bounds.2
        have hrow :
            (∑ k : Fin n,
                (Aint' (Fin.natAdd r (Fin.castAdd q j')) k : ℝ) * x.1 k) +
              (∑ k : Fin p,
                  (Areal' (Fin.natAdd r (Fin.castAdd q j')) k : ℝ) * x.2 k) +
                (∑ k : Fin m,
                    (B' (Fin.natAdd r (Fin.castAdd q j')) k : ℝ) * y k) +
                  ∑ k : Fin q,
                    (C' (Fin.natAdd r (Fin.castAdd q j')) k : ℝ) * (z k : ℝ) =
              (z j' : ℝ) := by
          -- All nonselector rows are zero, and the one-hot row leaves only `z_j`.
          simp [Aint', Areal', B', C', sum_oneHotRatCast_mul]
        -- The upper extra row is the single inequality `z_j ≤ 1`.
        rw [hrow]
        simpa [d'] using hz_upper
      · intro j'
        have hz_bounds := (isZeroOneVector_iff_realBounds (z := z)).1 hz_binary j'
        have hz_lower : -(z j' : ℝ) ≤ 0 := by
          linarith [hz_bounds.1]
        have hcoeff :
            ∀ k : Fin q,
              (C' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) =
                if k = j' then (-1 : ℝ) else 0 := by
          intro k
          have hnat : j'.addNat q = Fin.natAdd q j' := by
            apply Fin.ext
            simpa [Nat.add_comm] using rfl
          simp [C']
          rw [hnat, Fin.addCases_right]
          by_cases hk : k = j' <;> simp [hk]
        have hrow :
            (∑ k : Fin n,
                (Aint' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * x.1 k) +
              (∑ k : Fin p,
                  (Areal' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * x.2 k) +
                (∑ k : Fin m,
                    (B' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * y k) +
                  ∑ k : Fin q,
                    (C' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * (z k : ℝ) =
              -(z j' : ℝ) := by
          -- The lower extra row is the negative selector `-z_j`.
          have hAint :
              (∑ k : Fin n, (Aint' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * x.1 k) = 0 := by
            have hnat : j'.addNat q = Fin.natAdd q j' := by
              apply Fin.ext
              simpa [Nat.add_comm] using rfl
            simp [Aint']
            rw [hnat, Fin.addCases_right]
            simp
          have hAreal :
              (∑ k : Fin p, (Areal' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * x.2 k) = 0 := by
            have hnat : j'.addNat q = Fin.natAdd q j' := by
              apply Fin.ext
              simpa [Nat.add_comm] using rfl
            simp [Areal']
            rw [hnat, Fin.addCases_right]
            simp
          have hB :
            (∑ k : Fin m, (B' (Fin.natAdd r (Fin.natAdd q j')) k : ℝ) * y k) = 0 := by
            have hnat : j'.addNat q = Fin.natAdd q j' := by
              apply Fin.ext
              simpa [Nat.add_comm] using rfl
            simp [B']
            rw [hnat, Fin.addCases_right]
            simp
          rw [hAint, hAreal, hB]
          simp only [zero_add]
          rw [← sum_negOneHotRatCast_mul z j']
          apply Finset.sum_congr rfl
          intro k _
          rw [hcoeff]
          by_cases hk : k = j' <;> simp [hk]
        have hdrow : (d' (Fin.natAdd r (Fin.natAdd q j')) : ℝ) = 0 := by
          have hnat : j'.addNat q = Fin.natAdd q j' := by
            apply Fin.ext
            simpa [Nat.add_comm] using rfl
          simp [d']
          rw [hnat, Fin.addCases_right]
        -- The lower extra row is the single inequality `-z_j ≤ 0`.
        rw [hrow]
        rw [hdrow]
        exact hz_lower
  · rintro ⟨hxMixed, y, z, hineq⟩
    rw [hS_eq, mem_mixed_binary_linear_projection_iff]
    refine ⟨hxMixed, y, z, ?_, ?_⟩
    · -- Read the extra rows as the coordinatewise bounds `0 ≤ z ≤ 1`.
      refine (isZeroOneVector_iff_realBounds (z := z)).2 ?_
      intro j
      have hupper := hineq (Fin.natAdd r (Fin.castAdd q j))
      have hlower := hineq (Fin.natAdd r (Fin.natAdd q j))
      have hupperRow :
          (∑ k : Fin n,
              (Aint' (Fin.natAdd r (Fin.castAdd q j)) k : ℝ) * x.1 k) +
            (∑ k : Fin p,
                (Areal' (Fin.natAdd r (Fin.castAdd q j)) k : ℝ) * x.2 k) +
              (∑ k : Fin m,
                  (B' (Fin.natAdd r (Fin.castAdd q j)) k : ℝ) * y k) +
                ∑ k : Fin q,
                  (C' (Fin.natAdd r (Fin.castAdd q j)) k : ℝ) * (z k : ℝ) =
            (z j : ℝ) := by
        -- Reduce the upper extra row to the positive selector term.
        simp [Aint', Areal', B', C', sum_oneHotRatCast_mul]
      have hlowerCoeff :
          ∀ k : Fin q,
            (C' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) =
              if k = j then (-1 : ℝ) else 0 := by
        intro k
        have hnat : j.addNat q = Fin.natAdd q j := by
          apply Fin.ext
          simpa [Nat.add_comm] using rfl
        simp [C']
        rw [hnat, Fin.addCases_right]
        by_cases hk : k = j <;> simp [hk]
      have hlowerRow :
          (∑ k : Fin n,
              (Aint' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * x.1 k) +
            (∑ k : Fin p,
                (Areal' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * x.2 k) +
              (∑ k : Fin m,
                  (B' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * y k) +
                ∑ k : Fin q,
                  (C' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * (z k : ℝ) =
            -(z j : ℝ) := by
        -- Reduce the lower extra row to the negative selector term.
        have hAint :
            (∑ k : Fin n, (Aint' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * x.1 k) = 0 := by
          have hnat : j.addNat q = Fin.natAdd q j := by
            apply Fin.ext
            simpa [Nat.add_comm] using rfl
          simp [Aint']
          rw [hnat, Fin.addCases_right]
          simp
        have hAreal :
            (∑ k : Fin p, (Areal' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * x.2 k) = 0 := by
          have hnat : j.addNat q = Fin.natAdd q j := by
            apply Fin.ext
            simpa [Nat.add_comm] using rfl
          simp [Areal']
          rw [hnat, Fin.addCases_right]
          simp
        have hB :
            (∑ k : Fin m, (B' (Fin.natAdd r (Fin.natAdd q j)) k : ℝ) * y k) = 0 := by
          have hnat : j.addNat q = Fin.natAdd q j := by
            apply Fin.ext
            simpa [Nat.add_comm] using rfl
          simp [B']
          rw [hnat, Fin.addCases_right]
          simp
        rw [hAint, hAreal, hB]
        simp only [zero_add]
        rw [← sum_negOneHotRatCast_mul z j]
        apply Finset.sum_congr rfl
        intro k _
        rw [hlowerCoeff]
        by_cases hk : k = j <;> simp [hk]
      have hz_upper : (z j : ℝ) ≤ 1 := by
        rw [hupperRow] at hupper
        simpa [d'] using hupper
      have hz_lower : -(z j : ℝ) ≤ 0 := by
        have hdrow : (d' (Fin.natAdd r (Fin.natAdd q j)) : ℝ) = 0 := by
          have hnat : j.addNat q = Fin.natAdd q j := by
            apply Fin.ext
            simpa [Nat.add_comm] using rfl
          simp [d']
          rw [hnat, Fin.addCases_right]
        rw [hlowerRow] at hlower
        rw [hdrow] at hlower
        exact hlower
      constructor
      · linarith
      · exact hz_upper
    · intro i
      -- The original rows of the extended system are exactly the source mixed-binary rows.
      simpa [Aint', Areal', B', C', d'] using hineq (Fin.castAdd (q + q) i)

/-- For a bounded subset of the mixed lattice, mixed-integer linear representability
of its flattened image is equivalent to mixed-binary linear representability. -/
theorem bounded_mixedInteger_repr_iff_mixedBinary_repr
    {n p : ℕ}
    (S : Set (MixedRealPoint n p))
    (hS_mixed : S ⊆ (ℤ^n×ℝ^p))
    (hS_bounded : Bornology.IsBounded S) :
    is_mixed_integer_linear_representable ((Fin.appendEquiv n p) '' S) ↔
      is_mixed_binary_linear_representable S := by
  by_cases hS_empty : S = ∅
  · subst hS_empty
    constructor
    · intro _
      exact empty_is_mixed_binary_linear_representable
    · intro _
      simpa using (empty_is_mixed_integer_linear_representable (n := n + p))
  · constructor
    · exact mixedBinaryRepresentableOfBoundedFlatMixedIntegerRepresentable
        S (Set.nonempty_iff_ne_empty.mpr hS_empty) hS_mixed hS_bounded
    · exact mixedInteger_repr_of_mixedBinary_repr S
