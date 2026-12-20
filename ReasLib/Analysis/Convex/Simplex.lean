/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fintype.EquivFin
public import ReasLib.LinearAlgebra.AffineIndependent
import ReasLib.Data.Fin.SuccPred
import ReasLib.Analysis.Convex.FiniteCombination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.Combination

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen
-/

/-! # Simplices in convex sets and affine dimension -/

@[expose] public section

open scoped BigOperators

/-- If `{b_0, b_1, ..., b_m}` is affinely independent, its convex hull is
called an `m`-dimensional simplex and `b_0, ..., b_m` are the vertices of the simplex. -/
def IsSimplex (n m : Nat) (P : Set (Fin n → Real)) : Prop :=
  ∃ b : Fin (m + 1) → Fin n → Real, AffineIndependent Real b ∧
    P = convexHull Real (Set.range b)

/-- A set is an `m`-dimensional simplex exactly when it is the closed interior of an
affine simplex with `m + 1` vertices. -/
theorem isSimplex_iff_exists_closedInterior (n m : Nat) (P : Set (Fin n → ℝ)) :
    IsSimplex n m P ↔ ∃ s : Affine.Simplex ℝ (Fin n → ℝ) m, P = s.closedInterior := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    let s : Affine.Simplex ℝ (Fin n → ℝ) m := ⟨b, hb⟩
    exact ⟨s, s.convexHull_eq_closedInterior⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.points, s.independent, s.convexHull_eq_closedInterior.symm⟩

/-- Any simplex contained in `C` has dimension at most `polyhedronDim C`. -/
lemma simplex_dim_le_convexSetDim (n : Nat) (C : Set (Fin n → Real)) :
    ∀ m P, P ⊆ C → IsSimplex n m P → m ≤ polyhedronDim C := by
  classical
  intro m P hPC hsimplex
  rcases hsimplex with ⟨b, hb_ind, rfl⟩
  have hsubset' : Set.range b ⊆ convexHull Real (Set.range b) := by
    simpa using (subset_convexHull (𝕜:=Real) (s:=Set.range b))
  have hsubset : Set.range b ⊆ C := by
    intro x hx
    exact hPC (hsubset' hx)
  have hcard_le :
      m + 1 ≤ Module.finrank Real (vectorSpan Real (Set.range b)) + 1 := by
    simpa using (AffineIndependent.card_le_finrank_succ (k:=Real) (p:=b) hb_ind)
  have hle' : m ≤ Module.finrank Real (vectorSpan Real (Set.range b)) := by
    exact Nat.le_of_succ_le_succ hcard_le
  have hspan_le : vectorSpan Real (Set.range b) ≤ vectorSpan Real C :=
    vectorSpan_mono (k:=Real) hsubset
  have hle : m ≤ Module.finrank Real (vectorSpan Real C) :=
    le_trans hle' (Submodule.finrank_mono hspan_le)
  have hle'': m ≤ Module.finrank Real (affineSpan Real C).direction := by
    rw [direction_affineSpan]
    exact hle
  simpa [polyhedronDim] using hle''

/-- Construct a simplex from a finite affinely independent subset of a convex set. -/
private lemma simplex_of_affineIndependent_finite (n : Nat) (C : Set (Fin n → Real))
    (hC : Convex Real C) {t : Set (Fin n → Real)} (htC : t ⊆ C)
    (htind : AffineIndependent Real ((↑) : t → Fin n → Real)) {m : Nat} [Fintype t]
    (hcard : Fintype.card t = m + 1) :
    ∃ P ⊆ C, IsSimplex n m P := by
  classical
  have hcard' : Fintype.card (Fin (m + 1)) = Fintype.card t := by
    simpa using hcard.symm
  let e : Fin (m + 1) ≃ t := Fintype.equivOfCardEq hcard'
  let b : Fin (m + 1) → Fin n → Real := ((↑) : t → Fin n → Real) ∘ e
  refine ⟨convexHull Real (Set.range b), ?_, ?_⟩
  · have hrange : Set.range b ⊆ C := by
      intro x hx
      rcases hx with ⟨i, rfl⟩
      exact htC (e i).property
    exact convexHull_min hrange hC
  · refine ⟨b, ?_, rfl⟩
    exact htind.comp_embedding e.toEmbedding

/-- A nonempty convex set contains a simplex of dimension `polyhedronDim`. -/
lemma exists_simplex_dim_convexSetDim (n : Nat) (C : Set (Fin n → Real))
    (hC : Convex Real C) (hCne : C.Nonempty) :
    ∃ P ⊆ C, IsSimplex n (polyhedronDim C) P := by
  classical
  obtain ⟨t, htC, htspan, htind⟩ :=
    exists_affineIndependent (k:=Real) (V:=Fin n → Real) (s:=C)
  have htfin : t.Finite := by
    exact (finiteDimensional_iff_setFinite ℝ htind).mp inferInstance
  let ft := htfin.fintype
  have ht_nonempty : t.Nonempty := by
    apply (affineSpan_nonempty (k := ℝ) (s := t)).mp
    rw [htspan]
    exact (affineSpan_nonempty (k := ℝ) (s := C)).mpr hCne
  have hnonempty : Nonempty t := ht_nonempty.to_subtype
  have hrange : Set.range (Subtype.val : t → Fin n → ℝ) = t := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have rank_eq_card [Fintype t] [Nonempty t] :
      Fintype.card t = Module.finrank ℝ (vectorSpan ℝ t) + 1 := by
    have hcard_range : Fintype.card t =
        Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → Fin n → ℝ))) + 1 :=
      le_antisymm htind.card_le_finrank_succ
        (finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : t → Fin n → ℝ))
    rw [hrange] at hcard_range
    exact hcard_range
  have hcard : @Fintype.card t ft = polyhedronDim C + 1 := by
    rw [polyhedronDim, ← htspan, direction_affineSpan]
    exact @rank_eq_card ft hnonempty
  exact @simplex_of_affineIndependent_finite n C hC t htC htind (polyhedronDim C) ft hcard

/-- The dimension of a convex set `C` is the maximum of the dimensions of the
simplices contained in `C`. -/
theorem convexSetDim_isGreatest_simplex_dim (n : Nat) (C : Set (Fin n → Real))
    (hC : Convex Real C) (hCne : C.Nonempty) :
    IsGreatest {m : Nat | ∃ P : Set (Fin n → Real), P ⊆ C ∧ IsSimplex n m P}
      (polyhedronDim C) := by
  refine ⟨?_, ?_⟩
  · rcases exists_simplex_dim_convexSetDim n C hC hCne with ⟨P, hPC, hsimplex⟩
    exact ⟨P, hPC, hsimplex⟩
  · intro m hm
    rcases hm with ⟨P, hPC, hsimplex⟩
    exact simplex_dim_le_convexSetDim n C m P hPC hsimplex

/-- If `D` contains a `2`-simplex, then the dimension of `D` is at least `2`. -/
private lemma two_le_polyhedronDim_of_exists_simplex_two {n : Nat} {D : Set (Fin n → Real)}
    (hsimplex : ∃ P, P ⊆ D ∧ IsSimplex n 2 P) :
    2 ≤ polyhedronDim D := by
  rcases hsimplex with ⟨P, hPD, hP⟩
  simpa using (simplex_dim_le_convexSetDim n D 2 P hPD hP)

/-- A convex set contained in an affine subspace of dimension two and containing a
`2`-simplex has affine dimension two. -/
theorem polyhedronDim_eq_two_of_subset_affineSubspace_of_exists_simplex_two (n : Nat) (D : Set (Fin n → Real))
    (hconv : Convex Real D)
    (hsub :
      ∃ A : AffineSubspace Real (Fin n → Real),
        D ⊆ (A : Set (Fin n → Real)) ∧ Module.finrank Real A.direction = 2)
    (hsimplex : ∃ P, P ⊆ D ∧ IsSimplex n 2 P) :
    polyhedronDim D = 2 := by
  have _hconv : Convex Real D := hconv
  rcases hsub with ⟨A, hDA, hArank⟩
  have hle : polyhedronDim D ≤ 2 := by
    simpa [hArank] using
      (polyhedronDim_le_finrank_direction_of_subset_affineSubspace hDA)
  have hge : 2 ≤ polyhedronDim D :=
    two_le_polyhedronDim_of_exists_simplex_two (n := n) (D := D) hsimplex
  exact Nat.le_antisymm hle hge

open scoped Topology

/-- A set is locally simplicial if near each of its points it agrees with a finite union of
simplices contained in the set. The simplices may have different dimensions. -/
def Set.LocallySimplicial (n : ℕ) (S : Set (Fin n → Real)) : Prop :=
  ∀ x ∈ S,
    ∃ (𝒮 : Set (Set (Fin n → Real))) (U : Set (Fin n → Real)),
      𝒮.Finite ∧
        U ∈ nhds x ∧
          (∀ P ∈ 𝒮, ∃ m : ℕ, IsSimplex n m P ∧ P ⊆ S) ∧
            U ∩ (⋃₀ 𝒮) = U ∩ S

/-- A simplex is locally simplicial, witnessed at each point by the family containing
just that simplex. -/
theorem IsSimplex.locallySimplicial {n m : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsSimplex n m P) : Set.LocallySimplicial n P := by
  intro x hx
  refine ⟨{P}, Set.univ, Set.finite_singleton P, Filter.univ_mem, ?_, by simp⟩
  intro Q hQ
  have h : Q = P := Set.mem_singleton_iff.mp hQ
  subst Q
  exact ⟨m, hP, Set.Subset.rfl⟩

/-- If `x` is an affine combination of an affinely independent family `b` with a positive weight
at `j`, then `x` does not lie in the affine span of the other vertices. -/
lemma not_mem_affineSpan_facet_of_barycentric_weight_pos {n m : ℕ}
    {b : Fin (m + 1) → Fin n → Real} (hb : AffineIndependent Real b) {x : Fin n → Real}
    {μ : Fin (m + 1) → Real} (hμ1 : (∑ i, μ i) = 1) (hx : x = ∑ i, μ i • b i)
    {j : Fin (m + 1)} (hμj : 0 < μ j) :
    x ∉ affineSpan Real (b '' { i | i ≠ j }) := by
  classical
  intro hxspan
  have hw : (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), μ i) = (1 : Real) := by
    simpa using hμ1
  have hxcomb :
      (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b μ = x := by
    calc
      (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b μ
          = ∑ i : Fin (m + 1), μ i • b i := by
              simp [Finset.affineCombination_eq_linear_combination, hw]
      _ = x := by simpa using hx.symm
  have hm :
      (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b μ ∈
        affineSpan Real (b '' { i | i ≠ j }) := by
    simpa [hxcomb] using hxspan
  have hμj0 :
      μ j = 0 :=
    hb.eq_zero_of_affineCombination_mem_affineSpan (fs := Finset.univ) (w := μ) (s := { i | i ≠ j })
      hw hm (by simp) (by simp)
  exact (ne_of_gt hμj) hμj0

/-- Suppose `x` and `y` are affine combinations of `b` with weights `μ` and `ν`,
respectively, and `ν` is nonnegative. If `μ j > 0` and `ν j * μ i ≤ ν i * μ j` for all `i`,
then `y` belongs to the convex hull of `x` and the vertices opposite `j`. -/
lemma mem_cone_facet_of_min_ratio {n m : ℕ} {b : Fin (m + 1) → Fin n → Real} {x y : Fin n → Real}
    {μ ν : Fin (m + 1) → Real} (hμ1 : (∑ i, μ i) = 1) (hν0 : ∀ i, 0 ≤ ν i)
    (hν1 : (∑ i, ν i) = 1) (hx : x = ∑ i, μ i • b i) (hy : y = ∑ i, ν i • b i)
    {j : Fin (m + 1)} (hμj : 0 < μ j) (hcross : ∀ i, ν j * μ i ≤ ν i * μ j) :
    y ∈
      convexHull Real
        (Set.insert x (Set.range fun i : Fin m => b (Fin.succAbove j i))) := by
  classical
  let t : Real := ν j / μ j
  have htμj : t * μ j = ν j := by
    have hμjne : μ j ≠ 0 := ne_of_gt hμj
    dsimp [t]
    field_simp [hμjne]
  let b0 : Fin (m + 1) → Fin n → Real := Function.update b j x
  let g : Fin (m + 1) → Real := fun i => ν i - t * μ i
  let w : Fin (m + 1) → Real := Function.update g j t
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hi : i = j
    · have ht0 : 0 ≤ t := div_nonneg (hν0 j) (le_of_lt hμj)
      simp [w, hi, ht0]
    · have hdiv : (ν j * μ i) / μ j ≤ ν i := by
        exact (div_le_iff₀ hμj).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hcross i)
      have htμ : t * μ i ≤ ν i := by
        have htμ_eq : t * μ i = (ν j * μ i) / μ j := by
          simp [t, div_eq_mul_inv, mul_assoc, mul_comm]
        simpa [htμ_eq] using hdiv
      have : 0 ≤ g i := sub_nonneg.mpr htμ
      simpa [w, g, hi] using this
  have hw1 : (∑ i : Fin (m + 1), w i) = 1 := by
    have hjmem : j ∈ (Finset.univ : Finset (Fin (m + 1))) := by simp
    have hErase :
        (Finset.univ.erase j).sum g = (∑ i : Fin (m + 1), g i) - g j := by
      refine eq_sub_of_add_eq ?_
      exact
        Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (m + 1)))) (f := g) (a := j)
          (Finset.mem_univ j)
    have hsumg : (∑ i : Fin (m + 1), g i) = (1 : Real) - t := by
      have htm : (∑ i : Fin (m + 1), t * μ i) = t * (∑ i : Fin (m + 1), μ i) := by
        simpa using
          (Finset.mul_sum t (s := (Finset.univ : Finset (Fin (m + 1)))) (f := μ)).symm
      calc
        (∑ i : Fin (m + 1), g i) = (∑ i : Fin (m + 1), (ν i - t * μ i)) := by rfl
        _ = (∑ i : Fin (m + 1), ν i) - (∑ i : Fin (m + 1), t * μ i) := by
              simp [Finset.sum_sub_distrib]
        _ = (1 : Real) - t := by
              simp [hν1, hμ1, htm]
    calc
      (∑ i : Fin (m + 1), w i) = t + (Finset.univ.erase j).sum g := by
        simp [w, Finset.sum_update_of_mem hjmem]
      _ = t + ((∑ i : Fin (m + 1), g i) - g j) := by simp [hErase]
      _ = t + ((1 - t) - (ν j - t * μ j)) := by simp [hsumg, g]
      _ = 1 := by
        nlinarith [htμj]
  have hyw : y = ∑ i : Fin (m + 1), w i • b0 i := by
    have hjmem : j ∈ (Finset.univ : Finset (Fin (m + 1))) := by simp
    have hEq :
        (fun i : Fin (m + 1) => w i • b0 i) =
          Function.update (fun i => g i • b0 i) j (t • b0 j) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [w, b0, g]
      · simp [w, b0, g, hi]
    have hsum0 :
        (∑ i : Fin (m + 1), w i • b0 i) =
          t • b0 j + (Finset.univ.erase j).sum (fun i => g i • b0 i) := by
      simp [hEq, Finset.sum_update_of_mem hjmem]
    have hsum1 :
        (∑ i : Fin (m + 1), w i • b0 i) =
          t • x + (Finset.univ.erase j).sum (fun i => g i • b i) := by
      have hb0j : b0 j = x := by simp [b0]
      have hrest :
          (Finset.univ.erase j).sum (fun i => g i • b0 i) =
            (Finset.univ.erase j).sum (fun i => g i • b i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [b0, hij]
      simp [hsum0, hb0j, hrest]
    have hsum_g :
        (Finset.univ.erase j).sum (fun i => g i • b i) =
          (Finset.univ.erase j).sum (fun i => ν i • b i) -
            (Finset.univ.erase j).sum (fun i => (t * μ i) • b i) := by
      calc
        (Finset.univ.erase j).sum (fun i => g i • b i)
            = (Finset.univ.erase j).sum (fun i => (ν i - t * μ i) • b i) := by rfl
        _ = (Finset.univ.erase j).sum (fun i => (ν i • b i - (t * μ i) • b i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [sub_smul]
        _ =
            (Finset.univ.erase j).sum (fun i => ν i • b i) -
              (Finset.univ.erase j).sum (fun i => (t * μ i) • b i) := by
              simp [Finset.sum_sub_distrib]
    have htx :
        t • x = ∑ i : Fin (m + 1), (t * μ i) • b i := by
      calc
        t • x = t • (∑ i : Fin (m + 1), μ i • b i) := by simp [hx]
        _ = ∑ i : Fin (m + 1), t • (μ i • b i) := by
              simpa using
                (Finset.smul_sum (s := (Finset.univ : Finset (Fin (m + 1))))
                  (f := fun i : Fin (m + 1) => μ i • b i) (r := t))
        _ = ∑ i : Fin (m + 1), (t * μ i) • b i := by
              simp [smul_smul]
    have hsplit :
        (∑ i : Fin (m + 1), (t * μ i) • b i) =
          (Finset.univ.erase j).sum (fun i => (t * μ i) • b i) + (t * μ j) • b j := by
      have := (Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (m + 1))))
        (f := fun i : Fin (m + 1) => (t * μ i) • b i) (a := j) (by simp : j ∈ (Finset.univ : Finset (Fin (m + 1)))))
      -- `sum_erase_add` gives `erase` sum + term = full sum.
      exact this.symm
    have hy' : y = ∑ i : Fin (m + 1), ν i • b i := hy
    have hνsplit :
        (∑ i : Fin (m + 1), ν i • b i) =
          (Finset.univ.erase j).sum (fun i => ν i • b i) + (ν j) • b j := by
      have := (Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (m + 1))))
        (f := fun i : Fin (m + 1) => ν i • b i) (a := j) (by simp : j ∈ (Finset.univ : Finset (Fin (m + 1)))))
      exact this.symm
    -- Put everything together.
    have :
        (∑ i : Fin (m + 1), w i • b0 i) = ∑ i : Fin (m + 1), ν i • b i := by
      calc
        (∑ i : Fin (m + 1), w i • b0 i)
            = t • x + (Finset.univ.erase j).sum (fun i => g i • b i) := hsum1
        _ = t • x +
              (((Finset.univ.erase j).sum (fun i => ν i • b i)) -
                ((Finset.univ.erase j).sum (fun i => (t * μ i) • b i))) := by
              simp [hsum_g]
        _ = (∑ i : Fin (m + 1), (t * μ i) • b i) +
              (((Finset.univ.erase j).sum (fun i => ν i • b i)) -
                ((Finset.univ.erase j).sum (fun i => (t * μ i) • b i))) := by
              simp [htx]
        _ = (((Finset.univ.erase j).sum (fun i => (t * μ i) • b i)) + (t * μ j) • b j) +
              (((Finset.univ.erase j).sum (fun i => ν i • b i)) -
                ((Finset.univ.erase j).sum (fun i => (t * μ i) • b i))) := by
              rw [hsplit]
        _ = (t * μ j) • b j + (Finset.univ.erase j).sum (fun i => ν i • b i) := by
              abel
        _ = (ν j) • b j + (Finset.univ.erase j).sum (fun i => ν i • b i) := by
              simp [htμj]
        _ = ∑ i : Fin (m + 1), ν i • b i := by
              -- reorder using `hνsplit`.
              have hcomm :
                  (ν j) • b j + (Finset.univ.erase j).sum (fun i => ν i • b i) =
                    (Finset.univ.erase j).sum (fun i => ν i • b i) + (ν j) • b j := by
                ac_rfl
              -- `hνsplit` was proved as `sum = erase + term`, so use its symmetric form.
              exact hcomm.trans hνsplit.symm
    simpa [hy'] using this.symm
  have hy_mem : y ∈ convexHull Real (Set.range b0) :=
    mem_convexHull_range_iff_exists_barycentric_weights_fintype.mpr ⟨w, hw0, hw1, hyw⟩
  rwa [show Set.range b0 =
    Set.insert x (Set.range fun i : Fin m => b (j.succAbove i)) from
      Fin.range_update_eq_insert_range_succAbove b j x] at hy_mem

/-- Replacing vertex `j` of an affinely independent family with an affine combination
having positive weight at `j` gives a simplex of the same dimension. -/
lemma isSimplex_cone_over_facet {n m : ℕ} {b : Fin (m + 1) → Fin n → Real} (hb : AffineIndependent Real b)
    {x : Fin n → Real} {μ : Fin (m + 1) → Real} (hμ1 : (∑ i, μ i) = 1)
    (hx : x = ∑ i, μ i • b i) {j : Fin (m + 1)} (hμj : 0 < μ j) :
    let P : Set (Fin n → Real) :=
      convexHull Real (Set.insert x (Set.range fun i : Fin m => b (Fin.succAbove j i)))
    IsSimplex n m P := by
  intro P
  have hnot := not_mem_affineSpan_facet_of_barycentric_weight_pos hb hμ1 hx hμj
  refine ⟨Function.update b j x, hb.affineIndependent_update_of_notMem_affineSpan hnot, ?_⟩
  exact congrArg (convexHull Real) (Fin.range_update_eq_insert_range_succAbove b j x).symm

/-- For a point `x` in an `m`-simplex `C`, the hulls of `x` and the opposite facets
cover `C` using the same vertex family. Each `y ∈ C` lies in one of these hulls that is itself
an `m`-simplex contained in `C` and contains `x`. -/
theorem simplex_exists_subsimplex_through_point {n m : ℕ} {C : Set (Fin n → Real)}
    {x : Fin n → Real} (hC : IsSimplex n m C) (hx : x ∈ C) :
    ∃ b : Fin (m + 1) → Fin n → Real,
      AffineIndependent Real b ∧
        C = convexHull Real (Set.range b) ∧
          ∀ y ∈ C,
            ∃ j : Fin (m + 1),
              let P : Set (Fin n → Real) :=
                convexHull Real
                  (Set.insert x (Set.range fun i : Fin m => b (Fin.succAbove j i)))
              P ⊆ C ∧ IsSimplex n m P ∧ x ∈ P ∧ y ∈ P := by
  classical
  rcases hC with ⟨b, hb, rfl⟩
  refine ⟨b, hb, rfl, ?_⟩
  intro y hy
  obtain ⟨μ, hμ0, hμ1, hxμ⟩ :=
    mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hx
  obtain ⟨ν, hν0, hν1, hyν⟩ :=
    mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hy
  rcases exists_index_min_ratio_barycentric (μ := μ) (ν := ν) hμ0 hμ1 hν0 with ⟨j, hμj, hcross⟩
  refine ⟨j, ?_⟩
  -- Define the candidate subsimplex.
  let P : Set (Fin n → Real) :=
    convexHull Real (Set.insert x (Set.range fun i : Fin m => b (Fin.succAbove j i)))
  have hPC : P ⊆ convexHull Real (Set.range b) := by
    refine convexHull_min ?_ (convex_convexHull Real (Set.range b))
    intro z hz
    rcases hz with (rfl | hz)
    · exact hx
    · rcases hz with ⟨i, rfl⟩
      exact (subset_convexHull (𝕜 := Real) (s := Set.range b)) ⟨j.succAbove i, rfl⟩
  have hxP : x ∈ P := by
    refine (subset_convexHull (𝕜 := Real)
      (s := Set.insert x (Set.range fun i : Fin m => b (Fin.succAbove j i)))) ?_
    exact Set.mem_insert x _
  have hyP : y ∈ P := by
    simpa [P] using
      (mem_cone_facet_of_min_ratio (b := b) (x := x) (y := y) (μ := μ) (ν := ν)
        hμ1 hν0 hν1 hxμ hyν hμj hcross)
  have hsimplexP : IsSimplex n m P := by
    simpa [P] using
      (isSimplex_cone_over_facet (b := b) hb (x := x) (μ := μ) hμ1 hxμ (j := j) hμj)
  exact ⟨hPC, hsimplexP, hxP, hyP⟩

set_option maxHeartbeats 2000000 in
/-- In the relative topology of the convex hull of an affinely independent family,
the barycentric coordinate of vertex `j` is eventually greater than `1 - δ` near that vertex
for each `δ > 0`. -/
lemma AffineIndependent.vertex_coord_eventually_gt {n m : ℕ} {b : Fin (m + 1) → Fin n → Real}
    (hb : AffineIndependent Real b) (j : Fin (m + 1)) {δ : Real} (hδ : 0 < δ) :
    ∀ᶠ z : {z // z ∈ convexHull Real (Set.range b)} in
      nhds
        (⟨b j,
          (subset_convexHull (𝕜 := Real) (s := Set.range b) ⟨j, rfl⟩)⟩ :
          {z // z ∈ convexHull Real (Set.range b)}),
      (1 - δ) <
        (AffineIndependent.affineBasisOnSpan (b := b) hb).coord j
          ⟨z.1, convexHull_subset_affineSpan (𝕜 := Real) (s := Set.range b) z.2⟩ := by
  classical
  set S : Set (Fin n → Real) := convexHull Real (Set.range b)
  set B : AffineBasis (Fin (m + 1)) Real (affineSpan Real (Set.range b)) :=
    AffineIndependent.affineBasisOnSpan (b := b) hb
  set z0 : {z // z ∈ S} :=
    (⟨b j, (subset_convexHull (𝕜 := Real) (s := Set.range b) ⟨j, rfl⟩)⟩ : {z // z ∈ S})
  let incl : {z // z ∈ S} → affineSpan Real (Set.range b) :=
    fun z => ⟨z.1, convexHull_subset_affineSpan (𝕜 := Real) (s := Set.range b) z.2⟩
  let g : {z // z ∈ S} → Real := fun z => B.coord j (incl z)
  have hcont_incl : Continuous incl :=
    (continuous_subtype_val.subtype_mk fun z =>
      convexHull_subset_affineSpan (𝕜 := Real) (s := Set.range b) z.2)
  letI : Nonempty (affineSpan Real (Set.range b)) := ⟨B j⟩
  have hcoord : Continuous (fun x : affineSpan Real (Set.range b) => B.coord j x) :=
    AffineMap.continuous_of_finiteDimensional (𝕜 := ℝ) (PE := affineSpan ℝ (Set.range b)) (E := (affineSpan ℝ (Set.range b)).direction) (F := ℝ) (PF := ℝ) (B.coord j)
  have hcont_g : Continuous g := hcoord.comp hcont_incl
  have hg0 : g z0 = 1 := by
    have hincl : incl z0 = B j := by
      exact (hb.affineBasisOnSpan_apply j).symm
    simp [g, hincl]
  have hI : Set.Ioi (1 - δ) ∈ nhds (1 : Real) := Ioi_mem_nhds (by linarith)
  have hI' : Set.Ioi (1 - δ) ∈ nhds (g z0) := by
    simpa [hg0] using hI
  have : g ⁻¹' Set.Ioi (1 - δ) ∈ nhds z0 := by
    simpa using (hcont_g.continuousAt.tendsto hI')
  simpa [Filter.Eventually, g, Set.preimage, Set.mem_Ioi, S, z0] using this

/-- The family of vertices `{0} ∪ {Pi.single i M}` is affinely independent when `M ≠ 0`. -/
lemma affineIndependent_zero_piSingle {n : ℕ} {M : Real} (hM : M ≠ 0) :
    let b : Fin (n + 1) → Fin n → Real := Fin.cases 0 (fun i : Fin n => Pi.single i M)
    AffineIndependent Real b := by
  intro b
  apply (affineIndependent_iff_linearIndependent_tail_sub (k := ℝ) b).2
  simpa [b] using
    (Pi.linearIndependent_single_of_ne_zero (R := ℝ) (v := fun _ : Fin n => M) (fun _ => hM))

/-- The convex hull of `{0} ∪ {Pi.single i M}` is an `n`-simplex when `M ≠ 0`. -/
lemma isSimplex_convexHull_zero_piSingle {n : ℕ} {M : Real} (hM : M ≠ 0) :
    let b : Fin (n + 1) → Fin n → Real := Fin.cases 0 (fun i : Fin n => Pi.single i M)
    IsSimplex n n (convexHull Real (Set.range b)) := by
  intro b
  refine ⟨b, affineIndependent_zero_piSingle (n := n) (M := M) hM, rfl⟩

/-- A nonnegative vector with sum bounded by `M` lies in the simplex `convexHull {0, M e_i}`. -/
lemma mem_convexHull_zero_piSingle_of_nonneg_sum_le {n : ℕ} {M : Real} (hM : 0 < M)
    (y : Fin n → Real) (hy0 : ∀ i, 0 ≤ y i) (hysum : (∑ i : Fin n, y i) ≤ M) :
    let b : Fin (n + 1) → Fin n → Real := Fin.cases 0 (fun i : Fin n => Pi.single i M)
    y ∈ convexHull Real (Set.range b) := by
  classical
  intro b
  have hM0 : M ≠ 0 := ne_of_gt hM
  -- Barycentric weights for the vertices `0, Pi.single i M`.
  let μ : Fin (n + 1) → Real :=
    Fin.cases (1 - (∑ i : Fin n, y i) / M) (fun i : Fin n => y i / M)
  have hμ0 : ∀ i, 0 ≤ μ i := by
    intro i
    cases i using Fin.cases with
    | zero =>
        -- weight at `0`
        have hle1 : (∑ i : Fin n, y i) / M ≤ (1 : Real) := (div_le_one hM).2 hysum
        -- `0 ≤ 1 - a` simplifies to `a ≤ 1`.
        simpa [μ, sub_nonneg] using hle1
    | succ i =>
        -- weights at `Pi.single i M`
        simpa [μ] using div_nonneg (hy0 i) (le_of_lt hM)
  have hμ1 : (∑ i : Fin (n + 1), μ i) = (1 : Real) := by
    calc
      (∑ i : Fin (n + 1), μ i) = μ 0 + ∑ i : Fin n, μ i.succ := by
        simpa using (Fin.sum_univ_succ μ)
      _ = (1 - (∑ i : Fin n, y i) / M) + ∑ i : Fin n, y i / M := by
        simp [μ]
      _ = (1 - (∑ i : Fin n, y i) / M) + ((∑ i : Fin n, y i) / M) := by
        congr 1
        -- `∑ (y i / M) = (∑ y i) / M`.
        symm
        simpa using
          (Finset.sum_div (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n => y i)
            (a := M))
      _ = 1 := by ring
  have hterm (i : Fin n) :
      (y i / M) • (Pi.single i M : Fin n → Real) = (Pi.single i (y i) : Fin n → Real) := by
    ext j
    by_cases hji : j = i
    · subst j
      have hdiv : y i / M * M = y i := by field_simp [hM0]
      simp [Pi.single, hdiv]
    · simp [Pi.single, hji]
  have hμy : y = ∑ i : Fin (n + 1), μ i • b i := by
    have hsum :
        (∑ i : Fin (n + 1), μ i • b i) = y := by
      calc
        (∑ i : Fin (n + 1), μ i • b i) = μ 0 • b 0 + ∑ i : Fin n, μ i.succ • b i.succ := by
          simpa using (Fin.sum_univ_succ fun i : Fin (n + 1) => μ i • b i)
        _ = ∑ i : Fin n, (y i / M) • (Pi.single i M : Fin n → Real) := by
          simp [μ, b]
        _ = ∑ i : Fin n, (Pi.single i (y i) : Fin n → Real) := by
          simp [hterm]
        _ = y := by
          simpa using (Finset.univ_sum_single (fun i : Fin n => y i))
    exact hsum.symm
  have hy_mem :
      y ∈
      {z : Fin n → Real |
        ∃ w : Fin (n + 1) → Real,
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = (1 : Real)) ∧ z = ∑ i, w i • b i} := by
    exact ⟨μ, hμ0, hμ1, hμy⟩
  simpa [convexHull_range_eq_setOf_weighted_sum (n := n) (m := n) (b := b)] using hy_mem
