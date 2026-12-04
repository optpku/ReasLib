/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.IntegerProgramming.EvenParity
public import ReasLib.Optimization.IntegerProgramming.Integral
public import ReasLib.Optimization.IntegerProgramming.IntegerHull
public import Mathlib.Data.Fintype.Powerset
import ReasLib.Algebra.BigOperators.Binary
import ReasLib.Analysis.Normed.CoordinateDual
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ReasLib.Optimization.IntegerProgramming.ZeroOne
import all ReasLib.Optimization.MixedInteger

/-!
# Parity polytope

The convex hull of binary vectors with even coordinate sum is the region in the
unit cube cut out by the odd-set inequalities. Each such inequality excludes
the binary indicator of an odd subset. The module also gives an explicit
even-parity maximizer for a linear objective and a dual certificate of
optimality, and proves integrality of the odd-set polyhedron.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.9.
-/

@[expose] public section

open scoped BigOperators IntegerVectorNotation Matrix

namespace ReasLib.Optimization.IntegerProgramming

/-- The number of coordinates of `x` that are equal to `1`. -/
noncomputable def one_coordinate_count {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = 1).card

/-- The `0,1` vectors in `ℝ^n` with an even number of `1` coordinates. -/
def even_zero_one_vectors (n : ℕ) : Set (Fin n → ℝ) :=
  {x | is_zero_one_vector x ∧ Even (one_coordinate_count x)}

/-- The `0,1` vectors in `ℝ^n` with an odd number of `1` coordinates. -/
def odd_zero_one_vectors (n : ℕ) : Set (Fin n → ℝ) :=
  {x | is_zero_one_vector x ∧ Odd (one_coordinate_count x)}

/-- The odd-set inequality associated with the subset `S`. -/
def odd_set_inequality {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - 1

/-- The odd-cardinality subsets of `Fin n`, used to index the odd-set halfspaces. -/
abbrev odd_subset (n : ℕ) :=
  {S : Finset (Fin n) // Odd S.card}

/-- The reduced dual objective for odd-set weights `y` and upper-bound weights `z` is
`∑_{S ∈ 𝒮} (|S| - 1) y_S + ∑_{i ∈ N} z_i`. -/
def odd_set_dual_objective {n : ℕ}
    (y : odd_subset n → ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ S, ((S.1.card : ℝ) - 1) * y S) + ∑ i, z i

/-- Reduced dual feasibility for the odd-set rows and the unit box:
`y ≥ 0`, `z ≥ 0`, and
`∑_{S ∈ 𝒮, i ∈ S} y_S - ∑_{S ∈ 𝒮, i ∉ S} y_S + z_i ≥ c_i` for every `i`. -/
def odd_set_dual_feasible {n : ℕ}
    (c : Fin n → ℝ) (y : odd_subset n → ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ S, 0 ≤ y S) ∧
    (∀ i, 0 ≤ z i) ∧
      ∀ i,
        c i ≤ (∑ S, (if i ∈ S.1 then (1 : ℝ) else -1) * y S) + z i

/-- The even-cardinality subsets of `Fin n`, used for the odd-parity companion system. -/
abbrev even_subset (n : ℕ) :=
  {S : Finset (Fin n) // Even S.card}

/-- The odd-set polyhedron: the box intersected with all odd-set halfspaces. -/
def odd_set_polyhedron (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (0 : Fin n → ℝ) 1 ∩ ⋂ S : odd_subset n, {x : Fin n → ℝ | odd_set_inequality S.1 x}

/-- The even-set companion polyhedron: the same box intersected with all even-set halfspaces. -/
def even_set_polyhedron (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (0 : Fin n → ℝ) 1 ∩ ⋂ S : even_subset n, {x : Fin n → ℝ | odd_set_inequality S.1 x}

/-- A point belongs to the odd-set polyhedron exactly when it lies in the unit box and satisfies
every row indexed by an odd-cardinality support. -/
theorem mem_odd_set_polyhedron_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ odd_set_polyhedron n ↔
      x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧ ∀ S : odd_subset n, odd_set_inequality S.1 x := by
  simp only [odd_set_polyhedron, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]

/-- A point belongs to the even-set polyhedron exactly when it lies in the unit box and satisfies
every row indexed by an even-cardinality support. -/
theorem mem_even_set_polyhedron_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ even_set_polyhedron n ↔
      x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧ ∀ S : even_subset n, odd_set_inequality S.1 x := by
  simp only [even_set_polyhedron, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]

/-- On a `0/1` vector, a finite coordinate sum is the cardinality of the
coordinates equal to `1` on that finite set. -/
lemma sum_eq_card_filter_of_zero_one {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (hx : is_zero_one_vector x) :
    S.sum x = ((S.filter fun i ↦ x i = 1).card : ℝ) := by
  classical
  have hfilter : (S.filter fun i ↦ x i ≠ 0) = S.filter fun i ↦ x i = 1 := by
    ext i
    rcases is_zero_one_vector.apply hx i with hi | hi <;> simp [hi]
  rw [← hfilter]
  exact Finset.sum_eq_card_filter_of_binary S x (fun i _ ↦ is_zero_one_vector.apply hx i)

/-- A `0/1` vector satisfies the inequality indexed by any subset of the
opposite parity. -/
lemma odd_set_inequality_of_zero_one_vector_of_opposite_parity
    {n : ℕ} {x : Fin n → ℝ} {S : Finset (Fin n)}
    (hx : is_zero_one_vector x)
    (hparity :
      (Even (one_coordinate_count x) ∧ Odd S.card) ∨
        (Odd (one_coordinate_count x) ∧ Even S.card)) :
    odd_set_inequality S x := by
  classical
  let a : ℕ := (S.filter fun i ↦ x i = 1).card
  let b : ℕ := ((Finset.univ \ S).filter fun i ↦ x i = 1).card
  have hsumS : S.sum x = (a : ℝ) := by
    simpa [a] using sum_eq_card_filter_of_zero_one x S hx
  have hsumSc : (Finset.univ \ S).sum x = (b : ℝ) := by
    simpa [b] using sum_eq_card_filter_of_zero_one x (Finset.univ \ S) hx
  have hsplit :
      a + b = one_coordinate_count x := by
    -- The `1`-coordinates split into those inside `S` and those outside `S`.
    have hfilterS :
        (Finset.univ.filter fun i : Fin n ↦ x i = 1).filter (fun i ↦ i ∈ S) =
          S.filter fun i ↦ x i = 1 := by
      ext i
      simp [and_comm]
    have hfilterSc :
        (Finset.univ.filter fun i : Fin n ↦ x i = 1).filter (fun i ↦ ¬ i ∈ S) =
          (Finset.univ \ S).filter fun i ↦ x i = 1 := by
      ext i
      simp [Finset.sdiff_eq_filter, and_comm]
    have hsplit_raw :
        ((Finset.univ.filter fun i : Fin n ↦ x i = 1).filter (fun i ↦ i ∈ S)).card +
            ((Finset.univ.filter fun i : Fin n ↦ x i = 1).filter (fun i ↦ ¬ i ∈ S)).card =
          (Finset.univ.filter fun i : Fin n ↦ x i = 1).card := by
      let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = 1
      simpa [T] using
        (show (T.filter fun i : Fin n ↦ i ∈ S).card +
            (T.filter fun i : Fin n ↦ ¬ i ∈ S).card = T.card from
          T.card_filter_add_card_filter_not fun i : Fin n ↦ i ∈ S)
    rw [hfilterS, hfilterSc] at hsplit_raw
    unfold a b one_coordinate_count
    simpa using hsplit_raw
  have ha_le : a ≤ S.card := by
    simpa [a] using Finset.card_filter_le S (fun i : Fin n ↦ x i = 1)
  unfold odd_set_inequality
  rw [hsumS, hsumSc]
  by_cases hlt : a < S.card
  · -- Strict inequality on the number of `1`-coordinates inside `S` gives the desired bound.
    have hS_pos : 0 < S.card := Nat.zero_lt_of_lt hlt
    have hS_one : 1 ≤ S.card := Nat.succ_le_of_lt hS_pos
    have ha_nat : a ≤ S.card - 1 := Nat.le_pred_of_lt hlt
    have ha_real : (a : ℝ) ≤ (S.card : ℝ) - 1 := by
      have ha_real' : (a : ℝ) ≤ (((S.card - 1 : ℕ) : ℝ)) := by
        exact_mod_cast ha_nat
      have hsub_add_nat : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hS_one
      have hsub_add : (((S.card - 1 : ℕ) : ℝ)) + 1 = S.card := by
        simpa [Nat.cast_add] using congrArg (fun t : ℕ ↦ (t : ℝ)) hsub_add_nat
      linarith
    have hb_nonneg : (0 : ℝ) ≤ b := by positivity
    linarith
  · -- If every coordinate in `S` is `1`, parity forces at least one `1` outside `S`.
    have ha_eq : a = S.card := le_antisymm ha_le (le_of_not_gt hlt)
    have hb_ne_zero : b ≠ 0 := by
      intro hb_zero
      rcases hparity with hpair | hpair
      · have h_even_card : Even S.card := by
          have h_even_ab : Even (a + b) := by
            rw [← hsplit] at hpair
            exact hpair.1
          rwa [ha_eq, hb_zero, add_zero] at h_even_ab
        exact (Nat.not_even_iff_odd.mpr hpair.2) h_even_card
      · have h_odd_card : Odd S.card := by
          have h_odd_ab : Odd (a + b) := by
            rw [← hsplit] at hpair
            exact hpair.1
          rwa [ha_eq, hb_zero, add_zero] at h_odd_ab
        exact (Nat.not_odd_iff_even.mpr hpair.2) h_odd_card
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_ne_zero
    have hb_real : (0 : ℝ) < b := by
      exact_mod_cast hb_pos
    have ha_real : (a : ℝ) = S.card := by
      exact_mod_cast ha_eq
    have hb_one : (1 : ℝ) ≤ b := by
      exact_mod_cast (Nat.succ_le_of_lt hb_pos)
    linarith

/-- Every even `0/1` vector satisfies each odd-set inequality. -/
lemma odd_set_inequality_of_even_zero_one_vector {n : ℕ} {x : Fin n → ℝ} {S : Finset (Fin n)}
    (hx : is_zero_one_vector x)
    (h_even : Even (one_coordinate_count x))
    (hS_odd : Odd S.card) :
    odd_set_inequality S x := by
  exact odd_set_inequality_of_zero_one_vector_of_opposite_parity hx (Or.inl ⟨h_even, hS_odd⟩)

/-- The box constraints alone give the weak bound with right-hand side
`|S|`. -/
lemma odd_set_inequality_upper_bound_of_mem_box {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) (S : Finset (Fin n)) :
    S.sum x - (Finset.univ \ S).sum x ≤ S.card := by
  rcases hx with ⟨hx0, hx1⟩
  -- Bound the positive part by `|S|` and drop the nonnegative complementary sum.
  have hsum_le : S.sum x ≤ S.card := by
    calc
      S.sum x ≤ S.sum fun _ : Fin n ↦ (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hx1 i
      _ = S.card := by simp
  have hcomp_nonneg : (0 : ℝ) ≤ (Finset.univ \ S).sum x := by
    exact Finset.sum_nonneg fun i hi ↦ hx0 i
  linarith

/-- Every `0/1` vector lies in the unit box. -/
lemma is_zero_one_vector_mem_box {n : ℕ} {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) :
    x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  have hCube := mem_zero_one_cube_iff.mpr (is_zero_one_vector_iff.mp hx)
  have hBox := Set.mem_univ_pi.mp (zero_one_cube_subset_unit_box n hCube)
  exact ⟨fun i ↦ (hBox i).1, fun i ↦ (hBox i).2⟩

/-- Each odd-set inequality defines a convex halfspace. -/
lemma convex_odd_set_halfspace {n : ℕ} (S : Finset (Fin n)) :
    Convex ℝ {x : Fin n → ℝ | odd_set_inequality S x} := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (∑ i ∈ S, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) -
      ∑ i ∈ (Finset.univ \ S), (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  -- The odd-set inequality is the preimage of a real interval under a linear functional.
  have hf :
      {x : Fin n → ℝ | odd_set_inequality S x} = f ⁻¹' Set.Iic ((S.card : ℝ) - 1) := by
    ext x
    simp [odd_set_inequality, f]
  rw [hf]
  exact (convex_Iic _).linear_preimage f

/-- The right-hand side odd-set system is a convex set. -/
lemma convex_odd_set_polyhedron (n : ℕ) :
    Convex ℝ (odd_set_polyhedron n) := by
  -- The box is convex, and intersecting it with all odd-set halfspaces preserves convexity.
  refine (convex_Icc _ _).inter ?_
  refine convex_iInter fun S ↦ ?_
  exact convex_odd_set_halfspace S.1

/-- The even-parity companion system is convex for the same reason. -/
lemma convex_even_set_polyhedron (n : ℕ) :
    Convex ℝ (even_set_polyhedron n) := by
  -- The companion polyhedron differs only by the parity of the indexing family.
  refine (convex_Icc _ _).inter ?_
  refine convex_iInter fun S ↦ ?_
  exact convex_odd_set_halfspace S.1

/-- Every even `0/1` vector lies in the odd-set polyhedron. -/
lemma even_zero_one_vectors_subset_odd_set_polyhedron (n : ℕ) :
    even_zero_one_vectors n ⊆ odd_set_polyhedron n := by
  intro x hx
  rcases hx with ⟨hx_zero_one, hx_even⟩
  constructor
  · -- The box constraints are the standard `0/1` coordinate bounds.
    exact is_zero_one_vector_mem_box hx_zero_one
  · -- The odd-set inequalities are the parity counting argument proved above.
    rw [Set.mem_iInter]
    intro S
    exact odd_set_inequality_of_even_zero_one_vector hx_zero_one hx_even S.2

/-- Every odd `0/1` vector lies in the even-parity companion
polyhedron. -/
lemma odd_zero_one_vectors_subset_even_set_polyhedron (n : ℕ) :
    odd_zero_one_vectors n ⊆ even_set_polyhedron n := by
  intro x hx
  rcases hx with ⟨hx_zero_one, hx_odd⟩
  constructor
  · -- The box constraints are again just the coordinatewise `0/1` bounds.
    exact is_zero_one_vector_mem_box hx_zero_one
  · -- The parity-mismatch lemma closes every even-indexed inequality.
    rw [Set.mem_iInter]
    intro S
    exact
      odd_set_inequality_of_zero_one_vector_of_opposite_parity hx_zero_one
        (Or.inr ⟨hx_odd, S.2⟩)

/-- The rational row type collecting the lower-box, upper-box, and
odd-set inequalities. -/
private abbrev oddSetRow (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ odd_subset n

/-- The rational matrix encoding the odd-set system together with the
box constraints. -/
private def oddSetPresentationMatrix (n : ℕ) : Matrix (oddSetRow n) (Fin n) ℚ
  | Sum.inl (Sum.inl i), j => if j = i then -1 else 0
  | Sum.inl (Sum.inr i), j => if j = i then 1 else 0
  | Sum.inr S, j => if j ∈ S.1 then 1 else -1

/-- The rational right-hand side of the finite odd-set presentation. -/
private def oddSetPresentationRhs (n : ℕ) : oddSetRow n → ℚ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr S => (S.1.card : ℚ) - 1

/-- The odd-set polyhedron is a rational polyhedron. -/
lemma odd_set_polyhedron_is_rational_polyhedron (n : ℕ) :
    is_rational_polyhedron (odd_set_polyhedron n) := by
  classical
  let ρ := oddSetRow n
  let A : Matrix (Fin (Fintype.card ρ)) (Fin n) ℚ :=
    Matrix.reindex (Fintype.equivFin ρ) (Equiv.refl _) (oddSetPresentationMatrix n)
  let b : Fin (Fintype.card ρ) → ℚ :=
    oddSetPresentationRhs n ∘ (Fintype.equivFin ρ).symm
  rw [is_rational_polyhedron_iff]
  refine ⟨Fintype.card ρ, A, b, ?_⟩
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hbox, hineq⟩
    intro i
    rcases hrowEq : (Fintype.equivFin ρ).symm i with (r | r) | S
    · have hEval :
          (((A.map (Rat.castHom ℝ)).mulVec x) i : ℝ) = -x r := by
        calc
          (((A.map (Rat.castHom ℝ)).mulVec x) i : ℝ) =
              ∑ j, (((if j = r then (-1 : ℚ) else 0 : ℚ) : ℝ) * x j) := by
                simp [hrowEq, A, oddSetPresentationMatrix, Matrix.reindex_apply, Matrix.mulVec,
                  dotProduct]
          _ = ∑ j, if j = r then -x j else 0 := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                by_cases h : j = r <;> simp [h]
          _ = -x r := by
                simp
      have hrow : -x r ≤ 0 := by
        exact neg_nonpos.mpr (hbox.1 r)
      have hRhs : (fun i ↦ (b i : ℝ)) i = 0 := by
        dsimp [b]
        rw [hrowEq]
        simp [oddSetPresentationRhs]
      rw [hEval, hRhs]
      exact hrow
    · have hEval :
          (((A.map (Rat.castHom ℝ)).mulVec x) i : ℝ) = x r := by
        calc
          (((A.map (Rat.castHom ℝ)).mulVec x) i : ℝ) =
              ∑ j, (((if j = r then (1 : ℚ) else 0 : ℚ) : ℝ) * x j) := by
                simp [hrowEq, A, oddSetPresentationMatrix, Matrix.reindex_apply, Matrix.mulVec,
                  dotProduct]
          _ = ∑ j, if j = r then x j else 0 := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                by_cases h : j = r <;> simp [h]
          _ = x r := by
                simp
      have hRhs : (fun i ↦ (b i : ℝ)) i = 1 := by
        dsimp [b]
        rw [hrowEq]
        simp [oddSetPresentationRhs]
      rw [hEval, hRhs]
      exact hbox.2 r
    · have hEval :
          (((A.map (Rat.castHom ℝ)).mulVec x) i : ℝ) =
            ∑ j, if j ∈ S.1 then x j else -x j := by
        calc
          (((A.map (Rat.castHom ℝ)).mulVec x) i : ℝ) =
              ∑ j, (((if j ∈ S.1 then (1 : ℚ) else -1 : ℚ) : ℝ) * x j) := by
                simp [hrowEq, A, oddSetPresentationMatrix, Matrix.reindex_apply, Matrix.mulVec,
                  dotProduct]
          _ = ∑ j, if j ∈ S.1 then x j else -x j := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                by_cases h : j ∈ S.1 <;> simp [h]
      have hsum :
          (∑ j, if j ∈ S.1 then x j else -x j) =
            S.1.sum x - (Finset.univ \ S.1).sum x := by
        simp [Finset.sum_ite, Finset.sdiff_eq_filter, sub_eq_add_neg]
      have htarget :
          (∑ j, if j ∈ S.1 then x j else -x j) ≤ (S.1.card : ℝ) - 1 := by
        rw [hsum]
        exact (Set.mem_iInter.mp hineq) S
      have hRhs : (fun i ↦ (b i : ℝ)) i = (S.1.card : ℝ) - 1 := by
        dsimp [b]
        rw [hrowEq]
        simp [oddSetPresentationRhs]
      rw [hEval, hRhs]
      exact htarget
  · intro hx
    refine ⟨?_, ?_⟩
    · constructor
      · intro r
        have hr := hx ((Fintype.equivFin ρ) (Sum.inl (Sum.inl r)))
        have hEval :
            (((A.map (Rat.castHom ℝ)).mulVec x)
              ((Fintype.equivFin ρ) (Sum.inl (Sum.inl r))) : ℝ) = -x r := by
          calc
            (((A.map (Rat.castHom ℝ)).mulVec x)
                ((Fintype.equivFin ρ) (Sum.inl (Sum.inl r))) : ℝ) =
                ∑ j, (((if j = r then (-1 : ℚ) else 0 : ℚ) : ℝ) * x j) := by
                  simp [A, oddSetPresentationMatrix, Matrix.reindex_apply, Matrix.mulVec,
                    dotProduct]
            _ = ∑ j, if j = r then -x j else 0 := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  by_cases h : j = r <;> simp [h]
            _ = -x r := by
                  simp
        have hrow : -x r ≤ 0 := by
          have hRhs :
              (fun i ↦ (b i : ℝ)) ((Fintype.equivFin ρ) (Sum.inl (Sum.inl r))) = 0 := by
            simp [b, oddSetPresentationRhs]
          rw [hEval, hRhs] at hr
          exact hr
        exact neg_nonpos.mp hrow
      · intro r
        have hr := hx ((Fintype.equivFin ρ) (Sum.inl (Sum.inr r)))
        have hEval :
            (((A.map (Rat.castHom ℝ)).mulVec x)
              ((Fintype.equivFin ρ) (Sum.inl (Sum.inr r))) : ℝ) = x r := by
          calc
            (((A.map (Rat.castHom ℝ)).mulVec x)
                ((Fintype.equivFin ρ) (Sum.inl (Sum.inr r))) : ℝ) =
                ∑ j, (((if j = r then (1 : ℚ) else 0 : ℚ) : ℝ) * x j) := by
                  simp [A, oddSetPresentationMatrix, Matrix.reindex_apply, Matrix.mulVec,
                    dotProduct]
            _ = ∑ j, if j = r then x j else 0 := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  by_cases h : j = r <;> simp [h]
            _ = x r := by
                  simp
        have hRhs :
            (fun i ↦ (b i : ℝ)) ((Fintype.equivFin ρ) (Sum.inl (Sum.inr r))) = 1 := by
          simp [b, oddSetPresentationRhs]
        rw [hEval, hRhs] at hr
        exact hr
    · rw [Set.mem_iInter]
      intro S
      have hS := hx ((Fintype.equivFin ρ) (Sum.inr S))
      have hEval :
          (((A.map (Rat.castHom ℝ)).mulVec x) ((Fintype.equivFin ρ) (Sum.inr S)) : ℝ) =
            ∑ j, if j ∈ S.1 then x j else -x j := by
        calc
          (((A.map (Rat.castHom ℝ)).mulVec x) ((Fintype.equivFin ρ) (Sum.inr S)) : ℝ) =
              ∑ j, (((if j ∈ S.1 then (1 : ℚ) else -1 : ℚ) : ℝ) * x j) := by
                simp [A, oddSetPresentationMatrix, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
          _ = ∑ j, if j ∈ S.1 then x j else -x j := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                by_cases h : j ∈ S.1 <;> simp [h]
      have htarget :
          (∑ j, if j ∈ S.1 then x j else -x j) ≤ (S.1.card : ℝ) - 1 := by
        have hRhs :
            (fun i ↦ (b i : ℝ)) ((Fintype.equivFin ρ) (Sum.inr S)) = (S.1.card : ℝ) - 1 := by
          simp [b, oddSetPresentationRhs]
        rw [hEval, hRhs] at hS
        exact hS
      have hsum :
          (∑ j, if j ∈ S.1 then x j else -x j) =
            S.1.sum x - (Finset.univ \ S.1).sum x := by
        simp [Finset.sum_ite, Finset.sdiff_eq_filter, sub_eq_add_neg]
      change odd_set_inequality S.1 x
      unfold odd_set_inequality
      rw [← hsum]
      exact htarget

/-- Every even `0/1` vector is an integer vector. -/
private lemma mem_integerVectors_of_even_zero_one_vectors {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ even_zero_one_vectors n) :
    x ∈ ℤ^n := by
  rw [mem_integerVectors_iff_forall]
  intro i
  rcases hx.1 i with h0 | h1
  · exact ⟨0, by norm_num [h0]⟩
  · exact ⟨1, by norm_num [h1]⟩

/-- An integer point of the odd-set polyhedron is one of the even
`0,1` vertices. -/
private lemma mem_even_zero_one_vectors_of_mem_odd_set_polyhedron_of_integer {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ odd_set_polyhedron n) (hxZ : x ∈ ℤ^n) :
    x ∈ even_zero_one_vectors n := by
  rcases (mem_integerVectors_iff.mp hxZ) with ⟨z, rfl⟩
  have hz01 : is_zero_one_vector (Int.cast ∘ z) := by
    intro i
    have hz0real : (0 : ℝ) ≤ (z i : ℝ) := by
      simpa using hx.1.1 i
    have hz1real : (z i : ℝ) ≤ 1 := by
      simpa using hx.1.2 i
    have hz0 : 0 ≤ z i := by
      exact_mod_cast hz0real
    have hz1 : z i ≤ 1 := by
      exact_mod_cast hz1real
    interval_cases h : z i <;> simp [h]
  refine ⟨hz01, ?_⟩
  by_contra hOdd
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (Int.cast (z i) : ℝ) = 1
  have hSodd : Odd S.card := by
    simpa [S, one_coordinate_count] using Nat.not_even_iff_odd.mp hOdd
  have hineq : odd_set_inequality S (Int.cast ∘ z) := by
    exact (Set.mem_iInter.mp hx.2) ⟨S, hSodd⟩
  have hsumS : S.sum (Int.cast ∘ z) = (S.card : ℝ) := by
    calc
      S.sum (Int.cast ∘ z) =
          (((S.filter fun i ↦ (Int.cast (z i) : ℝ) = 1).card : ℕ) : ℝ) := by
            simpa using sum_eq_card_filter_of_zero_one (Int.cast ∘ z) S hz01
      _ = (S.card : ℝ) := by
            have hSfilter : S.filter (fun i ↦ (Int.cast (z i) : ℝ) = 1) = S := by
              ext i
              simp [S]
            rw [hSfilter]
  have hsumSc : ((Finset.univ \ S).sum (Int.cast ∘ z) : ℝ) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rcases hz01 i with h0 | h1
    · exact_mod_cast h0
    · exfalso
      exact (Finset.mem_sdiff.mp hi).2 (by simpa [S] using h1)
  unfold odd_set_inequality at hineq
  rw [hsumS, hsumSc] at hineq
  linarith

/-- The integer points of the odd-set polyhedron are exactly the even binary vectors. -/
theorem integerHull_points_odd_set_polyhedron (n : ℕ) :
    IntegerHull.points (odd_set_polyhedron n) = even_zero_one_vectors n := by
  ext x
  rw [IntegerHull.mem_points_iff]
  exact ⟨fun hx ↦ mem_even_zero_one_vectors_of_mem_odd_set_polyhedron_of_integer hx.1 hx.2,
    fun hx ↦ ⟨even_zero_one_vectors_subset_odd_set_polyhedron n hx,
      mem_integerVectors_of_even_zero_one_vectors hx⟩⟩

/-- The even-parity optimizer is binary and has an even number of one coordinates. -/
lemma evenParityOptimizer_mem_even_zero_one_vectors (n : ℕ) (c : Fin n → ℝ) (j : Fin n) :
    evenParityOptimizer c j ∈ even_zero_one_vectors n := by
  have hCube : evenParityOptimizer c j ∈ zero_one_cube n :=
    evenParityOptimizer_mem_zero_one_cube c j
  have hSupport :
      Finset.univ.filter (fun i : Fin n ↦ evenParityOptimizer c j i = 1) =
        evenParitySupport c j :=
    evenParityOptimizer_one_coordinates c j
  refine ⟨?_, ?_⟩
  · intro i
    exact (mem_zero_one_cube_iff.mp hCube) i
  · have hEven : Even (evenParitySupport c j).card :=
      evenParitySupport_even_card c j
    simpa [one_coordinate_count, hSupport] using hEven

/-- For a point `x` in the odd-set polyhedron and a coordinate `j` minimizing
`|c i|`, the linear objective with coefficients `c` at `x` is at most
its value at `evenParityOptimizer (-c) j`. -/
lemma dotProduct_le_evenParityOptimizer_of_mem_odd_set_polyhedron {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ odd_set_polyhedron n)
    (c : Fin n → ℝ) (j : Fin n) (hj : ∀ i, |c j| ≤ |c i|) :
    c ⬝ᵥ x ≤ c ⬝ᵥ evenParityOptimizer (-c) j := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < c i
  let xopt := evenParityOptimizer (-c) j
  have hOptValue :
      c ⬝ᵥ xopt = if Even P.card then P.sum c else P.sum c - |c j| := by
    simpa [P, xopt] using evenParityOptimizer_neg_value c j
  have hDecomp :
      c ⬝ᵥ x = P.sum (fun i ↦ c i * x i) + (Finset.univ \ P).sum (fun i ↦ c i * x i) := by
    unfold dotProduct
    rw [← Finset.sum_sdiff (Finset.subset_univ P)]
    ring
  by_cases hEvenP : Even P.card
  · have hPos :
        P.sum (fun i ↦ c i * x i) ≤ P.sum c := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hci : 0 < c i := (Finset.mem_filter.mp hi).2
      have hxi0 : 0 ≤ x i := hx.1.1 i
      have hxi1 : x i ≤ 1 := hx.1.2 i
      nlinarith
    have hNonpos :
        (Finset.univ \ P).sum (fun i ↦ c i * x i) ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro i hi
      have hci : c i ≤ 0 := by
        exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hi).2 (by simp [P, hlt])
      have hxi0 : 0 ≤ x i := hx.1.1 i
      nlinarith
    have hBound : c ⬝ᵥ x ≤ P.sum c := by
      linarith
    calc
      c ⬝ᵥ x ≤ P.sum c := hBound
      _ = c ⬝ᵥ xopt := by simpa [hEvenP] using hOptValue.symm
  · have hOddP : Odd P.card := Nat.not_even_iff_odd.mp hEvenP
    have hOddRow : odd_set_inequality P x := by
      exact (Set.mem_iInter.mp hx.2) ⟨P, hOddP⟩
    have hScaled :
        |c j| * (P.sum x - (Finset.univ \ P).sum x) ≤ |c j| * ((P.card : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_left hOddRow (abs_nonneg _)
    have hPosDecomp :
        P.sum (fun i ↦ c i * x i) =
          |c j| * P.sum x + P.sum (fun i ↦ (c i - |c j|) * x i) := by
      calc
        P.sum (fun i ↦ c i * x i) =
            P.sum (fun i ↦ |c j| * x i + (c i - |c j|) * x i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
        _ = P.sum (fun i ↦ |c j| * x i) + P.sum (fun i ↦ (c i - |c j|) * x i) := by
              rw [Finset.sum_add_distrib]
        _ = |c j| * P.sum x + P.sum (fun i ↦ (c i - |c j|) * x i) := by
              rw [Finset.mul_sum]
    have hNegDecomp :
        (Finset.univ \ P).sum (fun i ↦ c i * x i) =
          -|c j| * (Finset.univ \ P).sum x +
            (Finset.univ \ P).sum (fun i ↦ (c i + |c j|) * x i) := by
      calc
        (Finset.univ \ P).sum (fun i ↦ c i * x i) =
            (Finset.univ \ P).sum
              (fun i ↦ (-|c j|) * x i + (c i + |c j|) * x i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
        _ = (Finset.univ \ P).sum (fun i ↦ (-|c j|) * x i) +
              (Finset.univ \ P).sum (fun i ↦ (c i + |c j|) * x i) := by
                rw [Finset.sum_add_distrib]
        _ = -|c j| * (Finset.univ \ P).sum x +
              (Finset.univ \ P).sum (fun i ↦ (c i + |c j|) * x i) := by
                rw [Finset.mul_sum]
    have hPosResid :
        P.sum (fun i ↦ (c i - |c j|) * x i) ≤ P.sum (fun i ↦ c i - |c j|) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hci : 0 < c i := (Finset.mem_filter.mp hi).2
      have hcoef : 0 ≤ c i - |c j| := by
        have hji : |c j| ≤ c i := by
          simpa [abs_of_pos hci] using hj i
        linarith
      have hxi0 : 0 ≤ x i := hx.1.1 i
      have hxi1 : x i ≤ 1 := hx.1.2 i
      nlinarith
    have hNegResid :
        (Finset.univ \ P).sum (fun i ↦ (c i + |c j|) * x i) ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro i hi
      have hci : c i ≤ 0 := by
        exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hi).2 (by simp [P, hlt])
      have hcoef : c i + |c j| ≤ 0 := by
        have habs : |c i| = -c i := abs_of_nonpos hci
        have hji : |c j| ≤ -c i := by simpa [habs] using hj i
        linarith
      have hxi0 : 0 ≤ x i := hx.1.1 i
      nlinarith
    have hBound : c ⬝ᵥ x ≤ P.sum c - |c j| := by
      calc
        c ⬝ᵥ x =
            |c j| * (P.sum x - (Finset.univ \ P).sum x) +
              P.sum (fun i ↦ (c i - |c j|) * x i) +
              (Finset.univ \ P).sum (fun i ↦ (c i + |c j|) * x i) := by
                rw [hDecomp, hPosDecomp, hNegDecomp]
                ring
        _ ≤ |c j| * ((P.card : ℝ) - 1) + P.sum (fun i ↦ c i - |c j|) := by
              linarith
        _ = P.sum c - |c j| := by
              rw [Finset.sum_sub_distrib, Finset.sum_const]
              simp [nsmul_eq_mul]
              ring
    calc
      c ⬝ᵥ x ≤ P.sum c - |c j| := hBound
      _ = c ⬝ᵥ xopt := by simpa [hEvenP] using hOptValue.symm

/-- Selecting all positive-cost coordinates and toggling a minimum-absolute-cost coordinate
`j` when that support has odd cardinality yields an even binary vector maximizing the objective
with coefficients `c`. This vector is `evenParityOptimizer (-c) j`. -/
theorem evenParityOptimizer_max_spec
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) (hj : ∀ i, |c j| ≤ |c i|) :
    evenParityOptimizer (-c) j ∈ even_zero_one_vectors n ∧
      ∀ x ∈ even_zero_one_vectors n,
        c ⬝ᵥ x ≤ c ⬝ᵥ evenParityOptimizer (-c) j := by
  refine ⟨evenParityOptimizer_mem_even_zero_one_vectors n (-c) j, ?_⟩
  intro x hx
  exact dotProduct_le_evenParityOptimizer_of_mem_odd_set_polyhedron
    (even_zero_one_vectors_subset_odd_set_polyhedron n hx) c j hj

/-- Zero odd-set weights and the positive part of `c` as upper-bound weights give feasible
dual weights with objective equal to the sum of the positive coefficients. -/
private lemma exists_odd_set_dual_at_positive_sum
    {n : ℕ} (c : Fin n → ℝ) :
    ∃ y : odd_subset n → ℝ,
      ∃ z : Fin n → ℝ,
        odd_set_dual_feasible c y z ∧
          odd_set_dual_objective y z =
            (Finset.univ.filter fun i : Fin n ↦ 0 < c i).sum c := by
  classical
  let y : odd_subset n → ℝ := fun _ ↦ 0
  let z : Fin n → ℝ := fun i ↦ if 0 < c i then c i else 0
  refine ⟨y, z, ?_, ?_⟩
  · -- The zero `y`-vector and positive-part `z`-vector satisfy the dual inequalities directly.
    constructor
    · intro S
      simp [y]
    constructor
    · intro i
      by_cases hci : 0 < c i
      · simp [z, hci, le_of_lt hci]
      · simp [z, hci]
    · intro i
      by_cases hci : 0 < c i
      · simp [y, z, hci]
      · have hci' : c i ≤ 0 := le_of_not_gt hci
        simp [y, z, hci, hci']
  · -- The objective is exactly the sum of the positive coordinates of `c`.
    unfold odd_set_dual_objective
    simp [y, z, Finset.sum_filter]

/-- If the positive support has odd cardinality and `j` minimizes `|c i|`, weighting that
odd-set row by `|c j|` and assigning the remaining positive slack to `z` gives feasible dual
weights with value equal to the positive sum minus `|c j|`. -/
private lemma exists_odd_set_dual_at_positive_sum_sub_abs
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n)
    (hj : ∀ i, |c j| ≤ |c i|)
    (hOddP : Odd ((Finset.univ.filter fun i : Fin n ↦ 0 < c i).card)) :
    ∃ y : odd_subset n → ℝ,
      ∃ z : Fin n → ℝ,
        odd_set_dual_feasible c y z ∧
          odd_set_dual_objective y z =
            (Finset.univ.filter fun i : Fin n ↦ 0 < c i).sum c - |c j| := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < c i
  have hPodd : Odd P.card := by
    simpa [P] using hOddP
  let S0 : odd_subset n := ⟨P, hPodd⟩
  let y : odd_subset n → ℝ := fun S ↦ if S = S0 then |c j| else 0
  let z : Fin n → ℝ := fun i ↦ if i ∈ P then c i - |c j| else 0
  refine ⟨y, z, ?_, ?_⟩
  · -- The single active odd-set row handles the parity correction, and `z` absorbs the rest.
    constructor
    · intro S
      by_cases hS : S = S0
      · simp [y, hS]
      · simp [y, hS]
    constructor
    · intro i
      by_cases hi : i ∈ P
      · have hci : 0 < c i := (Finset.mem_filter.mp hi).2
        have hji : |c j| ≤ c i := by
          calc
            |c j| ≤ |c i| := hj i
            _ = c i := abs_of_pos hci
        have hz : 0 ≤ c i - |c j| := by
          linarith
        simp [z, hi, hz]
      · simp [z, hi]
    · intro i
      by_cases hi : i ∈ P
      · -- On the positive support, the active odd-set row contributes `|c j|`.
        have hrow :
            (∑ S : odd_subset n, (if i ∈ S.1 then (1 : ℝ) else -1) * y S) = |c j| := by
          rw [Finset.sum_eq_single_of_mem S0 (Finset.mem_univ S0)]
          · simp [y, S0, hi]
          · intro S _ hne
            simp [y, hne]
        rw [hrow]
        simp [z, hi]
      · -- Outside the positive support, the active odd-set row contributes `-|c j|`.
        have hci_nonpos : c i ≤ 0 := by
          exact not_lt.mp fun hci ↦ hi (by simpa [P] using hci)
        have hji : |c j| ≤ -c i := by
          calc
            |c j| ≤ |c i| := hj i
            _ = -c i := abs_of_nonpos hci_nonpos
        have hci : c i ≤ -|c j| := by
          linarith
        have hrow :
            (∑ S : odd_subset n, (if i ∈ S.1 then (1 : ℝ) else -1) * y S) = -|c j| := by
          rw [Finset.sum_eq_single_of_mem S0 (Finset.mem_univ S0)]
          · simp [y, S0, hi]
          · intro S _ hne
            simp [y, hne]
        rw [hrow]
        simpa [z, hi] using hci
  · -- Evaluate the unique active odd-set term and the positive-support `z`-sum separately.
    unfold odd_set_dual_objective
    have hySum :
        (∑ S : odd_subset n, ((S.1.card : ℝ) - 1) * y S) =
          ((P.card : ℝ) - 1) * |c j| := by
      rw [Finset.sum_eq_single_of_mem S0 (Finset.mem_univ S0)]
      · simp [y, S0]
      · intro S _ hne
        simp [y, hne]
    have hzSum :
        (∑ i, z i) = P.sum c - (P.card : ℝ) * |c j| := by
      have hzFilter : (∑ i, z i) = Finset.sum P (fun i ↦ c i - |c j|) := by
        simp [z]
      calc
        (∑ i, z i) = Finset.sum P (fun i ↦ c i - |c j|) := hzFilter
        _ = P.sum c - Finset.sum P (fun _ : Fin n ↦ |c j|) := by
          rw [Finset.sum_sub_distrib]
        _ = P.sum c - (P.card : ℝ) * |c j| := by
          simp
    calc
      (∑ S : odd_subset n, ((S.1.card : ℝ) - 1) * y S) + ∑ i, z i =
          P.sum c - |c j| := by
        rw [hySum, hzSum]
        ring
      _ = (Finset.univ.filter fun i : Fin n ↦ 0 < c i).sum c - |c j| := by
        simp [P]

/-- If `j` minimizes `|c i|`, the odd-set linear description has feasible dual weights
whose objective equals the value of `c` at `evenParityOptimizer (-c) j`. -/
theorem exists_odd_set_dual_certificate
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) (hj : ∀ i, |c j| ≤ |c i|) :
    ∃ y : odd_subset n → ℝ,
      ∃ z : Fin n → ℝ,
        odd_set_dual_feasible c y z ∧
          odd_set_dual_objective y z =
            c ⬝ᵥ evenParityOptimizer (-c) j := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < c i
  have hValue :
      c ⬝ᵥ evenParityOptimizer (-c) j =
        if Even P.card then P.sum c else P.sum c - |c j| := by
    simpa [P] using evenParityOptimizer_neg_value c j
  by_cases hEvenP : Even P.card
  · -- In the even branch, the positive-part `z`-vector already attains the optimizer value.
    rcases exists_odd_set_dual_at_positive_sum c with ⟨y, z, hFeas, hObj⟩
    refine ⟨y, z, hFeas, ?_⟩
    calc
      odd_set_dual_objective y z = P.sum c := by
        simpa [P] using hObj
      _ = c ⬝ᵥ evenParityOptimizer (-c) j := by
        simpa [hEvenP] using hValue.symm
  · -- In the odd branch, activate the unique odd-set row indexed by the positive support.
    have hOddP : Odd P.card := Nat.not_even_iff_odd.mp hEvenP
    have hOddP' : Odd ((Finset.univ.filter fun i : Fin n ↦ 0 < c i).card) := by
      simpa [P] using hOddP
    rcases exists_odd_set_dual_at_positive_sum_sub_abs c j hj hOddP' with ⟨y, z, hFeas, hObj⟩
    refine ⟨y, z, hFeas, ?_⟩
    calc
      odd_set_dual_objective y z = P.sum c - |c j| := by
        simpa [P] using hObj
      _ = c ⬝ᵥ evenParityOptimizer (-c) j := by
        simpa [hEvenP] using hValue.symm

/-- The odd-set polyhedron is the convex hull of its integer points. Strict separation from
that hull would give a linear objective exceeding its value at an even `0,1` maximizer. -/
lemma odd_set_polyhedron_is_integral (n : ℕ) :
    is_integral (odd_set_polyhedron n) := by
  rw [is_integral_iff]
  let Q := odd_set_polyhedron n ∩ ℤ^n
  change odd_set_polyhedron n = convexHull ℝ Q
  have hQFinite : Q.Finite := by
    refine (finite_zero_one_vectors n).subset ?_
    intro x hx
    exact (mem_even_zero_one_vectors_of_mem_odd_set_polyhedron_of_integer hx.1 hx.2).1
  refine Set.Subset.antisymm ?_
    (convexHull_min (fun _ hx ↦ hx.1) (convex_odd_set_polyhedron n))
  cases n with
  | zero =>
      intro x hx
      have hxInt : x ∈ ℤ^0 := mem_integerVectors_iff_forall.mpr (fun i ↦ Fin.elim0 i)
      exact subset_convexHull ℝ Q ⟨hx, hxInt⟩
  | succ n =>
      classical
      intro x hx
      by_contra hxHull
      obtain ⟨f, r, hHull, hxSep⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ Q)
          (hQFinite.isClosed_convexHull ℝ) hxHull
      obtain ⟨c, hc⟩ := strongDual_eq_dotProduct_fin f
      obtain ⟨j, -, hj⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) (fun i ↦ |c i|)
          Finset.univ_nonempty
      let xopt := evenParityOptimizer (-c) j
      have hxoptEven : xopt ∈ even_zero_one_vectors (n + 1) :=
        evenParityOptimizer_mem_even_zero_one_vectors (n + 1) (-c) j
      have hxopt : xopt ∈ odd_set_polyhedron (n + 1) :=
        even_zero_one_vectors_subset_odd_set_polyhedron (n + 1) hxoptEven
      have hxoptInt : xopt ∈ ℤ^(n + 1) :=
        mem_integerVectors_of_even_zero_one_vectors hxoptEven
      have hxoptHull : xopt ∈ convexHull ℝ Q := subset_convexHull ℝ Q ⟨hxopt, hxoptInt⟩
      have hSep : f xopt < f x := (hHull xopt hxoptHull).trans hxSep
      rw [hc xopt, hc x] at hSep
      exact hSep.not_ge
        (dotProduct_le_evenParityOptimizer_of_mem_odd_set_polyhedron hx c j
          (fun i ↦ hj i (Finset.mem_univ i)))

/-- The convex hull of the binary vectors with even support cardinality is the unit box intersected
with the inequalities indexed by odd-cardinality supports. -/
theorem convexHull_even_zero_one_vectors_eq_odd_set_polyhedron (n : ℕ) :
    convexHull ℝ (even_zero_one_vectors n) = odd_set_polyhedron n := by
  have hIntegral := (is_integral_iff (P := odd_set_polyhedron n)).mp
    (odd_set_polyhedron_is_integral n)
  change odd_set_polyhedron n = convexHull ℝ (IntegerHull.points (odd_set_polyhedron n)) at hIntegral
  rw [integerHull_points_odd_set_polyhedron] at hIntegral
  exact hIntegral.symm

end ReasLib.Optimization.IntegerProgramming
