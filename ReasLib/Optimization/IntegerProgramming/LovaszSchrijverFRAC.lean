/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver
public import ReasLib.Optimization.IntegerProgramming.StableSetCycleBounds
public import ReasLib.Optimization.IntegerProgramming.StableSetPolytope
public import ReasLib.Optimization.IntegerProgramming.StableSetRelaxations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász–Schrijver relaxations of fractional stable sets

The linear and semidefinite relaxations of the fractional stable set polytope
have matrix descriptions indexed by the vertices and one homogenizing index.
The column constraints are the scaled box and edge inequalities. For graphs
indexed by finite ordinals these descriptions agree with the general
Lovász–Schrijver operators after reindexing.

The linear relaxation satisfies odd-cycle inequalities. The semidefinite
relaxation also satisfies odd-antihole inequalities.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

open scoped BigOperators LovaszSchrijverNotation Matrix

@[expose] public section

variable {V : Type}
variable (G : SimpleGraph V)

/-- The Lovász-Schrijver relaxation `N(FRAC(G))` consists of the vectors `x : V → ℝ` for which
there exists a symmetric matrix `Y` indexed by `Option V` with `Y none none = 1`,
`Y e₀ = diag(Y)`, and whose `v`-columns `Y e_v` together with the difference columns
`Y (e₀ - e_v)` all lie in the homogenized cone over `FRAC(G)`. The entries `Y (some v) none` give
the coordinates of `x`. -/
def lovasz_schrijver_n_frac_relaxation : Set (V → ℝ) :=
  {x | ∃ Y : Matrix (Option V) (Option V) ℝ,
      Y.IsSymm ∧
      Y none none = 1 ∧
      (∀ i : Option V, Y i none = Y i i) ∧
      (∀ v : V, (fun i : Option V ↦ Y i (some v)) ∈ fractional_stable_set_cone G) ∧
      (∀ v : V, (fun i : Option V ↦ Y i none - Y i (some v)) ∈ fractional_stable_set_cone G) ∧
      ∀ v : V, x v = Y (some v) none}

/-- Membership in `lovasz_schrijver_n_frac_relaxation G` is exactly the existence of a symmetric
matrix witness with the diagonal/first-column relation and the cone constraints defining
`N(FRAC(G))`. -/
theorem mem_lovasz_schrijver_n_frac_relaxation_iff
    (x : V → ℝ) :
    x ∈ lovasz_schrijver_n_frac_relaxation G ↔
      ∃ Y : Matrix (Option V) (Option V) ℝ,
        Y.IsSymm ∧
        Y none none = 1 ∧
        (∀ i : Option V, Y i none = Y i i) ∧
        (∀ v : V, (fun i : Option V ↦ Y i (some v)) ∈ fractional_stable_set_cone G) ∧
        (∀ v : V, (fun i : Option V ↦ Y i none - Y i (some v)) ∈ fractional_stable_set_cone G) ∧
        ∀ v : V, x v = Y (some v) none :=
  Iff.rfl

/-- A point lies in the homogenized cone over `FRAC(G)` on `Fin n` exactly when its first coordinate
is nonnegative and its remaining coordinates satisfy the scaled box and edge inequalities. -/
theorem mem_homogenized_cone_frac_iff
    {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin (n + 1) → ℝ) :
    y ∈ homogenized_cone (FRAC(G)) ↔
      0 ≤ y 0 ∧
        (∀ v : Fin n, 0 ≤ y v.succ ∧ y v.succ ≤ y 0) ∧
          ∀ {u v : Fin n}, G.Adj u v → y u.succ + y v.succ ≤ y 0 := by
  constructor
  · intro hy
    rw [mem_homogenized_cone_iff] at hy
    rcases hy with ⟨t, ht, x, hxHull, rfl⟩
    have hx : x ∈ FRAC(G) := by
      rwa [convexHull_eq_self.2 (convex_fractional_stable_set_polytope G)] at hxHull
    rw [mem_fractional_stable_set_polytope_iff] at hx
    rcases hx with ⟨hxBox, hxEdge⟩
    refine ⟨?_, ?_, ?_⟩
    · -- The leading coordinate is precisely the nonnegative cone scale.
      simpa [homogenized_point] using ht
    · intro v
      constructor
      · simpa [homogenized_point] using mul_nonneg ht (hxBox v).1
      · simpa [homogenized_point] using mul_le_mul_of_nonneg_left (hxBox v).2 ht
    · intro u v huv
      -- Scale the edge inequality by the nonnegative cone coefficient.
      simpa [homogenized_point, mul_add, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (hxEdge huv) ht
  · rintro ⟨hyZero, hyBox, hyEdge⟩
    by_cases hzero : y 0 = 0
    · -- At scale zero the box constraints force the whole vector to vanish.
      have hyTail (v : Fin n) : y v.succ = 0 := by
        have hv := hyBox v
        rw [hzero] at hv
        linarith
      have hyEq : y = 0 := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [hzero]
        · intro v
          simpa using hyTail v
      let x : Fin n → ℝ := 0
      have hx : x ∈ FRAC(G) := by
        rw [mem_fractional_stable_set_polytope_iff]
        refine ⟨?_, ?_⟩
        · intro v
          simp [x]
        · intro u v huv
          simp [x]
      rw [mem_homogenized_cone_iff]
      refine ⟨0, le_rfl, x, subset_convexHull ℝ _ hx, ?_⟩
      simp [hyEq]
    · -- At positive scale, divide the tail coordinates by the leading coordinate.
      have hyPos : 0 < y 0 := lt_of_le_of_ne hyZero (Ne.symm hzero)
      let x : Fin n → ℝ := fun v ↦ y v.succ / y 0
      have hx : x ∈ FRAC(G) := by
        rw [mem_fractional_stable_set_polytope_iff]
        refine ⟨?_, ?_⟩
        · intro v
          constructor
          · exact div_nonneg (hyBox v).1 hyZero
          · exact (div_le_one hyPos).2 (hyBox v).2
        · intro u v huv
          rw [← add_div]
          exact (div_le_one hyPos).2 (hyEdge huv)
      rw [mem_homogenized_cone_iff]
      refine ⟨y 0, hyZero, x, subset_convexHull ℝ _ hx, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [homogenized_point]
      · intro v
        simp only [Pi.smul_apply, smul_eq_mul, homogenized_point, Fin.cons_succ, x]
        field_simp

section FractionalStableSetMatrix

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- A point of the homogenized fractional stable-set cone satisfies the scaled box
and edge inequalities of `FRAC(G)`. -/
private lemma homogenizedConeFractionalStableSetData
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone (FRAC(G))) :
    0 ≤ y 0 ∧
      (∀ v : Fin n, 0 ≤ y v.succ ∧ y v.succ ≤ y 0) ∧
      ∀ ⦃u v : Fin n⦄, G.Adj u v → y u.succ + y v.succ ≤ y 0 :=
  (mem_homogenized_cone_frac_iff G y).mp hy

namespace IsLovaszSchrijverMatrix

/-- In a Lovász–Schrijver matrix for `FRAC(G)`, the scaled edge inequality and diagonal
identity force the entry for each edge of `G` to vanish. -/
theorem edge_entry_eq_zero_of_frac
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : IsLovaszSchrijverMatrix (FRAC(G)) Y)
    {i j : Fin n} (hij : G.Adj i j) :
    Y i.succ j.succ = 0 := by
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hSymm, -, hcols, hdiag⟩
  -- Read the `j`th lifted column as a homogenized `FRAC(G)` point.
  have hcolData :
      0 ≤ Y 0 j.succ ∧
        (∀ v : Fin n, 0 ≤ Y v.succ j.succ ∧ Y v.succ j.succ ≤ Y 0 j.succ) ∧
        ∀ ⦃u v : Fin n⦄, G.Adj u v → Y u.succ j.succ + Y v.succ j.succ ≤ Y 0 j.succ := by
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      homogenizedConeFractionalStableSetData (G := G) (hcols j).1
  have hij_nonneg : 0 ≤ Y i.succ j.succ := (hcolData.2.1 i).1
  have hsymm_entry : Y j.succ 0 = Y 0 j.succ := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm 0) j.succ
  have hjdiag : Y j.succ j.succ = Y 0 j.succ := by
    calc
      Y j.succ j.succ = Y j.succ 0 := hdiag j
      _ = Y 0 j.succ := hsymm_entry
  have hij_nonpos : Y i.succ j.succ ≤ 0 := by
    -- The edge inequality on the `j`th column collapses against the diagonal identity.
    have hedge : Y i.succ j.succ + Y j.succ j.succ ≤ Y 0 j.succ := hcolData.2.2 hij
    rw [hjdiag] at hedge
    linarith
  linarith

end IsLovaszSchrijverMatrix

end FractionalStableSetMatrix

/-- Reindexing along `finSuccEquiv` identifies the `Option`-indexed fractional stable-set cone with
the homogenized cone over `FRAC(G)` on `Fin n`. -/
theorem mem_frac_cone_iff_reindex
    {n : ℕ} (G : SimpleGraph (Fin n)) (z : Option (Fin n) → ℝ) :
    z ∈ fractional_stable_set_cone G ↔
      (fun i : Fin (n + 1) ↦ z (finSuccEquiv n i)) ∈ homogenized_cone (FRAC(G)) := by
  -- Both sides reduce to the same scaled box-and-edge inequalities.
  rw [mem_fractional_stable_set_cone_iff,
    mem_homogenized_cone_frac_iff]
  simp

/-- For graphs on `Fin n`, the `Option`-indexed Lovász–Schrijver relaxation agrees with `N(FRAC(G))`. -/
theorem lovasz_schrijver_n_frac_relaxation_eq_lovasz_schrijver_N
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    lovasz_schrijver_n_frac_relaxation G = N(FRAC(G)) := by
  classical
  ext x
  rw [mem_lovasz_schrijver_n_frac_relaxation_iff, mem_lovasz_schrijver_N_iff]
  constructor
  · rintro ⟨Y, hSymm, hTop, hDiag, hColumn, hResidual, hx⟩
    let Y' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.reindex (finSuccEquiv n).symm (finSuccEquiv n).symm Y
    have hFirst : Matrix.mulVec Y' (Pi.single 0 1) = homogenized_point x := by
      -- The reindexed first column is exactly `(1, x)`.
      ext i
      refine Fin.cases ?_ ?_ i
      · simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using hTop
      · intro v
        simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using (hx v).symm
    have hxFrac : x ∈ FRAC(G) := by
      rw [mem_fractional_stable_set_polytope_iff]
      refine ⟨?_, ?_⟩
      · intro v
        have hCol := (mem_fractional_stable_set_cone_iff G
          (fun i ↦ Y i (some v))).1 (hColumn v)
        have hRes := (mem_fractional_stable_set_cone_iff G
          (fun i ↦ Y i none - Y i (some v))).1 (hResidual v)
        have hEntrySymm : Y none (some v) = Y (some v) none := by
          simpa [Matrix.transpose_apply] using
            congr_fun (congr_fun hSymm (some v)) none
        constructor
        · rw [hx v]
          exact (hCol.2.1 v).1.trans_eq (hDiag (some v)).symm
        · rw [hx v]
          have hTopResidual := hRes.1
          rw [hTop, hEntrySymm] at hTopResidual
          linarith
      · intro u v huv
        have hCol := (mem_fractional_stable_set_cone_iff G
          (fun i ↦ Y i (some u))).1 (hColumn u)
        have hRes := (mem_fractional_stable_set_cone_iff G
          (fun i ↦ Y i none - Y i (some u))).1 (hResidual u)
        have hCrossNonneg : 0 ≤ Y (some v) (some u) := (hCol.2.1 v).1
        have hCrossNonpos : Y (some v) (some u) ≤ 0 := by
          have hEdge := hCol.2.2 huv
          have hEntrySymm : Y none (some u) = Y (some u) none := by
            simpa [Matrix.transpose_apply] using
              congr_fun (congr_fun hSymm (some u)) none
          rw [← hDiag (some u), hEntrySymm] at hEdge
          linarith
        have hCross : Y (some v) (some u) = 0 := le_antisymm hCrossNonpos hCrossNonneg
        have hResidualBound := (hRes.2.1 v).2
        have hEntrySymm : Y none (some u) = Y (some u) none := by
          simpa [Matrix.transpose_apply] using
            congr_fun (congr_fun hSymm (some u)) none
        rw [hCross, hTop, hEntrySymm, ← hx u, ← hx v] at hResidualBound
        linarith
    refine ⟨Y', ?_, hFirst⟩
    rw [isLovaszSchrijverMatrix_iff]
    refine ⟨hSymm.reindex _, ?_, ?_, ?_⟩
    · -- The normalized first column belongs to the canonical cone.
      rw [hFirst]
      exact homogenized_point_mem_homogenized_cone _ (subset_convexHull ℝ _ hxFrac)
    · intro v
      constructor
      · rw [Matrix.mulVec_single_one]
        simpa [Y', Matrix.col_apply'] using
          (mem_frac_cone_iff_reindex G
            (fun i ↦ Y i (some v))).1 (hColumn v)
      · rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        simpa [Y', Matrix.col_apply', Pi.sub_def] using
          (mem_frac_cone_iff_reindex G
            (fun i ↦ Y i none - Y i (some v))).1 (hResidual v)
    · intro v
      simpa [Y'] using (hDiag (some v)).symm
  · rintro ⟨Y, hY, hFirst⟩
    rw [isLovaszSchrijverMatrix_iff] at hY
    rcases hY with ⟨hSymm, -, hColumns, hDiag⟩
    let Y' : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
      Matrix.reindex (finSuccEquiv n) (finSuccEquiv n) Y
    refine ⟨Y', Matrix.IsSymm.reindex hSymm _, ?_, ?_, ?_, ?_, ?_⟩
    · -- The first canonical column fixes the top-left entry at one.
      simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using
        congrArg (fun z ↦ z 0) hFirst
    · intro i
      rcases i with _ | v
      · rfl
      · simpa [Y'] using (hDiag v).symm
    · intro v
      apply (mem_frac_cone_iff_reindex G _).2
      simpa [Y', Matrix.mulVec_single_one, Matrix.col_apply'] using (hColumns v).1
    · intro v
      apply (mem_frac_cone_iff_reindex G _).2
      have hResidual := (hColumns v).2
      rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hResidual
      simpa [Y', Matrix.col_apply', Pi.sub_def] using hResidual
    · intro v
      simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using
        (congrArg (fun z ↦ z v.succ) hFirst).symm

/-- For graphs on `Fin n`, membership in the `Option`-indexed Lovász–Schrijver relaxation is
equivalent to membership in `N(FRAC(G))`. -/
theorem mem_lovasz_schrijver_n_frac_relaxation_iff_mem_lovasz_schrijver_N
    {n : ℕ} (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} :
    x ∈ lovasz_schrijver_n_frac_relaxation G ↔ x ∈ N(FRAC(G)) := by
  rw [lovasz_schrijver_n_frac_relaxation_eq_lovasz_schrijver_N G]

/-- An odd initial segment splits into its first term and consecutive pairs. -/
private lemma sum_range_two_mul_add_one
    (q : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * q + 1), a i =
      a 0 + ∑ k ∈ Finset.range q, (a (2 * k + 1) + a (2 * k + 2)) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hlength : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by omega
      rw [hlength, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring

/-- An initial segment of length `2 * r + 3` splits into its first two terms, `r` consecutive
pairs, and its last term. -/
private lemma sum_range_two_mul_add_three
    (r : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * r + 3), a i =
      a 0 + a 1 +
        (∑ k ∈ Finset.range r, (a (2 * k + 2) + a (2 * k + 3))) +
          a (2 * r + 2) := by
  induction r with
  | zero => simp [Finset.sum_range_succ]
  | succ r ih =>
      have hlength : 2 * (r + 1) + 3 = (2 * r + 3) + 2 := by omega
      rw [hlength, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      simp only [Nat.mul_add, Nat.mul_one]
      ring

/-- A nonnegative cyclic sequence of length `2 * q + 1` whose adjacent sums are at most `t` has
sum at most `q * t` if its first entry is zero or `t`. -/
private lemma oddRangeSum_le_of_eq_zero_or_top
    (m q : ℕ) (hm : m = 2 * q + 1) (hq : 0 < q)
    (a : ℕ → ℝ) (t : ℝ)
    (haNonneg : ∀ k < m, 0 ≤ a k)
    (haAdjacent : ∀ k, k + 1 < m → a k + a (k + 1) ≤ t)
    (haWrap : a (m - 1) + a 0 ≤ t)
    (haEndpoint : a 0 = 0 ∨ a 0 = t) :
    ∑ k ∈ Finset.range m, a k ≤ (q : ℝ) * t := by
  rcases haEndpoint with haZero | haTop
  · -- When the first entry vanishes, pair all remaining entries consecutively.
    have hPairBound :
        ∑ k ∈ Finset.range q, (a (2 * k + 1) + a (2 * k + 2)) ≤
          ∑ _k ∈ Finset.range q, t := by
      refine Finset.sum_le_sum ?_
      intro k hk
      apply haAdjacent
      have hkLt : k < q := Finset.mem_range.mp hk
      omega
    have hPairBound' :
        ∑ k ∈ Finset.range q, (a (2 * k + 1) + a (2 * k + 2)) ≤
          (q : ℝ) * t := by
      simpa [nsmul_eq_mul] using hPairBound
    have hsplit := sum_range_two_mul_add_one q a
    rw [← hm] at hsplit
    rw [hsplit, haZero]
    simpa using hPairBound'
  · -- When the first entry is maximal, its two cyclic neighbors vanish; pair the interior.
    rcases q with _ | r
    · omega
    · have haOne : a 1 = 0 := by
        have honeLt : 1 < m := by omega
        have hbound := haAdjacent 0 honeLt
        have hnonneg := haNonneg 1 honeLt
        rw [haTop] at hbound
        linarith
      have haLast : a (2 * r + 2) = 0 := by
        have hlastIndex : m - 1 = 2 * r + 2 := by omega
        have hlastLt : m - 1 < m := by omega
        have hnonneg := haNonneg (m - 1) hlastLt
        rw [hlastIndex] at hnonneg
        rw [hlastIndex, haTop] at haWrap
        linarith
      have hPairBound :
          ∑ k ∈ Finset.range r, (a (2 * k + 2) + a (2 * k + 3)) ≤
            ∑ _k ∈ Finset.range r, t := by
        refine Finset.sum_le_sum ?_
        intro k hk
        apply haAdjacent
        have hkLt : k < r := Finset.mem_range.mp hk
        omega
      have hPairBound' :
          ∑ k ∈ Finset.range r, (a (2 * k + 2) + a (2 * k + 3)) ≤
            (r : ℝ) * t := by
        simpa [nsmul_eq_mul] using hPairBound
      have hsplit := sum_range_two_mul_add_three r a
      have hlength : m = 2 * r + 3 := by omega
      rw [← hlength] at hsplit
      rw [hsplit, haTop, haOne, haLast]
      calc
        t + 0 +
              (∑ k ∈ Finset.range r, (a (2 * k + 2) + a (2 * k + 3))) + 0
            ≤ t + (r : ℝ) * t := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * t := by
          push_cast
          ring

/-- Every cycle support has positive length. -/
private lemma cycleSupportLength_pos (C : CycleSupport V) :
    0 < C.length := by
  -- A cycle support has at least three labelled vertices.
  have hthree : 3 ≤ C.length := C.length_ge_three
  omega

/-- The index of the zeroth labelled vertex of a cycle support. -/
private def cycleSupportZeroIndex (C : CycleSupport V) : Fin C.length :=
  ⟨0, cycleSupportLength_pos C⟩

/-- A vector in the fractional stable-set cone satisfies the scaled odd-cycle inequality if its
zeroth cycle coordinate is zero or equals the homogenizing coordinate. -/
private lemma fractionalStableSetCone_cycleSum_le_of_zero_or_top
    (C : CycleSupport V) (hC : C.IsContainedIn G) (hodd : Odd C.length)
    (z : Option V → ℝ) (hz : z ∈ fractional_stable_set_cone G)
    (hzEndpoint :
      z (some (C.verts (cycleSupportZeroIndex C))) = 0 ∨
        z (some (C.verts (cycleSupportZeroIndex C))) = z none) :
    C.vertexFinset.sum (fun v ↦ z (some v)) ≤
      odd_cycle_inequality_rhs C * z none := by
  classical
  rw [mem_fractional_stable_set_cone_iff] at hz
  rcases hz with ⟨hzTop, hzBox, hzEdge⟩
  rcases hodd.exists_bit1 with ⟨q, hlength⟩
  have hq : 0 < q := by
    have hthree := C.length_ge_three
    omega
  let a : ℕ → ℝ := fun k ↦
    if hk : k < C.length then z (some (C.verts ⟨k, hk⟩)) else 0
  have haNonneg : ∀ k < C.length, 0 ≤ a k := by
    intro k hk
    simpa [a, hk] using (hzBox (C.verts ⟨k, hk⟩)).1
  have haAdjacent : ∀ k, k + 1 < C.length → a k + a (k + 1) ≤ z none := by
    intro k hkNext
    have hk : k < C.length := by omega
    let i : Fin C.length := ⟨k, hk⟩
    let j : Fin C.length := ⟨k + 1, hkNext⟩
    have hnext :
        ⟨(i.1 + 1) % C.length,
          Nat.mod_lt _ (cycleSupportLength_pos C)⟩ = j := by
      apply Fin.ext
      simp [i, j, Nat.mod_eq_of_lt hkNext]
    have hedge := hC i
    rw [hnext] at hedge
    simpa [a, hk, hkNext, i, j] using hzEdge hedge
  have haWrap : a (C.length - 1) + a 0 ≤ z none := by
    have hlast : C.length - 1 < C.length := by omega
    let i : Fin C.length := ⟨C.length - 1, hlast⟩
    have hnext :
        ⟨(i.1 + 1) % C.length,
          Nat.mod_lt _ (cycleSupportLength_pos C)⟩ = cycleSupportZeroIndex C := by
      apply Fin.ext
      have hsucc : C.length - 1 + 1 = C.length := by omega
      simp [i, cycleSupportZeroIndex, hsucc]
    have hedge := hC i
    rw [hnext] at hedge
    simpa [a, hlast, cycleSupportZeroIndex, cycleSupportLength_pos, i] using hzEdge hedge
  have haEndpoint : a 0 = 0 ∨ a 0 = z none := by
    simpa [a, cycleSupportZeroIndex, cycleSupportLength_pos] using hzEndpoint
  have hRange := oddRangeSum_le_of_eq_zero_or_top C.length q hlength hq a (z none)
    haNonneg haAdjacent haWrap haEndpoint
  have hFinSum :
      (∑ i : Fin C.length, z (some (C.verts i))) =
        ∑ k ∈ Finset.range C.length, a k := by
    rw [Finset.sum_fin_eq_sum_range]
  have hVertexSum :
      C.vertexFinset.sum (fun v ↦ z (some v)) =
        ∑ i : Fin C.length, z (some (C.verts i)) := by
    rw [CycleSupport.vertexFinset, CyclicSupport.vertexFinset, Finset.sum_map]
  have hRhs : odd_cycle_inequality_rhs C = (q : ℝ) := by
    rw [odd_cycle_inequality_rhs_eq]
    have hhalf : (C.length - 1) / 2 = q := by omega
    rw [hhalf]
  rw [hVertexSum, hFinSum, hRhs]
  exact hRange

section Validity

variable [Fintype V]

/-- If `C` is an odd cycle support contained in a graph on a finite vertex type, the odd-cycle
inequality `∑_{j ∈ V(C)} x_j ≤ (|C| - 1) / 2` is valid on the Lovász–Schrijver relaxation of
`FRAC(G)`. -/
theorem odd_cycle_inequality_valid_for_lovasz_schrijver_n_frac
    (C : CycleSupport V)
    (hC : C.IsContainedIn G)
    (hodd : Odd C.length) :
    is_valid_inequality
      (lovasz_schrijver_n_frac_relaxation G)
      (stableSetIndicator C.vertexFinset)
      (odd_cycle_inequality_rhs C) := by
  classical
  rw [is_valid_inequality_iff]
  intro x hx
  rw [mem_lovasz_schrijver_n_frac_relaxation_iff] at hx
  rcases hx with ⟨Y, hSymm, hTop, hDiag, hColumn, hResidual, hxFirst⟩
  let i₀ : Fin C.length := cycleSupportZeroIndex C
  let v₀ : V := C.verts i₀
  have hEntrySymm : Y none (some v₀) = Y (some v₀) none := by
    simpa [Matrix.transpose_apply] using
      congr_fun (congr_fun hSymm (some v₀)) none
  have hColumnEndpoint : Y (some v₀) (some v₀) = Y none (some v₀) := by
    calc
      Y (some v₀) (some v₀) = Y (some v₀) none := (hDiag (some v₀)).symm
      _ = Y none (some v₀) := hEntrySymm.symm
  have hColumnBound :
      C.vertexFinset.sum (fun v ↦ Y (some v) (some v₀)) ≤
        odd_cycle_inequality_rhs C * Y none (some v₀) := by
    -- The selected column has its selected cycle coordinate equal to its cone scale.
    apply fractionalStableSetCone_cycleSum_le_of_zero_or_top G C hC hodd
      (fun i ↦ Y i (some v₀)) (hColumn v₀)
    exact Or.inr hColumnEndpoint
  have hResidualEndpoint :
      Y (some v₀) none - Y (some v₀) (some v₀) = 0 := by
    rw [hDiag (some v₀)]
    ring
  have hResidualBound :
      C.vertexFinset.sum (fun v ↦ Y (some v) none - Y (some v) (some v₀)) ≤
        odd_cycle_inequality_rhs C * (Y none none - Y none (some v₀)) := by
    -- The residual column vanishes at the selected cycle coordinate.
    apply fractionalStableSetCone_cycleSum_le_of_zero_or_top G C hC hodd
      (fun i ↦ Y i none - Y i (some v₀)) (hResidual v₀)
    exact Or.inl hResidualEndpoint
  have hSumColumns :
      C.vertexFinset.sum (fun v ↦ Y (some v) (some v₀)) +
          C.vertexFinset.sum (fun v ↦ Y (some v) none - Y (some v) (some v₀)) =
        C.vertexFinset.sum x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [hxFirst v]
    ring
  -- Adding the column and residual estimates recovers the represented point.
  rw [stableSetIndicator_dotProduct]
  rw [← hSumColumns]
  calc
    C.vertexFinset.sum (fun v ↦ Y (some v) (some v₀)) +
          C.vertexFinset.sum (fun v ↦ Y (some v) none - Y (some v) (some v₀)) ≤
        odd_cycle_inequality_rhs C * Y none (some v₀) +
          odd_cycle_inequality_rhs C * (Y none none - Y none (some v₀)) :=
      add_le_add hColumnBound hResidualBound
    _ = odd_cycle_inequality_rhs C := by
      rw [hTop]
      ring

/-- For graphs on `Fin n`, each contained odd cycle support gives a valid odd-cycle inequality on
`N(FRAC(G))`. -/
theorem odd_cycle_inequality_valid_for_lovasz_schrijver_N_frac
    {n : ℕ} (G : SimpleGraph (Fin n))
    (C : CycleSupport (Fin n))
    (hC : C.IsContainedIn G)
    (hodd : Odd C.length) :
    is_valid_inequality
      (N(FRAC(G)))
      (stableSetIndicator C.vertexFinset)
      (odd_cycle_inequality_rhs C) := by
  simpa [lovasz_schrijver_n_frac_relaxation_eq_lovasz_schrijver_N G] using
    odd_cycle_inequality_valid_for_lovasz_schrijver_n_frac G C hC hodd

end Validity

namespace SimpleGraph

/-- The semidefinite Lovász–Schrijver relaxation of the fractional stable-set polytope consists
of the vectors represented by the normalized first column of a positive-semidefinite matrix
indexed by `Option V`. Each vertex column and the first column minus that vertex column belong
to the fractional stable-set cone. The first column equals the diagonal. -/
def lovaszSchrijverNPlusFrac : Set (V → ℝ) :=
  {x | ∃ Y : Matrix (Option V) (Option V) ℝ,
      Y.PosSemidef ∧
      Y none none = 1 ∧
      (∀ i : Option V, Y i none = Y i i) ∧
      (∀ v : V, (fun i : Option V ↦ Y i (some v)) ∈ fractional_stable_set_cone G) ∧
      (∀ v : V,
        (fun i : Option V ↦ Y i none - Y i (some v)) ∈ fractional_stable_set_cone G) ∧
      ∀ v : V, x v = Y (some v) none}

/-- Membership in the semidefinite fractional stable-set lift is equivalent to admitting a
positive-semidefinite witness with the stated normalization, diagonal, and cone constraints. -/
theorem mem_lovaszSchrijverNPlusFrac_iff
    {x : V → ℝ} :
    x ∈ lovaszSchrijverNPlusFrac G ↔
      ∃ Y : Matrix (Option V) (Option V) ℝ,
        Y.PosSemidef ∧
        Y none none = 1 ∧
        (∀ i : Option V, Y i none = Y i i) ∧
        (∀ v : V, (fun i : Option V ↦ Y i (some v)) ∈ fractional_stable_set_cone G) ∧
        (∀ v : V,
          (fun i : Option V ↦ Y i none - Y i (some v)) ∈ fractional_stable_set_cone G) ∧
        ∀ v : V, x v = Y (some v) none :=
  Iff.rfl

/-- The semidefinite Lovász–Schrijver relaxation of the fractional stable-set polytope is
contained in its linear Lovász–Schrijver relaxation. -/
theorem lovaszSchrijverNPlusFrac_subset_NFrac :
    lovaszSchrijverNPlusFrac G ⊆ lovasz_schrijver_n_frac_relaxation G := by
  intro x hx
  rcases hx with ⟨Y, hYpsd, hY00, hdiag, hcols, hres, hxY⟩
  exact ⟨Y, Matrix.isHermitian_iff_isSymm.mp hYpsd.isHermitian, hY00, hdiag, hcols, hres, hxY⟩

/-- For a graph on `Fin n`, the `Option`-indexed semidefinite fractional stable-set lift
agrees with `N₊(FRAC(G))`. -/
theorem lovaszSchrijverNPlusFrac_eq
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    lovaszSchrijverNPlusFrac G = N₊(FRAC(G)) := by
  classical
  ext x
  rw [mem_lovaszSchrijverNPlusFrac_iff,
    mem_lovasz_schrijver_N_plus_iff]
  constructor
  · rintro ⟨Y, hYpsd, hTop, hDiag, hColumn, hResidual, hx⟩
    let Y' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.reindex (finSuccEquiv n).symm (finSuccEquiv n).symm Y
    have hSymm : Y.IsSymm := by
      simpa using hYpsd.isHermitian
    have hxLinear : x ∈ lovasz_schrijver_n_frac_relaxation G :=
      lovaszSchrijverNPlusFrac_subset_NFrac G
        ⟨Y, hYpsd, hTop, hDiag, hColumn, hResidual, hx⟩
    have hxCanonical : x ∈ N(FRAC(G)) := by
      rw [← lovasz_schrijver_n_frac_relaxation_eq_lovasz_schrijver_N G]
      exact hxLinear
    have hxFrac : x ∈ FRAC(G) :=
      lovasz_schrijver_N_subset _ (convex_fractional_stable_set_polytope G) hxCanonical
    have hFirst : Matrix.mulVec Y' (Pi.single 0 1) = homogenized_point x := by
      -- The reindexed first column is the normalized lift `(1, x)`.
      ext i
      refine Fin.cases ?_ ?_ i
      · simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using hTop
      · intro v
        simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using (hx v).symm
    refine ⟨Y', ?_, ?_, hFirst⟩
    · rw [isLovaszSchrijverMatrix_iff]
      refine ⟨hSymm.reindex _, ?_, ?_, ?_⟩
      · rw [hFirst]
        exact homogenized_point_mem_homogenized_cone _ (subset_convexHull ℝ _ hxFrac)
      · intro v
        constructor
        · rw [Matrix.mulVec_single_one]
          simpa [Y', Matrix.col_apply'] using
            (mem_frac_cone_iff_reindex G
              (fun i ↦ Y i (some v))).1 (hColumn v)
        · rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
          simpa [Y', Matrix.col_apply', Pi.sub_def] using
            (mem_frac_cone_iff_reindex G
              (fun i ↦ Y i none - Y i (some v))).1 (hResidual v)
      · intro v
        simpa [Y'] using (hDiag (some v)).symm
    · -- Positive semidefiniteness is invariant under the equivalence reindexing.
      simpa [Y', Matrix.reindex_apply] using hYpsd.submatrix (finSuccEquiv n)
  · rintro ⟨Y, hY, hYpsd, hFirst⟩
    rw [isLovaszSchrijverMatrix_iff] at hY
    rcases hY with ⟨-, -, hColumns, hDiag⟩
    let Y' : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
      Matrix.reindex (finSuccEquiv n) (finSuccEquiv n) Y
    refine ⟨Y', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Pulling the canonical PSD witness back preserves positive semidefiniteness.
      simpa [Y', Matrix.reindex_apply] using hYpsd.submatrix (finSuccEquiv n).symm
    · simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using
        congrArg (fun z ↦ z 0) hFirst
    · intro i
      rcases i with _ | v
      · rfl
      · simpa [Y'] using (hDiag v).symm
    · intro v
      apply (mem_frac_cone_iff_reindex G _).2
      simpa [Y', Matrix.mulVec_single_one, Matrix.col_apply'] using (hColumns v).1
    · intro v
      apply (mem_frac_cone_iff_reindex G _).2
      have hResidual := (hColumns v).2
      rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hResidual
      simpa [Y', Matrix.col_apply', Pi.sub_def] using hResidual
    · intro v
      simpa [Y', Matrix.mulVec_single_one, Matrix.col, homogenized_point] using
        (congrArg (fun z ↦ z v.succ) hFirst).symm

/-- For a graph on `Fin n`, membership in the `Option`-indexed semidefinite lift is
equivalent to membership in `N₊(FRAC(G))`. -/
theorem mem_lovaszSchrijverNPlusFrac_iff_mem_NPlus
    {n : ℕ} (G : SimpleGraph (Fin n)) {x : Fin n → ℝ} :
    x ∈ lovaszSchrijverNPlusFrac G ↔ x ∈ N₊(FRAC(G)) := by
  rw [lovaszSchrijverNPlusFrac_eq G]

/-- The forward cyclic offset vanishes exactly when its endpoints coincide. -/
private lemma cyclicOffset_eq_zero_iff {m : ℕ} [NeZero m] (i j : Fin m) :
    Fin.cyclicOffset i j = 0 ↔ i = j := by
  -- In the additive group `Fin m`, subtraction vanishes exactly on the diagonal.
  rw [Fin.cyclicOffset_eq_sub_val]
  constructor
  · intro h
    have hsub : j - i = 0 := Fin.ext h
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    simp

/-- On a cycle of length at least two, forward offset one identifies the successor. -/
private lemma cyclicOffset_eq_one_iff {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) (i j : Fin m) :
    Fin.cyclicOffset i j = 1 ↔ j = finRotate m i := by
  -- Translate the numerical offset into addition by one in `Fin m`.
  rw [Fin.cyclicOffset_eq_sub_val]
  constructor
  · intro h
    have hone : (j - i : Fin m) = 1 := by
      apply Fin.ext
      simpa [Fin.val_one', Nat.mod_eq_of_lt hm] using h
    have hadd := congrArg (fun z : Fin m ↦ z + i) hone
    simpa [finRotate_apply, add_comm] using hadd
  · rintro rfl
    rw [finRotate_apply, add_comm, add_sub_cancel_right]
    simp [Nat.mod_eq_of_lt hm]

/-- At any label of a contained antihole, the predecessor and successor are adjacent,
and the center is adjacent to every other label outside this triple. -/
private lemma antiholeCenterNeighborhood
    (H : AntiholeSupport V) (hH : H.IsContainedIn G) (j : Fin H.length) :
    G.Adj (H.verts ((finRotate H.length).symm j))
        (H.verts (finRotate H.length j)) ∧
      ∀ i : Fin H.length,
        i ≠ j →
        i ≠ (finRotate H.length).symm j →
        i ≠ finRotate H.length j →
        G.Adj (H.verts j) (H.verts i) := by
  obtain ⟨⟨_ | n, labels⟩, bound⟩ := H
  · change 5 ≤ 0 at bound
    omega
  let H : AntiholeSupport V := ⟨⟨n + 1, labels⟩, bound⟩
  have hlen_pos : 0 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
  have htwo : 2 ≤ H.length := le_trans (by decide) H.length_ge_five
  have hone_lt : 1 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
  have htwo_lt : 2 < H.length := lt_of_lt_of_le (by decide) H.length_ge_five
  have hpredSuccOffsets :
      2 ≤ Fin.cyclicOffset ((finRotate H.length).symm j) (finRotate H.length j) ∧
        2 ≤ Fin.cyclicOffset (finRotate H.length j) ((finRotate H.length).symm j) := by
    rw [Fin.cyclicOffset_eq_sub_val, Fin.cyclicOffset_eq_sub_val,
      finRotate_apply, finRotate_symm_apply]
    constructor
    · rw [show j + 1 - (j - 1) = (1 + 1 : Fin H.length) by abel]
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hone_lt]
      rw [Nat.mod_eq_of_lt htwo_lt]
    · rw [show j - 1 - (j + 1) = -(1 + 1 : Fin H.length) by abel]
      rw [Fin.val_neg', Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hone_lt]
      rw [Nat.mod_eq_of_lt htwo_lt]
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hlen_pos (by decide : 0 < 2))]
      exact Nat.le_sub_of_add_le <| le_trans (by decide : 2 + 2 ≤ 5) H.length_ge_five
  have hpredSuccNe : (finRotate H.length).symm j ≠ finRotate H.length j := by
    intro heq
    have hoffZero :
        Fin.cyclicOffset ((finRotate H.length).symm j) (finRotate H.length j) = 0 :=
      (cyclicOffset_eq_zero_iff _ _).2 heq
    omega
  refine ⟨hH _ _ hpredSuccNe hpredSuccOffsets.1 hpredSuccOffsets.2, ?_⟩
  intro i hij hipred hisucc
  have hforwardZero : Fin.cyclicOffset j i ≠ 0 := by
    simpa [cyclicOffset_eq_zero_iff] using hij.symm
  have hforwardOne : Fin.cyclicOffset j i ≠ 1 := by
    intro hone
    exact hisucc ((cyclicOffset_eq_one_iff htwo j i).1 hone)
  have hbackwardZero : Fin.cyclicOffset i j ≠ 0 := by
    simpa [cyclicOffset_eq_zero_iff] using hij
  have hbackwardOne : Fin.cyclicOffset i j ≠ 1 := by
    intro hone
    have hrot : j = finRotate H.length i :=
      (cyclicOffset_eq_one_iff htwo i j).1 hone
    exact hipred <| by
      apply (finRotate H.length).injective
      simpa using hrot.symm
  apply hH j i hij.symm
  · omega
  · omega

/-- A fractional stable-set cone vector saturated at an antihole vertex has support sum
at most twice its homogenizing coordinate. -/
private lemma antiholeSum_le_two_mul_top
    (H : AntiholeSupport V) (hH : H.IsContainedIn G) (j : Fin H.length)
    (z : Option V → ℝ)
    (hz : z ∈ fractional_stable_set_cone G)
    (hcenter : z (some (H.verts j)) = z none) :
    H.vertexFinset.sum (fun v ↦ z (some v)) ≤ 2 * z none := by
  classical
  have hcone := (mem_fractional_stable_set_cone_iff G z).1 hz
  have hneighbors := antiholeCenterNeighborhood (G := G) H hH j
  let p : Fin H.length := (finRotate H.length).symm j
  let s : Fin H.length := finRotate H.length j
  have hsucc_ne : s ≠ j := by
    exact Equiv.Perm.mem_support.mp <| by
      simp [support_finRotate_of_le (le_trans (by decide : 2 ≤ 5) H.length_ge_five)]
  have hpred_ne : p ≠ j := by
    intro hpj
    have hfixed : j = s := by
      calc
        j = finRotate H.length p := by
          exact (Equiv.apply_symm_apply (finRotate H.length) j).symm
        _ = finRotate H.length j := congrArg (finRotate H.length) hpj
        _ = s := rfl
    exact hsucc_ne hfixed.symm
  have hpred_succ_ne : p ≠ s := by
    intro hps
    have hloop : G.Adj (H.verts p) (H.verts p) := by
      simpa [p, s, hps] using hneighbors.1
    exact G.loopless.irrefl _ hloop
  have hfar_zero (i : Fin H.length)
      (hij : i ≠ j) (hip : i ≠ p) (his : i ≠ s) :
      z (some (H.verts i)) = 0 := by
    have hadj : G.Adj (H.verts j) (H.verts i) := by
      exact hneighbors.2 i hij (by simpa [p] using hip) (by simpa [s] using his)
    have hedge := hcone.2.2 hadj
    have hiNonneg := (hcone.2.1 (H.verts i)).1
    rw [hcenter] at hedge
    linarith
  have hlabelSum :
      (∑ i : Fin H.length, z (some (H.verts i))) =
        ∑ i ∈ ({p, j, s} : Finset (Fin H.length)), z (some (H.verts i)) := by
    -- Every term outside the center/predecessor/successor triple vanishes.
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i hi hnot
    have hip : i ≠ p := by
      intro hip
      exact hnot (by simp [hip])
    have hij : i ≠ j := by
      intro hij
      exact hnot (by simp [hij])
    have his : i ≠ s := by
      intro his
      exact hnot (by simp [his])
    exact hfar_zero i hij hip his
  have htriple :
      (∑ i ∈ ({p, j, s} : Finset (Fin H.length)), z (some (H.verts i))) ≤
        2 * z none := by
    have hedge := hcone.2.2 hneighbors.1
    rw [show (finRotate H.length).symm j = p by rfl,
      show finRotate H.length j = s by rfl] at hedge
    rw [Finset.sum_insert (by simp [hpred_ne, hpred_succ_ne]),
      Finset.sum_insert (by simpa using hsucc_ne.symm), Finset.sum_singleton]
    rw [hcenter]
    linarith
  rw [AntiholeSupport.vertexFinset, CyclicSupport.vertexFinset, Finset.sum_map,
    hlabelSum]
  exact htriple

/-- In a positive-semidefinite matrix with top-left entry one, the square of a supported
first-column sum is bounded by the sum of entries in the corresponding principal block. -/
private lemma sum_firstColumn_sq_le_principalSum
    (S : Finset V) (Y : Matrix (Option V) (Option V) ℝ)
    (hYpsd : Y.PosSemidef) (hTop : Y none none = 1) :
    (S.sum (fun v ↦ Y (some v) none)) ^ 2 ≤
      S.sum (fun j ↦ S.sum (fun i ↦ Y (some i) (some j))) := by
  classical
  let a : ℝ := S.sum (fun v ↦ Y (some v) none)
  let e : Option ↑S → Option V := fun
    | none => none
    | some v => some v.1
  let A : Matrix (Option ↑S) (Option ↑S) ℝ := Y.submatrix e e
  let w : Option ↑S → ℝ := fun
    | none => -a
    | some _ => 1
  have hSymm : Y.IsSymm := by
    simpa using hYpsd.isHermitian
  have hEntrySymm (v : V) : Y none (some v) = Y (some v) none := by
    simpa [Matrix.transpose_apply] using
      congr_fun (congr_fun hSymm (some v)) none
  have sum_subtype (f : V → ℝ) : (∑ v : ↑S, f v.1) = S.sum f := by
    -- Normalize every subtype-indexed sum through `S.attach` once.
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach S f
  have hsumSymm : ∑ v : ↑S, Y none (some v.1) = a := by
    calc
      ∑ v : ↑S, Y none (some v.1) = S.sum (fun v ↦ Y none (some v)) :=
        by simpa only using sum_subtype (fun v ↦ Y none (some v))
      _ = S.sum (fun v ↦ Y (some v) none) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hEntrySymm v
      _ = a := rfl
  have hApsd : A.PosSemidef := by
    -- Restricting to the selected principal block preserves positive semidefiniteness.
    simpa [A] using hYpsd.submatrix e
  have hmul_none : (A.mulVec w) none = 0 := by
    -- The top row cancels because its selected entries sum to `a`.
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    simp only [A, e, w, Matrix.submatrix_apply, mul_one]
    rw [hTop, hsumSymm]
    ring
  have hmul_some (i : ↑S) :
      (A.mulVec w) (some i) =
        -a * Y (some i.1) none + S.sum (fun j ↦ Y (some i.1) (some j)) := by
    -- A selected lower row splits into its first-column term and its selected block row.
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
    simp only [A, e, w, Matrix.submatrix_apply, mul_one]
    rw [sum_subtype (fun j ↦ Y (some i.1) (some j))]
    ring
  have hnonneg : 0 ≤ dotProduct w (A.mulVec w) := by
    -- Evaluate positive semidefiniteness on the vector `(-a, 1, …, 1)`.
    simpa using hApsd.dotProduct_mulVec_nonneg w
  have hquad :
      dotProduct w (A.mulVec w) =
        -a * a + S.sum (fun j ↦ S.sum (fun i ↦ Y (some i) (some j))) := by
    calc
      dotProduct w (A.mulVec w) = ∑ i : ↑S, (A.mulVec w) (some i) := by
        rw [dotProduct, Fintype.sum_option, hmul_none]
        simp [w]
      _ = ∑ i : ↑S,
          (-a * Y (some i.1) none + S.sum (fun j ↦ Y (some i.1) (some j))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hmul_some i
      _ = S.sum (fun i ↦
          -a * Y (some i) none + S.sum (fun j ↦ Y (some i) (some j))) := by
        simpa only using sum_subtype (fun i ↦
          -a * Y (some i) none + S.sum (fun j ↦ Y (some i) (some j)))
      _ = -a * a + S.sum (fun i ↦ S.sum (fun j ↦ Y (some i) (some j))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = -a * a + S.sum (fun j ↦ S.sum (fun i ↦ Y (some i) (some j))) := by
        rw [Finset.sum_comm]
  rw [hquad] at hnonneg
  change a ^ 2 ≤ _
  nlinarith

/-- For an odd antihole support contained in a graph on a finite vertex type, the sum of
coordinates on its support is at most two throughout the semidefinite fractional stable-set lift. -/
theorem oddAntiholeInequality_valid_lovaszSchrijverNPlusFrac
    [Fintype V]
    (H : AntiholeSupport V)
    (hH : H.IsContainedIn G)
    (hodd : Odd H.length) :
    is_valid_inequality
      (lovaszSchrijverNPlusFrac G)
      (stableSetIndicator H.vertexFinset)
      2 := by
  classical
  rw [is_valid_inequality_iff]
  intro x hx
  rw [stableSetIndicator_dotProduct]
  rw [mem_lovaszSchrijverNPlusFrac_iff] at hx
  rcases hx with ⟨Y, hYpsd, hTop, hDiag, hColumn, -, hxFirst⟩
  let S : ℝ := H.vertexFinset.sum x
  let T : ℝ :=
    H.vertexFinset.sum (fun j ↦
      H.vertexFinset.sum (fun i ↦ Y (some i) (some j)))
  have hSymm : Y.IsSymm := by
    simpa using hYpsd.isHermitian
  have hEntrySymm (v : V) : Y none (some v) = Y (some v) none := by
    simpa [Matrix.transpose_apply] using
      congr_fun (congr_fun hSymm (some v)) none
  have hSumFirst :
      S = H.vertexFinset.sum (fun v ↦ Y (some v) none) := by
    -- Replace every coordinate of `x` by the first column of its witness.
    dsimp [S]
    apply Finset.sum_congr rfl
    intro v hv
    exact hxFirst v
  have hSNonneg : 0 ≤ S := by
    -- The first-column sum is a sum of nonnegative diagonal entries.
    rw [hSumFirst]
    apply Finset.sum_nonneg
    intro v hv
    rw [hDiag (some v)]
    exact hYpsd.diag_nonneg
  have hColumnBound (v : V) (hv : v ∈ H.vertexFinset) :
      H.vertexFinset.sum (fun i ↦ Y (some i) (some v)) ≤
        2 * Y (some v) none := by
    rcases (AntiholeSupport.mem_vertexFinset_iff H).1 hv with ⟨j, rfl⟩
    have hcenter :
        Y (some (H.verts j)) (some (H.verts j)) = Y none (some (H.verts j)) := by
      calc
        Y (some (H.verts j)) (some (H.verts j)) =
            Y (some (H.verts j)) none := (hDiag _).symm
        _ = Y none (some (H.verts j)) := (hEntrySymm _).symm
    have hbound := antiholeSum_le_two_mul_top
      (G := G) H hH j (fun i ↦ Y i (some (H.verts j)))
      (hColumn (H.verts j)) hcenter
    simpa [hEntrySymm] using hbound
  have hSquareBound : S ^ 2 ≤ T := by
    -- The selected PSD principal block controls the square of the first-column sum.
    dsimp [T]
    rw [hSumFirst]
    exact sum_firstColumn_sq_le_principalSum
      H.vertexFinset Y hYpsd hTop
  have hPrincipalBound : T ≤ 2 * S := by
    -- Sum the cone-column estimate over all antihole vertices.
    dsimp [T]
    calc
      H.vertexFinset.sum (fun j ↦
          H.vertexFinset.sum (fun i ↦ Y (some i) (some j))) ≤
          H.vertexFinset.sum (fun j ↦ 2 * Y (some j) none) := by
            exact Finset.sum_le_sum fun j hj ↦ hColumnBound j hj
      _ = 2 * H.vertexFinset.sum (fun j ↦ Y (some j) none) := by
        rw [Finset.mul_sum]
      _ = 2 * S := by rw [← hSumFirst]
  -- Combining `S² ≤ T ≤ 2S` with `S ≥ 0` gives the claimed antihole bound.
  dsimp [S] at hSNonneg hSquareBound hPrincipalBound ⊢
  -- Use the stated oddness hypothesis to record positivity of the support length.
  have hodd_ne_zero : H.length ≠ 0 := by
    intro hzero
    rcases hodd with ⟨k, hk⟩
    omega
  have hodd_pos : 0 < H.length := Nat.pos_of_ne_zero hodd_ne_zero
  have hodd_pos_real : (0 : ℝ) < H.length := by
    exact_mod_cast hodd_pos
  nlinarith [hodd_pos_real]

end SimpleGraph
