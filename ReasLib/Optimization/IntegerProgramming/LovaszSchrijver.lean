/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Iterate
public import ReasLib.Analysis.Convex.Homogenization
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász–Schrijver relaxations

The linear Lovász–Schrijver operator uses symmetric matrix witnesses whose first
column, remaining columns, and complementary columns belong to the homogenized
cone of the relaxation. The diagonal entries agree with the first column. The
semidefinite operator also requires positive semidefiniteness.

The semidefinite relaxation contains the binary hull and lies in the linear
relaxation. On convex sets the linear operator gives a descending sequence of
iterates. The module also constructs Bernoulli second-moment witnesses when the
point and all its single-coordinate binary updates lie in the convex hull.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.3.
-/

@[expose] public section

open Function
open scoped Matrix

variable {n : ℕ}

/-- The matrix constraints defining the Lovasz-Schrijver lift before imposing positive
semidefiniteness. -/
def IsLovaszSchrijverMatrix
    (P : Set (Fin n → ℝ))
    (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  Yᵀ = Y ∧
    (Y *ᵥ Pi.single 0 1) ∈ homogenized_cone P ∧
    (∀ i : Fin n,
      (Y *ᵥ Pi.single i.succ 1) ∈ homogenized_cone P ∧
        (Y *ᵥ (Pi.single 0 1 - Pi.single i.succ 1)) ∈ homogenized_cone P) ∧
    ∀ i : Fin n, Y i.succ i.succ = Y i.succ 0

/-- Admissibility for the Lovász–Schrijver lift is equivalent to symmetry, homogenized cone
membership for the first column and the column pairs, and the diagonal equalities. -/
theorem isLovaszSchrijverMatrix_iff
    (P : Set (Fin n → ℝ))
    (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsLovaszSchrijverMatrix P Y ↔
      Yᵀ = Y ∧
        (Y *ᵥ Pi.single 0 1) ∈ homogenized_cone P ∧
        (∀ i : Fin n,
          (Y *ᵥ Pi.single i.succ 1) ∈ homogenized_cone P ∧
            (Y *ᵥ (Pi.single 0 1 - Pi.single i.succ 1)) ∈ homogenized_cone P) ∧
        ∀ i : Fin n, Y i.succ i.succ = Y i.succ 0 :=
  Iff.rfl

/-- The linear Lovasz-Schrijver relaxation `N(P)`. -/
def lovasz_schrijver_N (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsLovaszSchrijverMatrix P Y ∧
        Y *ᵥ Pi.single 0 1 = homogenized_point x}

/-- The semidefinite Lovasz-Schrijver relaxation `N₊(P)`. -/
def lovasz_schrijver_N_plus (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsLovaszSchrijverMatrix P Y ∧
        Y.PosSemidef ∧
        Y *ᵥ Pi.single 0 1 = homogenized_point x}

namespace LovaszSchrijverNotation

scoped notation:max "N(" P ")" => lovasz_schrijver_N P
scoped notation:max "N₊(" P ")" => lovasz_schrijver_N_plus P

end LovaszSchrijverNotation

open scoped LovaszSchrijverNotation

/-- Membership in `N(P)` means admitting a lifted matrix with first column `(1, x)`. -/
theorem mem_lovasz_schrijver_N_iff
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ N(P) ↔
      ∃ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        IsLovaszSchrijverMatrix P Y ∧
          Y *ᵥ Pi.single 0 1 = homogenized_point x :=
  Iff.rfl

private theorem isLovaszSchrijverMatrix_mono
    {P Q : Set (Fin n → ℝ)}
    (hPQ : P ⊆ Q)
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : IsLovaszSchrijverMatrix P Y) :
    IsLovaszSchrijverMatrix Q Y := by
  rw [isLovaszSchrijverMatrix_iff] at hY ⊢
  rcases hY with ⟨h_symm, h0, hrest, hdiag⟩
  refine ⟨h_symm, homogenizedCone_mono hPQ h0, ?_, hdiag⟩
  intro i
  rcases hrest i with ⟨hi, hdiff⟩
  exact ⟨homogenizedCone_mono hPQ hi, homogenizedCone_mono hPQ hdiff⟩

/-- The Lovász-Schrijver operator is monotone with respect to set inclusion. -/
theorem lovasz_schrijver_N_mono :
    Monotone (lovasz_schrijver_N : Set (Fin n → ℝ) → Set (Fin n → ℝ)) := by
  intro P Q hPQ x hx
  change x ∈ N(P) at hx
  rw [mem_lovasz_schrijver_N_iff] at hx ⊢
  rcases hx with ⟨Y, hY, hcol⟩
  exact ⟨Y, isLovaszSchrijverMatrix_mono hPQ hY, hcol⟩

/-- Membership in `N₊(P)` means admitting a positive-semidefinite lifted matrix with first column
`(1, x)`. -/
theorem mem_lovasz_schrijver_N_plus_iff
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ N₊(P) ↔
      ∃ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        IsLovaszSchrijverMatrix P Y ∧
          Y.PosSemidef ∧
          Y *ᵥ Pi.single 0 1 = homogenized_point x :=
  Iff.rfl

/-- Every binary feasible point of `P` has a rank-one witness in the semidefinite
Lovász–Schrijver relaxation `N₊(P)`. -/
lemma mem_lovaszSchrijverNPlus_of_mem_zeroOnePoints
    (P : Set (Fin n → ℝ))
    {x : Fin n → ℝ}
    (hx : x ∈ zero_one_points (Nat.le_refl n) P) :
    x ∈ N₊(P) := by
  -- Extract the point in `P` and its binary coordinates to build the rank-one witness.
  rw [mem_zero_one_points_iff (Nat.le_refl n) P x] at hx
  rcases hx with ⟨hxP, hx01raw⟩
  have hx01 : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
    simpa using hx01raw
  let u : Fin (n + 1) → ℝ := homogenized_point x
  let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.vecMulVec u u
  have hxHull : x ∈ convexHull ℝ P := subset_convexHull ℝ P hxP
  have hcol0 : Y *ᵥ Pi.single 0 1 = u := by
    -- The first column of the rank-one witness is the homogenized lift itself.
    ext j
    rw [Matrix.mulVec_single_one]
    simp [Y, u, Matrix.col, Matrix.vecMulVec, homogenized_point]
  have hsymm : Yᵀ = Y := by
    -- A rank-one matrix `u uᵀ` is symmetric over `ℝ`.
    ext i j
    simp [Y, Matrix.vecMulVec, mul_comm]
  have hpsd : Y.PosSemidef := by
    -- Positive semidefiniteness is the standard `vecMulVec` fact.
    simpa [Y, u] using Matrix.posSemidef_vecMulVec_self_star u
  rw [mem_lovasz_schrijver_N_plus_iff]
  refine ⟨Y, ?_, hpsd, ?_⟩
  · -- The column constraints are exactly scalar multiples of the same homogenized point.
    rw [isLovaszSchrijverMatrix_iff]
    refine ⟨hsymm, ?_, ?_, ?_⟩
    · rw [hcol0]
      simpa [u] using homogenized_point_mem_homogenized_cone P hxHull
    · intro i
      have hxi_nonneg : 0 ≤ x i := by
        rcases hx01 i with hxi | hxi <;> linarith
      have hone_sub_nonneg : 0 ≤ 1 - x i := by
        rcases hx01 i with hxi | hxi <;> linarith
      have hxi_sq : x i * x i = x i := by
        rcases hx01 i with hxi | hxi
        · simp [hxi]
        · simp [hxi]
      have hcoli : Y *ᵥ Pi.single i.succ 1 = x i • u := by
        rw [Matrix.mulVec_single_one]
        ext j
        simp [Y, u, Matrix.col, Matrix.vecMulVec, homogenized_point, mul_comm]
      have hcolDiff :
          Y *ᵥ (Pi.single 0 1 - Pi.single i.succ 1) = (1 - x i) • u := by
        rw [Matrix.mulVec_sub, hcol0, hcoli]
        ext j
        simp [one_sub_mul]
      refine ⟨?_, ?_⟩
      · rw [hcoli]
        exact homogenizedCone_nonneg_smul_mem P
          (homogenized_point_mem_homogenized_cone P hxHull) hxi_nonneg
      · rw [hcolDiff]
        exact homogenizedCone_nonneg_smul_mem P
          (homogenized_point_mem_homogenized_cone P hxHull) hone_sub_nonneg
    · intro i
      have hxi_sq : x i * x i = x i := by
        rcases hx01 i with hxi | hxi
        · simp [hxi]
        · simp [hxi]
      simp [Y, u, Matrix.vecMulVec, homogenized_point, hxi_sq]
  · simpa [u] using hcol0

/-- The semidefinite Lovász–Schrijver relaxation is convex for every input set `P`. -/
lemma convex_lovaszSchrijverNPlus
    (P : Set (Fin n → ℝ)) :
    Convex ℝ (N₊(P)) := by
  intro x hx y hy a b ha hb hab
  -- Convexly combine the two matrix witnesses and keep every constraint stable.
  rw [mem_lovasz_schrijver_N_plus_iff] at hx hy ⊢
  rcases hx with ⟨Yx, hYx, hYx_psd, hcolx⟩
  rcases hy with ⟨Yy, hYy, hYy_psd, hcoly⟩
  rw [isLovaszSchrijverMatrix_iff] at hYx hYy
  rcases hYx with ⟨hYx_symm, hYx0, hYxrest, hYxdiag⟩
  rcases hYy with ⟨hYy_symm, hYy0, hYyrest, hYydiag⟩
  refine ⟨a • Yx + b • Yy, ?_, ?_, ?_⟩
  · -- Symmetry, cone constraints, and diagonal constraints are preserved termwise.
    rw [isLovaszSchrijverMatrix_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        (a • Yx + b • Yy)ᵀ = a • Yxᵀ + b • Yyᵀ := by simp
        _ = a • Yx + b • Yy := by rw [hYx_symm, hYy_symm]
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact homogenizedCone_add_mem P
        (homogenizedCone_nonneg_smul_mem P hYx0 ha)
        (homogenizedCone_nonneg_smul_mem P hYy0 hb)
    · intro i
      rcases hYxrest i with ⟨hYxi, hYxDiff⟩
      rcases hYyrest i with ⟨hYyi, hYyDiff⟩
      refine ⟨?_, ?_⟩
      · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        exact homogenizedCone_add_mem P
          (homogenizedCone_nonneg_smul_mem P hYxi ha)
          (homogenizedCone_nonneg_smul_mem P hYyi hb)
      · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        exact homogenizedCone_add_mem P
          (homogenizedCone_nonneg_smul_mem P hYxDiff ha)
          (homogenizedCone_nonneg_smul_mem P hYyDiff hb)
    · intro i
      simp [hYxdiag i, hYydiag i]
  · -- Positive semidefiniteness is stable under nonnegative scaling and addition.
    exact Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hYx_psd ha)
      (Matrix.PosSemidef.smul hYy_psd hb)
  · -- The first column becomes the homogenized lift of the convex combination.
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hcolx, hcoly]
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [homogenized_point, hab]
    · intro j
      simp [homogenized_point]

/-- The convex hull of the `0/1` feasible points `S = P ∩ {0, 1}ⁿ` is contained in the
Lovász–Schrijver semidefinite relaxation `N₊(P)`. -/
theorem convexHull_zero_one_points_subset_lovasz_schrijver_N_plus
    (P : Set (Fin n → ℝ)) :
    convexHull ℝ (zero_one_points (Nat.le_refl n) P) ⊆ N₊(P) := by
  -- The hull stays inside `N₊(P)` because the binary points already lie there and
  -- `N₊(P)` is convex.
  refine convexHull_min ?_ (convex_lovaszSchrijverNPlus P)
  intro x hx
  exact mem_lovaszSchrijverNPlus_of_mem_zeroOnePoints P hx

/-- The semidefinite Lovász–Schrijver relaxation is contained in the linear
Lovász–Schrijver relaxation. -/
theorem lovasz_schrijver_N_plus_subset_N
    (P : Set (Fin n → ℝ)) :
    N₊(P) ⊆ N(P) := by
  intro x hx
  rw [mem_lovasz_schrijver_N_plus_iff] at hx
  rcases hx with ⟨Y, hY, -, hcol⟩
  exact (mem_lovasz_schrijver_N_iff P x).2 ⟨Y, hY, hcol⟩

/-- If the ambient relaxation `P` is convex, the linear Lovász–Schrijver relaxation is
contained in `P`. -/
theorem lovasz_schrijver_N_subset
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P) :
    N(P) ⊆ P := by
  intro x hx
  -- The first column witness already lies in the homogenized cone, so `x` lies in `conv(P) = P`.
  rw [mem_lovasz_schrijver_N_iff] at hx
  rcases hx with ⟨Y, hY, hcol⟩
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨-, hY0, -, -⟩
  have hxHull : x ∈ convexHull ℝ P := by
    rw [hcol] at hY0
    exact mem_convexHull_of_homogenized_point_mem_homogenized_cone P hY0
  rwa [convexHull_eq_self.2 hP_convex] at hxHull

/-- For a convex set `P`, the Lovász-Schrijver iterates form an antitone sequence in the subset
order. -/
theorem lovasz_schrijver_iterates_antitone
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P) :
    Antitone (fun t : ℕ ↦ (lovasz_schrijver_N^[t]) P) :=
  Monotone.antitone_iterate_of_map_le lovasz_schrijver_N_mono
    (lovasz_schrijver_N_subset P hP_convex)

/-- For a convex set `P`, every Lovász-Schrijver iterate remains contained in `P`. -/
theorem lovasz_schrijver_iterate_subset_self
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (t : ℕ) :
    (lovasz_schrijver_N^[t]) P ⊆ P := by
  simpa using lovasz_schrijver_iterates_antitone P hP_convex (Nat.zero_le t)

/-- For a convex set `P`, the Lovász-Schrijver iterates form a descending chain
`P ⊇ N(P) ⊇ N(N(P)) ⊇ ⋯`; equivalently,
`(lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P` for every `t`. -/
theorem lovasz_schrijver_iterates_descend
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (t : ℕ) :
    (lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P := by
  simpa using lovasz_schrijver_iterates_antitone P hP_convex (Nat.le_succ t)

namespace ReasLib.Optimization.IntegerProgramming

/-- The Bernoulli second-moment matrix of `x`, given by the outer product of `(1, x)`
with itself and a diagonal correction with entries `0` and `x i * (1 - x i)`. -/
def bernoulliMomentMatrix
    (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.vecMulVec (homogenized_point x) (homogenized_point x) +
    Matrix.diagonal (Fin.cons 0 (fun i ↦ x i * (1 - x i)))

/-- The Bernoulli second-moment matrix is symmetric. -/
private lemma bernoulliMomentMatrix_transpose
    (x : Fin n → ℝ) :
    (bernoulliMomentMatrix x)ᵀ =
      bernoulliMomentMatrix x := by
  -- Both the rank-one part and the diagonal correction are symmetric.
  ext i j
  by_cases hij : i = j
  · subst j
    simp [bernoulliMomentMatrix, Matrix.vecMulVec]
  · simp [bernoulliMomentMatrix, Matrix.vecMulVec,
      hij, Ne.symm hij, mul_comm]

/-- The first column of the Bernoulli second-moment matrix is the homogenized point `(1, x)`. -/
private lemma bernoulliMomentMatrix_mulVec_single_zero
    (x : Fin n → ℝ) :
    bernoulliMomentMatrix x *ᵥ Pi.single 0 1 =
      homogenized_point x := by
  -- Multiplication by the zeroth lifted basis vector exposes the zeroth column.
  rw [Matrix.mulVec_single_one]
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [bernoulliMomentMatrix, Matrix.col, Matrix.vecMulVec, homogenized_point]
  · intro j
    simp [bernoulliMomentMatrix, Matrix.col, Matrix.vecMulVec, homogenized_point]

/-- The column indexed by `i.succ` is `x i` times the homogenized point obtained by
setting coordinate `i` to one. -/
private lemma bernoulliMomentMatrix_mulVec_single_succ
    (x : Fin n → ℝ)
    (i : Fin n) :
    bernoulliMomentMatrix x *ᵥ Pi.single i.succ 1 =
      x i • homogenized_point (Function.update x i 1) := by
  -- The diagonal correction changes exactly the selected coordinate from `x i` to `1`.
  rw [Matrix.mulVec_single_one]
  ext j
  refine Fin.cases ?_ ?_ j
  · have hzero_ne : (0 : Fin (n + 1)) ≠ i.succ := by
      exact i.succ_ne_zero.symm
    simp [bernoulliMomentMatrix, Matrix.col, Matrix.vecMulVec, homogenized_point,
      Matrix.diagonal_apply_ne _ hzero_ne, Function.update_of_ne hzero_ne]
  · intro j
    by_cases hji : j = i
    · subst j
      simp [bernoulliMomentMatrix, Matrix.col, Matrix.vecMulVec, homogenized_point]
      ring
    · simp [bernoulliMomentMatrix, Matrix.col, Matrix.vecMulVec, homogenized_point, hji]
      ring

/-- The first column minus the column indexed by `i.succ` is `1 - x i` times the
homogenized point obtained by setting coordinate `i` to zero. -/
private lemma bernoulliMomentMatrix_mulVec_single_sub
    (x : Fin n → ℝ)
    (i : Fin n) :
    bernoulliMomentMatrix x *ᵥ
        (Pi.single 0 1 - Pi.single i.succ 1) =
      (1 - x i) • homogenized_point (Function.update x i 0) := by
  -- Subtract the computed coordinate column from the first column and normalize pointwise.
  rw [Matrix.mulVec_sub,
    bernoulliMomentMatrix_mulVec_single_zero,
    bernoulliMomentMatrix_mulVec_single_succ]
  ext j
  refine Fin.cases ?_ ?_ j
  · have hzero_ne : (0 : Fin (n + 1)) ≠ i.succ := i.succ_ne_zero.symm
    simp [homogenized_point, Function.update_of_ne hzero_ne]
  · intro j
    by_cases hji : j = i
    · subst j
      simp [homogenized_point]
    · simp [homogenized_point, hji]
      ring

/-- The diagonal entries of the Bernoulli second-moment matrix at coordinate indices
match the corresponding entries of its first column. -/
private lemma bernoulliMomentMatrix_diag_eq_firstColumn
    (x : Fin n → ℝ)
    (i : Fin n) :
    bernoulliMomentMatrix x i.succ i.succ =
      bernoulliMomentMatrix x i.succ 0 := by
  -- The correction turns the square `x i ^ 2` into `x i`.
  simp [bernoulliMomentMatrix, Matrix.vecMulVec, homogenized_point]
  ring

/-- The Bernoulli second-moment matrix is positive semidefinite for points in the unit cube. -/
private lemma bernoulliMomentMatrix_posSemidef
    (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (bernoulliMomentMatrix x).PosSemidef := by
  -- The matrix is a positive rank-one matrix plus a nonnegative diagonal matrix.
  have hdiag :
      ∀ i : Fin (n + 1),
        0 ≤ ((Fin.cons (0 : ℝ) (fun j ↦ x j * (1 - x j)) : Fin (n + 1) → ℝ) i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact le_rfl
    · intro i
      exact mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2)
  have hrank :
      (Matrix.vecMulVec (homogenized_point x) (homogenized_point x)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (homogenized_point x)
  exact Matrix.PosSemidef.add hrank (Matrix.PosSemidef.diagonal hdiag)

/-- For `x` in the unit cube, if `x` and both binary updates at every coordinate lie in
`convexHull ℝ P`, its Bernoulli second-moment matrix is Lovász–Schrijver admissible for `P`,
is positive semidefinite, and has first column `(1, x)`. -/
theorem bernoulliMomentMatrix_spec
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ)
    (hxBounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hxHull : x ∈ convexHull ℝ P)
    (hxZeroHull : ∀ i, Function.update x i 0 ∈ convexHull ℝ P)
    (hxOneHull : ∀ i, Function.update x i 1 ∈ convexHull ℝ P) :
    IsLovaszSchrijverMatrix P (bernoulliMomentMatrix x) ∧
      (bernoulliMomentMatrix x).PosSemidef ∧
      bernoulliMomentMatrix x *ᵥ Pi.single 0 1 =
        homogenized_point x := by
  -- Assemble the Lovasz-Schrijver column conditions from the stable matrix interface above.
  refine ⟨?_, bernoulliMomentMatrix_posSemidef x hxBounds,
    bernoulliMomentMatrix_mulVec_single_zero x⟩
  rw [isLovaszSchrijverMatrix_iff]
  refine ⟨bernoulliMomentMatrix_transpose x, ?_, ?_, ?_⟩
  · rw [bernoulliMomentMatrix_mulVec_single_zero]
    exact homogenized_point_mem_homogenized_cone P hxHull
  · intro i
    refine ⟨?_, ?_⟩
    · rw [bernoulliMomentMatrix_mulVec_single_succ]
      exact homogenizedCone_nonneg_smul_mem P
        (homogenized_point_mem_homogenized_cone P (hxOneHull i)) (hxBounds i).1
    · rw [bernoulliMomentMatrix_mulVec_single_sub]
      exact homogenizedCone_nonneg_smul_mem P
        (homogenized_point_mem_homogenized_cone P (hxZeroHull i))
        (sub_nonneg.mpr (hxBounds i).2)
  · exact bernoulliMomentMatrix_diag_eq_firstColumn x

end ReasLib.Optimization.IntegerProgramming
