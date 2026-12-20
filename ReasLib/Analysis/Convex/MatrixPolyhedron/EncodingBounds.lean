/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
public import ReasLib.Geometry.Convex.Conic
public import ReasLib.Optimization.IntegerProgramming.SmallRationalSolution
import ReasLib.Analysis.Convex.MatrixPolyhedron.Homogenization
import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
import ReasLib.Analysis.Convex.MinkowskiWeyl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Encoding bounds for rational polyhedra

For a rational matrix polyhedron, the ambient dimension and the maximum input
coefficient size give a uniform polynomial bound on the encoding size of each
vertex and of a positively rescaled rational generator of each extreme ray.
The module also gives input-dependent polynomial bounds for finite rational
vertex–ray and inequality presentations.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 3.13 and 7.5.
-/

public section

open scoped BigOperators Matrix Pointwise

/-- Evaluation of a polynomial
with natural coefficients is monotone. -/
private lemma polynomialNatEval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  -- Split into constants, sums, and positive-degree monomials.
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro c a b hab
    -- A constant polynomial takes the same value at both inputs.
    simp
  · intro q r hq hr a b hab
    -- Addition preserves the two induction inequalities.
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hq hab) (hr hab)
  · intro k c _ a b hab
    -- Powers preserve order, and multiplication by the coefficient preserves it again.
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab (k + 1))

/-- An entrywise bound controls
the encoding size of a finite rational linear system. -/
private lemma rationalLinearSystemEncodingSize_le_entryBound
    {m n K : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (c : Fin m → ℚ)
    (hB : ∀ i j, EncodingSize.rational (B i j) ≤ K)
    (hc : ∀ i, EncodingSize.rational (c i) ≤ K) :
    EncodingSize.rationalLinearSystemEncodingSize B c ≤ (m * n + m) * K := by
  -- Bound each of the two finite sums independently, then count their entries.
  have hmatrix : EncodingSize.rationalMatrix B ≤ m * n * K := by
    rw [EncodingSize.rationalMatrix]
    simp only [EncodingSize.rationalVector_eq_sum]
    calc
      ∑ i : Fin m, ∑ j : Fin n, EncodingSize.rational (B i j) ≤
          ∑ _i : Fin m, ∑ _j : Fin n, K := by
            exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hB i j
      _ = m * n * K := by simp [Nat.mul_assoc]
  have hvector : EncodingSize.rationalVector c ≤ m * K := by
    rw [EncodingSize.rationalVector_eq_sum]
    calc
      ∑ i : Fin m, EncodingSize.rational (c i) ≤ ∑ _i : Fin m, K := by
        exact Finset.sum_le_sum fun i _ ↦ hc i
      _ = m * K := by simp
  rw [EncodingSize.rationalLinearSystemEncodingSize]
  calc
    EncodingSize.rationalMatrix B + EncodingSize.rationalVector c ≤
        m * n * K + m * K := Nat.add_le_add hmatrix hvector
    _ = (m * n + m) * K := by rw [Nat.add_mul]

/-- A set carrying an extreme
singleton ray has trivial lineality space. -/
private lemma isPointed_of_isExtremeRayOfCone
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {r : E} (hr : IsExtremeRayOfCone C r) :
    is_pointed ℝ C := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro z hz
  have hedge := (isExtremeRayOfCone_iff.mp hr).isExtreme
  have hzero_ray : (0 : E) ∈ (PointedCone.hull ℝ ({r} : Set E) : Set E) := by
    exact (PointedCone.hull ℝ ({r} : Set E)).zero_mem
  have hzero_C : (0 : E) ∈ C := hedge.subset hzero_ray
  have hz_C : z ∈ C := by
    have := (mem_linealitySpace_iff.mp hz) hzero_C (1 : ℝ)
    simpa using this
  have hnegz_C : -z ∈ C := by
    have := (mem_linealitySpace_iff.mp hz) hzero_C (-1 : ℝ)
    simpa using this
  have hzero_segment : (0 : E) ∈ openSegment ℝ (-z) z := by
    simpa using (mem_openSegment_sub_add (0 : E) z)
  have hz_ray := hedge.right_mem_of_mem_openSegment hnegz_C hz_C hzero_ray hzero_segment
  have hnegz_ray := hedge.left_mem_of_mem_openSegment hnegz_C hz_C hzero_ray hzero_segment
  change z ∈ Conic.ray ℝ r at hz_ray
  change -z ∈ Conic.ray ℝ r at hnegz_ray
  rcases Conic.mem_ray_iff.mp hz_ray with ⟨a, ha, hza⟩
  rcases Conic.mem_ray_iff.mp hnegz_ray with ⟨c, hc, hnegzc⟩
  have hr_ne : r ≠ 0 := extremeRay_ne_zero hr
  have hac : a + c = 0 := by
    have hsmul : (a + c) • r = 0 := by
      calc
        (a + c) • r = z + -z := by rw [add_smul, ← hza, ← hnegzc]
        _ = 0 := add_neg_cancel z
    exact (smul_eq_zero.mp hsmul).resolve_right hr_ne
  have ha_zero : a = 0 := by
    linarith
  simpa [ha_zero] using hza

/-- An extreme ray of a
recession cone forces the underlying set to be nonempty. -/
private lemma nonempty_of_isExtremeRayOfRecessionCone
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {r : E} (hr : IsExtremeRayOfCone (recessionCone ℝ P) r) :
    P.Nonempty := by
  by_contra hP
  have hr_lineality : r ∈ linealitySpace ℝ (recessionCone ℝ P) := by
    rw [mem_linealitySpace_iff]
    intro z hz a
    rw [mem_recessionCone_iff]
    intro x hx
    exact False.elim (hP ⟨x, hx⟩)
  have hr_zero :=
    (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp
      (isPointed_of_isExtremeRayOfCone hr)) r hr_lineality
  exact extremeRay_ne_zero hr hr_zero

/-- Adjoining a row that does
not annihilate a vector to independent rows that do annihilate it preserves independence. -/
private lemma linearIndependent_finCons_of_dotProduct_ne_zero
    {k : ℕ} {rows : Fin k → Fin (k + 1) → ℝ} {u x : Fin (k + 1) → ℝ}
    (hrows : LinearIndependent ℝ rows)
    (hrows_zero : ∀ i, rows i ⬝ᵥ x = 0)
    (hu : u ⬝ᵥ x ≠ 0) :
    LinearIndependent ℝ (Fin.cons u rows) := by
  refine hrows.finCons ?_
  intro hu_span
  have hu_zero : u ⬝ᵥ x = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
    · intro y hy
      rcases hy with ⟨i, rfl⟩
      exact hrows_zero i
    · simp
    · intro y z _ _ hy hz
      simp [add_dotProduct, hy, hz]
    · intro a y _ hy
      simp [smul_dotProduct, hy]
  exact hu hu_zero

/-- For a rational polyhedron
`P = rational_matrix_polyhedron A b` whose coefficients have encoding size at most `L`, every
vertex `x ∈ P.extremePoints ℝ` has a rational coordinate vector whose encoding size is bounded by
a uniform polynomial in `n + L`. -/
theorem rational_vertices_have_polynomially_bounded_encoding_size
    : ∃ π : Polynomial ℕ,
        ∀ {m n : ℕ}
          (A : Matrix (Fin m) (Fin n) ℚ)
          (b : Fin m → ℚ)
          (L : ℕ)
          (_hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
          (_hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
          (x : Fin n → ℝ),
          x ∈ (rational_matrix_polyhedron A b).extremePoints ℝ →
            ∃ v : Fin n → ℚ,
              x = (fun k ↦ (v k : ℝ)) ∧
                EncodingSize.rationalVector v ≤ π.eval (n + L) := by
  obtain ⟨p, hp⟩ := square_rational_linear_system_has_small_rational_solution
  refine ⟨p.comp ((Polynomial.X + 3) ^ 3), ?_⟩
  intro m n A b L hA hb x hx
  -- A vertex supplies a square subsystem of active, linearly independent rows.
  have hx_mem : x ∈ rational_matrix_polyhedron A b :=
    (mem_extremePoints_iff_left.mp hx).1
  obtain ⟨I, hI_active, hI_independent⟩ :=
    (Matrix.mem_extremePoints_iff_exists_independent_active_rows
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) hx_mem).mp hx
  let B : Matrix (Fin n) (Fin n) ℚ := fun i j ↦ A (I i) j
  let c : Fin n → ℚ := fun i ↦ b (I i)
  have hx_system : (B.map (Rat.castHom ℝ)).mulVec x = fun i ↦ (c i : ℝ) := by
    funext i
    change ((A.map (Rat.castHom ℝ)).mulVec x) (I i) = (b (I i) : ℝ)
    exact hI_active i
  obtain ⟨v, hv_system, hv_size⟩ := hp n B c ⟨x, hx_system⟩
  have hB_independent : LinearIndependent ℝ (B.map (Rat.castHom ℝ)).row := by
    change LinearIndependent ℝ (fun i j ↦ (A (I i) j : ℝ))
    exact hI_independent
  have hB_injective : Function.Injective (B.map (Rat.castHom ℝ)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.linearIndependent_row_iff_isUnit.mp hB_independent)
  have hv_system_real :
      (B.map (Rat.castHom ℝ)).mulVec (fun j ↦ (v j : ℝ)) = fun i ↦ (c i : ℝ) := by
    funext i
    calc
      ((B.map (Rat.castHom ℝ)).mulVec (fun j ↦ (v j : ℝ))) i =
          ((B.mulVec v) i : ℝ) := (RingHom.map_mulVec (Rat.castHom ℝ) B v i).symm
      _ = (c i : ℝ) := by rw [hv_system]
  have hx_eq : x = fun j ↦ (v j : ℝ) :=
    hB_injective (hx_system.trans hv_system_real.symm)
  -- Count the selected coefficients, then dominate that count by one cubic in `n + L`.
  have hsystem_size : EncodingSize.rationalLinearSystemEncodingSize B c ≤ (n + L + 3) ^ 3 := by
    have hB_entries : ∀ i j, EncodingSize.rational (B i j) ≤ L := by
      intro i j
      simpa [B] using hA (I i) j
    have hc_entries : ∀ i, EncodingSize.rational (c i) ≤ L := by
      intro i
      simpa [c] using hb (I i)
    have hentries : EncodingSize.rationalLinearSystemEncodingSize B c ≤ (n * n + n) * L :=
      rationalLinearSystemEncodingSize_le_entryBound B c hB_entries hc_entries
    have hn : n ≤ n + L + 3 := by omega
    have hn1 : n + 1 ≤ n + L + 3 := by omega
    have hL : L ≤ n + L + 3 := by omega
    calc
      EncodingSize.rationalLinearSystemEncodingSize B c ≤ (n * n + n) * L := hentries
      _ = n * (n + 1) * L := by ring
      _ ≤ (n + L + 3) * (n + L + 3) * (n + L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn hn1) hL
      _ = (n + L + 3) ^ 3 := by ring
  refine ⟨v, hx_eq, hv_size.trans ?_⟩
  calc
    p.eval (EncodingSize.rationalLinearSystemEncodingSize B c) ≤ p.eval ((n + L + 3) ^ 3) :=
      polynomialNatEval_monotone p hsystem_size
    _ = (p.comp ((Polynomial.X + 3) ^ 3)).eval (n + L) := by
      simp [Polynomial.eval_comp]

/-- For a rational polyhedron
`P = rational_matrix_polyhedron A b` whose coefficients have encoding size at most `L`, every
extreme ray generator `r` admits a positive real rescaling whose rational coordinates have
encoding size bounded by a uniform polynomial in `n + L`. -/
theorem rational_extreme_rays_have_polynomially_bounded_rescaled_encoding_size
    : ∃ π : Polynomial ℕ,
        ∀ {m n : ℕ}
          (A : Matrix (Fin m) (Fin n) ℚ)
          (b : Fin m → ℚ)
          (L : ℕ)
          (_hA : ∀ i j, EncodingSize.rational (A i j) ≤ L)
          (_hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L)
          (r : Fin n → ℝ),
          IsExtremeRayOfPolyhedron (rational_matrix_polyhedron A b) r →
            ∃ t : ℝ, 0 < t ∧
              ∃ r' : Fin n → ℚ,
                (fun k ↦ (r' k : ℝ)) = t • r ∧
                  EncodingSize.rationalVector r' ≤ π.eval (n + L) := by
  classical
  obtain ⟨p, hp⟩ := square_rational_linear_system_has_small_rational_solution
  refine ⟨p.comp ((Polynomial.X + 3) ^ 3), ?_⟩
  intro m n A b L hA _hb r hr
  -- Identify the recession cone with the homogeneous rational matrix cone.
  have hP_nonempty : (rational_matrix_polyhedron A b).Nonempty :=
    nonempty_of_isExtremeRayOfRecessionCone (isExtremeRayOfPolyhedron_iff.mp hr)
  have hrecession :
      recessionCone ℝ (rational_matrix_polyhedron A b) =
        primal_feasible_region (A.map (Rat.castHom ℝ)) 0 := by
    simpa only [rational_matrix_polyhedron, primal_feasible_region] using
      polyhedron_recessionCone_eq_homogeneous_solution_set
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) hP_nonempty
  have hr_cone : IsExtremeRayOfCone (primal_feasible_region (A.map (Rat.castHom ℝ)) 0) r := by
    rw [← hrecession]
    exact isExtremeRayOfPolyhedron_iff.mp hr
  have hr_ne : r ≠ 0 := extremeRay_ne_zero hr_cone
  have hr_mem : r ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) 0 := hr_cone.mem
  have hcone_pointed : is_pointed ℝ (primal_feasible_region (A.map (Rat.castHom ℝ)) 0) :=
    isPointed_of_isExtremeRayOfCone hr_cone
  obtain ⟨I, hI_active, hI_independent⟩ :=
    (Matrix.isExtremeRay_iff_exists_independent_active_rows
      (A.map (Rat.castHom ℝ)) hcone_pointed hr_mem hr_ne).mp hr_cone
  cases n with
  | zero =>
      exact (hr_ne (Subsingleton.elim r 0)).elim
  | succ k =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hr_ne
      have hj_ne : r j ≠ 0 := hj
      let ε : ℚ := if 0 < r j then 1 else -1
      let t : ℝ := if 0 < r j then (r j)⁻¹ else -(r j)⁻¹
      have ht_pos : 0 < t := by
        by_cases hj_pos : 0 < r j
        · simp only [t, ite_eq_left hj_pos]
          exact inv_pos.mpr hj_pos
        · have hj_neg : r j < 0 := lt_of_le_of_ne (le_of_not_gt hj_pos) hj_ne
          simpa [t, hj_pos] using neg_pos.mpr (inv_neg''.mpr hj_neg)
      have ht_coord : t * r j = (ε : ℝ) := by
        by_cases hj_pos : 0 < r j
        · simp [t, ε, hj_pos, hj_ne]
        · simp [t, ε, hj_pos, hj_ne]
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
        Fin.cons (Pi.single j 1) (fun i l ↦ A (I i) l)
      let c : Fin (k + 1) → ℚ := Fin.cons ε (fun _ ↦ 0)
      have hhead_dot : (Pi.single j (1 : ℝ)) ⬝ᵥ r = r j := by
        rw [dotProduct, Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          simp [hlj]
        · simp
      have htail_zero :
          ∀ i : Fin k, (fun l ↦ (A (I i) l : ℝ)) ⬝ᵥ r = 0 := by
        intro i
        simpa [Matrix.mulVec] using hI_active i
      have hhead_ne : (Pi.single j (1 : ℝ)) ⬝ᵥ r ≠ 0 := by
        rw [hhead_dot]
        exact hj_ne
      have hreal_rows_independent :
          LinearIndependent ℝ
            (Fin.cons (Pi.single j (1 : ℝ)) (fun i l ↦ (A (I i) l : ℝ))) := by
        exact linearIndependent_finCons_of_dotProduct_ne_zero hI_independent htail_zero
          hhead_ne
      have hB_cast :
          B.map (Rat.castHom ℝ) =
            Fin.cons (Pi.single j (1 : ℝ)) (fun i l ↦ (A (I i) l : ℝ)) := by
        ext i l
        rw [Matrix.map_apply, Rat.coe_castHom]
        refine Fin.cases ?_ (fun _ ↦ ?_) i
        · by_cases hlj : l = j
          · simp [B, hlj]
          · simp [B, hlj]
        · simp [B]
      have hB_independent : LinearIndependent ℝ (B.map (Rat.castHom ℝ)).row := by
        rw [hB_cast]
        exact hreal_rows_independent
      have hB_zero : (B.map (Rat.castHom ℝ)) 0 = Pi.single j (1 : ℝ) := by
        simpa using congrFun hB_cast 0
      have hB_succ :
          ∀ i : Fin k, (B.map (Rat.castHom ℝ)) i.succ = fun l ↦ (A (I i) l : ℝ) := by
        intro i
        simpa using congrFun hB_cast i.succ
      have hB_injective : Function.Injective (B.map (Rat.castHom ℝ)).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr
          (Matrix.linearIndependent_row_iff_isUnit.mp hB_independent)
      have hscaled_system :
          (B.map (Rat.castHom ℝ)).mulVec (t • r) = fun i ↦ (c i : ℝ) := by
        funext i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · rw [Matrix.mulVec, hB_zero]
          simp only [dotProduct_smul, smul_eq_mul]
          rw [hhead_dot, ht_coord]
          simp [c]
        · rw [Matrix.mulVec, hB_succ]
          simp only [dotProduct_smul, smul_eq_mul]
          rw [htail_zero]
          simp [c]
      obtain ⟨r', hr'_system, hr'_size⟩ := hp (k + 1) B c ⟨t • r, hscaled_system⟩
      have hr'_system_real :
          (B.map (Rat.castHom ℝ)).mulVec (fun l ↦ (r' l : ℝ)) = fun i ↦ (c i : ℝ) := by
        funext i
        calc
          ((B.map (Rat.castHom ℝ)).mulVec (fun l ↦ (r' l : ℝ))) i =
              ((B.mulVec r') i : ℝ) :=
                (RingHom.map_mulVec (Rat.castHom ℝ) B r' i).symm
          _ = (c i : ℝ) := by rw [hr'_system]
      have hr'_eq : (fun l ↦ (r' l : ℝ)) = t • r :=
        hB_injective (hr'_system_real.trans hscaled_system.symm)
      -- The normalization row has size at most three; all other entries retain the input bound.
      have hB_entries :
          ∀ i l, EncodingSize.rational (B i l) ≤ L + 3 := by
        have hL_le : L ≤ L + 3 := by omega
        intro i l
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · dsimp [B]
          by_cases hlj : l = j
          · simp [hlj, EncodingSize.rational_eq]
          · simp [hlj, EncodingSize.rational_eq]
        · exact (hA (I i) l).trans hL_le
      have hc_entries : ∀ i, EncodingSize.rational (c i) ≤ L + 3 := by
        intro i
        refine Fin.cases ?_ (fun _ ↦ ?_) i
        · dsimp [c, ε]
          split_ifs <;> norm_num [EncodingSize.rational_eq]
        · norm_num [c, EncodingSize.rational_eq]
      have hsystem_size :
          EncodingSize.rationalLinearSystemEncodingSize B c ≤ (k + 1 + L + 3) ^ 3 := by
        have hentries :
            EncodingSize.rationalLinearSystemEncodingSize B c ≤
              ((k + 1) * (k + 1) + (k + 1)) * (L + 3) :=
          rationalLinearSystemEncodingSize_le_entryBound B c hB_entries hc_entries
        have hn : k + 1 ≤ k + 1 + L + 3 := by omega
        have hn1 : k + 1 + 1 ≤ k + 1 + L + 3 := by omega
        have hL : L + 3 ≤ k + 1 + L + 3 := by omega
        calc
          EncodingSize.rationalLinearSystemEncodingSize B c ≤
              ((k + 1) * (k + 1) + (k + 1)) * (L + 3) := hentries
          _ = (k + 1) * (k + 1 + 1) * (L + 3) := by ring
          _ ≤ (k + 1 + L + 3) * (k + 1 + L + 3) * (k + 1 + L + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul hn hn1) hL
          _ = (k + 1 + L + 3) ^ 3 := by ring
      refine ⟨t, ht_pos, r', hr'_eq, hr'_size.trans ?_⟩
      calc
        p.eval (EncodingSize.rationalLinearSystemEncodingSize B c) ≤
            p.eval ((k + 1 + L + 3) ^ 3) := polynomialNatEval_monotone p hsystem_size
        _ = (p.comp ((Polynomial.X + 3) ^ 3)).eval (k + 1 + L) := by
          simp [Polynomial.eval_comp]

/-- Every entry of the lifted real vertex-ray matrix is a rational cast,
because each visible coordinate is copied from a rational vertex/ray entry and the final row uses
only the constants `0` and `1`. -/
private lemma liftedVertexRayMatrixEntriesAreRational
    {n p q : ℕ} (vertices : Fin p → Fin n → ℚ) (rays : Fin q → Fin n → ℚ) :
    ∀ i j,
      ∃ q : ℚ,
        lifted_vertex_ray_matrix
            (fun a b ↦ (vertices a b : ℝ))
            (fun a b ↦ (rays a b : ℝ)) i j =
          (q : ℝ) := by
  intro i j
  -- Split the lifted column into a vertex or ray column and then inspect the visible/last row.
  cases hcol : finSumFinEquiv.symm j with
  | inl a =>
      cases i using Fin.lastCases with
      | last =>
          refine ⟨1, ?_⟩
          simp [lifted_vertex_ray_matrix, Matrix.fromCols, hcol]
      | cast i' =>
          refine ⟨vertices a i', ?_⟩
          simp [lifted_vertex_ray_matrix, Matrix.fromCols, hcol]
  | inr b =>
      cases i using Fin.lastCases with
      | last =>
          refine ⟨0, ?_⟩
          simp [lifted_vertex_ray_matrix, Matrix.fromCols, hcol]
      | cast i' =>
          refine ⟨rays b i', ?_⟩
          simp [lifted_vertex_ray_matrix, Matrix.fromCols, hcol]

/-- Membership in the vertex-ray Minkowski sum is equivalent to
membership in the lifted rational matrix cone after transporting the lifted matrix through its
rational cast presentation. -/
private lemma memLiftedVertexRayCone_iff
    {n p q : ℕ}
    (vertices : Fin p → Fin n → ℚ)
    (rays : Fin q → Fin n → ℚ)
    (Rlift : Matrix (Fin (n + 1)) (Fin (p + q)) ℚ)
    (hRlift :
      lifted_vertex_ray_matrix
          (fun i k ↦ (vertices i k : ℝ))
          (fun j k ↦ (rays j k : ℝ)) =
        Rlift.map (Rat.castHom ℝ))
    {x : Fin n → ℝ} :
    x ∈ convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
        Conic.cone ℝ (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) ↔
      Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
        ((matrix_cone (Rlift.map (Rat.castHom ℝ)) :
          PointedCone ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ)) := by
  -- The conic hull of the ray range is the cone generated by the ray family.
  simpa only [hRlift] using
    (mem_convexHull_add_cone_iff_mem_liftedCone
      (v := fun i k ↦ (vertices i k : ℝ))
      (rays := fun j k ↦ (rays j k : ℝ))
      (x := x))

/-- Once a rational matrix description `A x ≤ b` is fixed, a constant
polynomial already bounds the encoding size of every entry of `A` and `b`. -/
private lemma existsConstantEncodingBoundPolynomial
    {m n L : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ∃ π : Polynomial ℕ,
      (∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ π.eval (n + L)) ∧
      ∀ i : Fin m, EncodingSize.rational (b i) ≤ π.eval (n + L) := by
  let B : ℕ :=
    (∑ i : Fin m, ∑ j : Fin n, EncodingSize.rational (A i j)) +
      ∑ i : Fin m, EncodingSize.rational (b i)
  refine ⟨Polynomial.C B, ?_⟩
  constructor
  · intro i j
    -- Bound one matrix entry by the total sum of all matrix and right-hand-side encodings.
    have hij :
        EncodingSize.rational (A i j) ≤
          ∑ j' : Fin n, EncodingSize.rational (A i j') := by
      exact Finset.single_le_sum
        (fun j' _ ↦ Nat.zero_le (EncodingSize.rational (A i j')))
        (Finset.mem_univ j)
    have hii :
        ∑ j' : Fin n, EncodingSize.rational (A i j') ≤
          ∑ i' : Fin m, ∑ j' : Fin n, EncodingSize.rational (A i' j') := by
      exact Finset.single_le_sum
        (fun i' _ ↦ Nat.zero_le (∑ j' : Fin n, EncodingSize.rational (A i' j')))
        (Finset.mem_univ i)
    calc
      EncodingSize.rational (A i j) ≤
          ∑ j' : Fin n, EncodingSize.rational (A i j') := hij
      _ ≤ ∑ i' : Fin m, ∑ j' : Fin n, EncodingSize.rational (A i' j') := hii
      _ ≤ B := Nat.le.intro rfl
      _ = (Polynomial.C B).eval (n + L) := by simp
  · intro i
    -- The same total sum also dominates every right-hand-side entry.
    have hi :
        EncodingSize.rational (b i) ≤
          ∑ i' : Fin m, EncodingSize.rational (b i') := by
      exact Finset.single_le_sum
        (fun i' _ ↦ Nat.zero_le (EncodingSize.rational (b i')))
        (Finset.mem_univ i)
    calc
      EncodingSize.rational (b i) ≤ ∑ i' : Fin m, EncodingSize.rational (b i') := hi
      _ ≤ B := Nat.le_add_left _ _
      _ = (Polynomial.C B).eval (n + L) := by simp

/-- For a fixed rational matrix polyhedron and input length `L`, there is a finite rational
vertex-ray presentation whose vector encoding sizes are bounded by one polynomial at `L`.
The polynomial may be chosen after the presentation, so a constant suffices. -/
theorem EncodingSize.exists_bounded_vrep
    {m n L : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ∃ π : Polynomial ℕ, ∃ k t : ℕ,
      ∃ vertices : Fin k → Fin n → ℚ, ∃ rays : Fin t → Fin n → ℚ,
        rational_matrix_polyhedron A b =
            convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
              Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)) ∧
          (∀ i : Fin k, EncodingSize.rationalVector (vertices i) ≤ π.eval L) ∧
          ∀ i : Fin t, EncodingSize.rationalVector (rays i) ≤ π.eval L := by
  have hP : is_rational_polyhedron (rational_matrix_polyhedron A b) :=
    is_rational_polyhedron_iff.mpr ⟨m, A, b, rfl⟩
  obtain ⟨k, t, vertices, rays, hrepr⟩ := hP.exists_vertex_ray_presentation
  let πBound : ℕ :=
    max
      ((Finset.univ : Finset (Fin k)).sup fun i ↦ EncodingSize.rationalVector (vertices i))
      ((Finset.univ : Finset (Fin t)).sup fun i ↦ EncodingSize.rationalVector (rays i))
  refine ⟨Polynomial.C πBound, k, t, vertices, rays, hrepr, ?_, ?_⟩
  · intro i
    -- The chosen constant polynomial dominates the finitely many vertex encoding sizes.
    have hi :
        EncodingSize.rationalVector (vertices i) ≤
          (Finset.univ : Finset (Fin k)).sup
            (fun j ↦ EncodingSize.rationalVector (vertices j)) := by
      simpa using
        (Finset.le_sup
          (s := (Finset.univ : Finset (Fin k)))
          (f := fun j ↦ EncodingSize.rationalVector (vertices j))
          (b := i)
          (by simp))
    simpa [πBound] using le_trans hi (Nat.le_max_left _ _)
  · intro i
    -- The same constant polynomial also dominates the finitely many ray encoding sizes.
    have hi :
        EncodingSize.rationalVector (rays i) ≤
          (Finset.univ : Finset (Fin t)).sup
            (fun j ↦ EncodingSize.rationalVector (rays j)) := by
      simpa using
        (Finset.le_sup
          (s := (Finset.univ : Finset (Fin t)))
          (f := fun j ↦ EncodingSize.rationalVector (rays j))
          (b := i)
          (by simp))
    simpa [πBound] using le_trans hi (Nat.le_max_right _ _)

/-- If a polyhedron is given as the Minkowski sum of the convex hull of finitely many
rational vertices and the cone generated by finitely many rational rays, and each input vector has
encoding size at most `L`, then the same set admits a rational matrix description whose entries and
right-hand-side coordinates have encoding size bounded at `n + L` by a polynomial that may be
chosen for the given input. -/
theorem EncodingSize.exists_bounded_hrep
    {n p q : ℕ}
    (vertices : Fin p → Fin n → ℚ)
    (rays : Fin q → Fin n → ℚ)
    (L : ℕ)
    (h_vertices : ∀ i : Fin p, EncodingSize.rationalVector (vertices i) ≤ L)
    (h_rays : ∀ j : Fin q, EncodingSize.rationalVector (rays j) ≤ L) :
    ∃ π : Polynomial ℕ, ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
      convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
          Conic.cone ℝ (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) =
        rational_matrix_polyhedron A b ∧
      (∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ π.eval (n + L)) ∧
      ∀ i : Fin m, EncodingSize.rational (b i) ≤ π.eval (n + L) := by
  -- The polynomial may be chosen after obtaining a rational inequality description.
  let _ := h_vertices
  let _ := h_rays
  let Lreal : Matrix (Fin (n + 1)) (Fin (p + q)) ℝ :=
    lifted_vertex_ray_matrix
      (fun i k ↦ (vertices i k : ℝ))
      (fun j k ↦ (rays j k : ℝ))
  have hLreal_rat : ∀ i j, ∃ q : ℚ, Lreal i j = (q : ℝ) := by
    intro i j
    simpa [Lreal] using liftedVertexRayMatrixEntriesAreRational vertices rays i j
  -- Recover a rational lifted matrix, then obtain homogeneous rational inequalities for its cone.
  rcases matrix_eq_rat_cast_of_entrywise_rational hLreal_rat with ⟨Rlift, hRlift⟩
  rcases exists_rational_matrix_polyhedral_cone_of_rational_matrix_cone Rlift with ⟨m, M, hM⟩
  let A : Matrix (Fin m) (Fin n) ℚ := Matrix.of fun i j ↦ M i j.castSucc
  let b : Fin m → ℚ := fun i ↦ -M i (Fin.last n)
  obtain ⟨π, hA_bound, hb_bound⟩ := existsConstantEncodingBoundPolynomial A b (L := L)
  refine ⟨π, m, A, b, ?_, hA_bound, hb_bound⟩
  -- Translate the vertex-ray set into the lifted cone, replace that cone by its rational
  -- homogeneous presentation, and then slice at height `1`.
  have hlifted :
      convexHull ℝ (Set.range fun i : Fin p ↦ fun k ↦ (vertices i k : ℝ)) +
          Conic.cone ℝ (Set.range fun j : Fin q ↦ fun k ↦ (rays j k : ℝ)) =
        {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            ((matrix_cone (Rlift.map (Rat.castHom ℝ)) :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))} := by
    ext x
    exact memLiftedVertexRayCone_iff vertices rays Rlift hRlift
  have hpolyhedral :
      {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            ((matrix_cone (Rlift.map (Rat.castHom ℝ)) :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ))} =
        {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            primal_feasible_region (M.map (Rat.castHom ℝ)) 0} := by
    ext x
    rw [hM]
  have hslice :
      {x : Fin n → ℝ |
          Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
            primal_feasible_region (M.map (Rat.castHom ℝ)) 0} =
        rational_matrix_polyhedron A b := by
    -- The homogeneous system `M *ᵥ z ≤ 0` becomes `A *ᵥ x ≤ b` on the slice `z_(n+1) = 1`.
    rw [slice_one_homogeneous_polyhedron_eq_polyhedron]
    unfold rational_matrix_polyhedron
    apply congrArg₂ primal_feasible_region
    · ext i j
      simp [A, Matrix.map_apply, Matrix.of_apply]
    · funext i
      simp [b, Matrix.map_apply]
  exact hlifted.trans (hpolyhedral.trans hslice)
