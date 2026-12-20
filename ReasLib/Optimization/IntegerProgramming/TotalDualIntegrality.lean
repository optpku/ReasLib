/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.HilbertBasis
public import ReasLib.Geometry.Convex.Cone.HilbertBasis.Scaling
public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints
public import ReasLib.Optimization.IntegerProgramming.Integral
public import ReasLib.Optimization.IntegerProgramming.IntegralPresentation
public import ReasLib.Optimization.MixedInteger
import ReasLib.Geometry.Convex.Cone.Hull
import ReasLib.Optimization.Farkas.Rational
import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron
import all ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.LinearProgramming.Duality
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total dual integrality

A rational inequality system is totally dual integral if every integral objective
with an attained primal maximum has an integral dual optimum. This property is
equivalent to the rows tight on each nonempty face forming a rational Hilbert basis.
With an integral right-hand side, total dual integrality implies integrality of
the feasible polyhedron. Dividing a rational system by a suitable positive integer
gives a totally dual integral system. Every rational polyhedron also admits a totally
dual integral description with an integer matrix, and an integral rational
polyhedron admits one with an integer right-hand side as well.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

open scoped BigOperators Classical Matrix

namespace LinearProgramming

variable {m n : ℕ}

/-- The dual feasible region for a rational inequality system with matrix `A` and
integral objective `c`, after casting to `ℝ`. -/
abbrev rational_dual_feasible_region
    (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin n → ℤ) : Set (Fin m → ℝ) :=
  dual_feasible_region (A.map (Rat.castHom ℝ)) (fun j ↦ (c j : ℝ))

/-- Membership in the rational dual feasible region is the equation `y A = c` after
casting to `ℝ`, together with coordinatewise nonnegativity. -/
theorem mem_rational_dual_feasible_region_iff
    {A : Matrix (Fin m) (Fin n) ℚ} {c : Fin n → ℤ} {y : Fin m → ℝ} :
    y ∈ rational_dual_feasible_region A c ↔
      y ᵥ* (A.map (Rat.castHom ℝ)) = (fun j ↦ (c j : ℝ)) ∧ 0 ≤ y :=
  mem_dual_feasible_region_iff (A.map (Rat.castHom ℝ)) (fun j ↦ (c j : ℝ)) y

/-- The primal linear program maximizing `c ⬝ᵥ x` over `A x ≤ b` has a finite optimum
when some feasible point attains the greatest objective value. -/
@[expose] def rational_primal_has_finite_optimum
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℤ) : Prop :=
  ∃ xStar ∈ rational_matrix_polyhedron A b,
    IsGreatest
      ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
        rational_matrix_polyhedron A b)
      ((fun j ↦ (c j : ℝ)) ⬝ᵥ xStar)

/-- The dual linear program has an integral optimal solution when some feasible dual point
in `integerVectors m` attains the least dual objective value. -/
@[expose] def rational_dual_has_integral_optimal_solution
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℤ) : Prop :=
  ∃ yStar ∈ rational_dual_feasible_region A c,
    yStar ∈ integerVectors m ∧
      IsLeast
        ((fun y : Fin m → ℝ ↦ y ⬝ᵥ (fun i ↦ (b i : ℝ))) ''
          rational_dual_feasible_region A c)
        (yStar ⬝ᵥ (fun i ↦ (b i : ℝ)))

/-- A rational system is totally dual integral when every integral objective with an
attained primal maximum has an integral dual optimum. -/
@[expose] def totally_dual_integral
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Prop :=
  ∀ c : Fin n → ℤ,
    rational_primal_has_finite_optimum A b c →
      rational_dual_has_integral_optimal_solution A b c

/-- A finite primal optimum is a greatest objective value attained at a feasible point. -/
theorem rational_primal_has_finite_optimum_iff
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℤ) :
    rational_primal_has_finite_optimum A b c ↔
      ∃ xStar ∈ rational_matrix_polyhedron A b,
        IsGreatest
          ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
            rational_matrix_polyhedron A b)
          ((fun j ↦ (c j : ℝ)) ⬝ᵥ xStar) :=
  Iff.rfl

/-- An integral dual optimum is a feasible lattice point attaining the least dual objective value. -/
theorem rational_dual_has_integral_optimal_solution_iff
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℤ) :
    rational_dual_has_integral_optimal_solution A b c ↔
      ∃ yStar ∈ rational_dual_feasible_region A c,
        yStar ∈ integerVectors m ∧
          IsLeast
            ((fun y : Fin m → ℝ ↦ y ⬝ᵥ (fun i ↦ (b i : ℝ))) ''
              rational_dual_feasible_region A c)
            (yStar ⬝ᵥ (fun i ↦ (b i : ℝ))) :=
  Iff.rfl

/-- Total dual integrality is the existence of an integral dual minimum for each integral
objective whose primal maximum is attained. -/
theorem totally_dual_integral_iff
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    totally_dual_integral A b ↔
      ∀ c : Fin n → ℤ,
        rational_primal_has_finite_optimum A b c →
          rational_dual_has_integral_optimal_solution A b c :=
  Iff.rfl

/-- A polyhedron presented by a rational matrix and a rational right-hand side is rational. -/
private lemma rationalMatrixPolyhedronIsRational
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    is_rational_polyhedron (rational_matrix_polyhedron A b) := by
  -- Use the displayed matrix and right-hand side as the required rational presentation.
  rw [is_rational_polyhedron_iff]
  exact ⟨m, A, b, rfl⟩

/-- The attained primal maximum and dual minimum of the same linear program are equal. -/
private lemma primalDualOptimalValuesEq
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {p d : ℝ}
    (hp : IsGreatest (primal_objective_values A b c) p)
    (hd : IsLeast (dual_objective_values A b c) d) :
    p = d := by
  -- Attainment supplies the nonemptiness hypotheses required by strong duality.
  have hPrimalNonempty : Set.Nonempty (primal_feasible_region A b) := by
    rcases hp.1 with ⟨x, hx, hxp⟩
    exact ⟨x, hx⟩
  have hDualNonempty : Set.Nonempty (dual_feasible_region A c) := by
    rcases hd.1 with ⟨y, hy, hyd⟩
    exact ⟨y, hy⟩
  have hOptimalValues :=
    linear_programming_duality_optimal_value_eq A b c hPrimalNonempty hDualNonempty
  -- Replace each attained value by the corresponding supremum or infimum.
  calc
    p = sSup (primal_objective_values A b c) := hp.csSup_eq.symm
    _ = sInf (dual_objective_values A b c) := hOptimalValues
    _ = d := hd.csInf_eq

/-- The dot product of two integer-valued real vectors is the real cast of an integer. -/
private lemma integerVectorDotProductIsInteger
    {x y : Fin n → ℝ}
    (hx : x ∈ integerVectors n)
    (hy : y ∈ integerVectors n) :
    ∃ k : ℤ, x ⬝ᵥ y = (k : ℝ) := by
  -- Choose integer representatives coordinatewise and sum their integer products.
  rcases mem_integerVectors_iff.mp hx with ⟨a, rfl⟩
  rcases mem_integerVectors_iff.mp hy with ⟨b, rfl⟩
  refine ⟨∑ i, a i * b i, ?_⟩
  simp [dotProduct, Function.comp_apply]

/-- If a finite rational system `A x ≤ b` is totally dual integral and its right-hand side
`b` is integral, the polyhedron of real solutions is integral. -/
theorem is_integral_of_totally_dual_integral
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℤ)
    (hTDI : totally_dual_integral A (Int.cast ∘ b)) :
    ReasLib.Optimization.IntegerProgramming.is_integral
      (rational_matrix_polyhedron A (Int.cast ∘ b)) := by
  -- It suffices to show that every attained maximum of an integral objective is an integer.
  have hRational :
      is_rational_polyhedron (rational_matrix_polyhedron A (Int.cast ∘ b)) :=
    rationalMatrixPolyhedronIsRational A (Int.cast ∘ b)
  rw [rational_polyhedron_is_integral_iff_integral_linear_maxima_are_integer
    (rational_matrix_polyhedron A (Int.cast ∘ b)) hRational]
  intro c z hzGreatest
  rcases hzGreatest.1 with ⟨xStar, hxStar, hxStarValue⟩
  have hPrimalFinite : rational_primal_has_finite_optimum A (Int.cast ∘ b) c := by
    rw [rational_primal_has_finite_optimum_iff]
    refine ⟨xStar, hxStar, ?_⟩
    -- The supplied maximum is attained at the extracted feasible point.
    simpa only [Function.comp_apply, ← hxStarValue] using! hzGreatest
  have hDual := hTDI c hPrimalFinite
  rw [rational_dual_has_integral_optimal_solution_iff] at hDual
  rcases hDual with ⟨yStar, hyStar, hyStarInteger, hyStarLeast⟩
  let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.castHom ℝ)
  let bReal : Fin m → ℝ := fun i ↦ (((Int.cast ∘ b) i : ℚ) : ℝ)
  let cReal : Fin n → ℝ := Int.cast ∘ c
  have hzCanonical : IsGreatest (primal_objective_values AReal bReal cReal) z := by
    -- Identify the rational feasible set with the primal region after casting.
    simpa only [AReal, bReal, cReal, primal_objective_values, rational_matrix_polyhedron,
      Function.comp_apply] using hzGreatest
  have hyCanonical :
      IsLeast (dual_objective_values AReal bReal cReal) (yStar ⬝ᵥ bReal) := by
    -- Identify the rational dual feasible set with the dual region after casting.
    simpa only [AReal, bReal, cReal, dual_objective_values, rational_dual_feasible_region,
      Function.comp_apply] using! hyStarLeast
  have hzDual : z = yStar ⬝ᵥ bReal :=
    primalDualOptimalValuesEq AReal bReal cReal hzCanonical hyCanonical
  have hbInteger : bReal ∈ integerVectors m := by
    -- The twice-cast rational right-hand side is still the original integral vector.
    rw [mem_integerVectors_iff]
    refine ⟨b, ?_⟩
    funext i
    simp [bReal, Function.comp_apply]
  rcases integerVectorDotProductIsInteger hyStarInteger hbInteger with ⟨k, hk⟩
  -- Strong duality identifies the primal maximum with this integral dot product.
  exact ⟨k, hzDual.trans hk⟩

/-- The optimal equality face of a finite attained linear maximum is a
nonempty extreme face. -/
private lemma optimal_face_is_extreme
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (cR : Fin n → ℝ)
    {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ rational_matrix_polyhedron A b)
    (hopt :
      IsGreatest
        ((fun x : Fin n → ℝ ↦ cR ⬝ᵥ x) '' rational_matrix_polyhedron A b)
        (cR ⬝ᵥ xStar)) :
    let F := face_set (rational_matrix_polyhedron A b) cR (cR ⬝ᵥ xStar)
    F.Nonempty ∧ IsExtreme ℝ (rational_matrix_polyhedron A b) F := by
  dsimp
  have hvalid : is_valid_inequality (rational_matrix_polyhedron A b) cR (cR ⬝ᵥ xStar) := by
    apply is_valid_inequality_iff.mpr
    intro x hxP
    exact hopt.2 ⟨x, hxP, rfl⟩
  have hxStar_face :
      xStar ∈ face_set (rational_matrix_polyhedron A b) cR (cR ⬝ᵥ xStar) := by
    exact (mem_face_set_iff).2 ⟨hxStar, rfl⟩
  have hface_exposed :
      IsExposed ℝ
        (rational_matrix_polyhedron A b)
        (face_set (rational_matrix_polyhedron A b) cR (cR ⬝ᵥ xStar)) := by
    exact isExposed_face_set_of_valid_inequality hvalid
  refine ⟨⟨xStar, hxStar_face⟩, ?_⟩
  exact hface_exposed.isExtreme

/-- Under nonnegativity, a coordinate outside the active-row set must
vanish once every positive coordinate is active. -/
private lemma dual_coordinate_eq_zero_of_not_active
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (F : Set (Fin n → ℝ))
    {y : Fin m → ℝ}
    (hy_nonneg : 0 ≤ y)
    (hsupport :
      ∀ ⦃i : Fin m⦄, 0 < y i → i ∈ RationalMatrixPolyhedron.activeRowIndices A b F)
    {i : Fin m}
    (hi : i ∉ RationalMatrixPolyhedron.activeRowIndices A b F) :
    y i = 0 := by
  -- Inactive coordinates cannot be positive, so nonnegativity collapses them to zero.
  have hnot_pos : ¬ 0 < y i := by
    intro hpos
    exact hi (hsupport hpos)
  exact le_antisymm (le_of_not_gt hnot_pos) (hy_nonneg i)

private lemma activeRows_real_vecMul_apply
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Set (Fin n → ℝ))
    (y : RationalMatrixPolyhedron.activeRowIndices A b F → ℝ) (j : Fin n) :
    (y ᵥ* Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j =
      ∑ i, y i * (RationalMatrixPolyhedron.activeRows A b F i j : ℝ) :=
  rfl

/-- After reindexing the active-row subtype by `Fin`, the real active-row
vecMul becomes the canonical finite sum over that enumeration. -/
private lemma active_rows_real_vecMul_coordinate_eq_equivFin_sum
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (F : Set (Fin n → ℝ)) :
    let α := RationalMatrixPolyhedron.activeRowIndices A b F
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    ∀ (yF : α → ℝ) (j : Fin n),
      ((yF ᵥ* Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) =
        ∑ k : Fin (Fintype.card α), yF (e.symm k) *
          (((RationalMatrixPolyhedron.activeRows A b F) (e.symm k) j : ℚ) : ℝ) := by
  intro α e yF j
  -- Expand the subtype-indexed vecMul and transport the sum to the canonical `Fin` enumeration.
  calc
    ((yF ᵥ* Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j)
        = ∑ i : α, yF i *
            (((RationalMatrixPolyhedron.activeRows A b F) i j : ℚ) : ℝ) := by
            exact activeRows_real_vecMul_apply A b F yF j
    _ = ∑ k : Fin (Fintype.card α), yF (e.symm k) *
          (((RationalMatrixPolyhedron.activeRows A b F) (e.symm k) j : ℚ) : ℝ) := by
          exact Fintype.sum_equiv e
            (fun i : α ↦ yF i *
              (((RationalMatrixPolyhedron.activeRows A b F) i j : ℚ) : ℝ))
            (fun k : Fin (Fintype.card α) ↦ yF (e.symm k) *
              (((RationalMatrixPolyhedron.activeRows A b F) (e.symm k) j : ℚ) : ℝ))
            (fun i ↦ by simp)

/-- Once inactive dual coordinates vanish, the full dual row equation
collapses to the active-row subsystem. -/
private lemma full_dual_row_eq_active_rows_reindexed_of_zero_off_active
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (F : Set (Fin n → ℝ)) :
    let α := RationalMatrixPolyhedron.activeRowIndices A b F
    ∀ {y : Fin m → ℝ}
      (hzero : ∀ i : Fin m, i ∉ α → y i = 0) (j : Fin n),
      ((y ᵥ* (A.map (Rat.castHom ℝ))) j) =
        (((fun i : α ↦ y i.1) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
  intro α y hzero j
  have hfull :
      ((y ᵥ* (A.map (Rat.castHom ℝ))) j) =
        ∑ i : Fin m, y i * (((A i j : ℚ) : ℝ)) := by
    -- Expand the full-row vecMul coordinate into a finite sum over all rows.
    simp [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply]
  have hfilter :
      Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
        (fun i ↦ y i * (((A i j : ℚ) : ℝ))) =
        ∑ i : Fin m, y i * (((A i j : ℚ) : ℝ)) := by
    -- Inactive rows contribute `0`, so the full sum collapses to the active filter.
    exact Finset.sum_filter_of_ne (s := Finset.univ)
      (f := fun i : Fin m ↦ y i * (((A i j : ℚ) : ℝ)))
      (p := fun i : Fin m ↦ i ∈ α) <| by
        intro i _ hi_ne
        by_contra hi_active
        have hy_zero : y i = 0 := hzero i hi_active
        apply hi_ne
        simp [hy_zero]
  have hsubtype :
      (∑ i : α, y i.1 * (((A i.1 j : ℚ) : ℝ))) =
        Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
          (fun i ↦ y i * (((A i j : ℚ) : ℝ))) := by
    -- Rewrite the filtered active-row sum as a sum over the active-row subtype itself.
    simpa using
      (Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m ↦ i ∈ α)
        (f := fun i : Fin m ↦ y i * (((A i j : ℚ) : ℝ))))
  have hactive :
      (((fun i : α ↦ y i.1) ᵥ*
        Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) =
        ∑ i : α, y i.1 * (((A i.1 j : ℚ) : ℝ)) := by
    -- Expanding the active-row vecMul gives the subtype-indexed sum directly.
    rfl
  have hcollapse :
      ((y ᵥ* (A.map (Rat.castHom ℝ))) j) =
        (((fun i : α ↦ y i.1) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
    calc
      ((y ᵥ* (A.map (Rat.castHom ℝ))) j)
          = ∑ i : Fin m, y i * (((A i j : ℚ) : ℝ)) := hfull
      _ = Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
            (fun i ↦ y i * (((A i j : ℚ) : ℝ))) := hfilter.symm
      _ = ∑ i : α, y i.1 * (((A i.1 j : ℚ) : ℝ)) := hsubtype.symm
      _ = (((fun i : α ↦ y i.1) ᵥ*
            Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := hactive.symm
  exact hcollapse

/-- A dual multiplier whose positive support is active on `F` restricts
to a real nonnegative solution on the active-row system of `F`. -/
private lemma restricted_real_solution_on_active_rows
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {y : Fin m → ℝ}
    (hy : y ∈ rational_dual_feasible_region A c)
    (hsupport :
      ∀ ⦃i : Fin m⦄, 0 < y i → i ∈ RationalMatrixPolyhedron.activeRowIndices A b F) :
    ∃ yF : RationalMatrixPolyhedron.activeRowIndices A b F → ℝ,
      yF ᵥ* Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
          (fun j ↦ (c j : ℝ)) ∧
        0 ≤ yF := by
  rcases (mem_rational_dual_feasible_region_iff.mp hy) with ⟨hy_row, hy_nonneg⟩
  let α := RationalMatrixPolyhedron.activeRowIndices A b F
  let yF : α → ℝ := fun i ↦ y i.1
  refine ⟨yF, ?_, ?_⟩
  · -- Compare the active-row vecMul and the full dual row equation against the same `Fin`-indexed
    -- active-row subsystem after the inactive coordinates are forced to vanish.
    ext j
    have hzero : ∀ i : Fin m, i ∉ α → y i = 0 := by
      intro i hi
      exact dual_coordinate_eq_zero_of_not_active A b F hy_nonneg hsupport hi
    calc
      (yF ᵥ* Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j
          = ((y ᵥ* (A.map (Rat.castHom ℝ))) j) := by
            symm
            simpa [α] using
              (full_dual_row_eq_active_rows_reindexed_of_zero_off_active
                (A := A) (b := b) (F := F) hzero j)
      _ = (c j : ℝ) := congrFun hy_row j
  · -- Restricting a nonnegative full multiplier preserves nonnegativity on the active subsystem.
    change ∀ i, 0 ≤ yF i
    intro i
    simpa [yF] using hy_nonneg i.1

/-- A rational nonnegative solution to the active-row system gives cone
membership of the objective vector in the rational cone of the active rows. -/
private lemma mem_hull_active_rows_of_nonnegative_solution
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {q : RationalMatrixPolyhedron.activeRowIndices A b F → ℚ}
    (hq_row :
      q ᵥ* RationalMatrixPolyhedron.activeRows A b F = fun j ↦ (c j : ℚ))
    (hq_nonneg : 0 ≤ q) :
    (fun j ↦ (c j : ℚ)) ∈
      (PointedCone.hull ℚ (Set.range (RationalMatrixPolyhedron.activeRows A b F)) :
        Set (Fin n → ℚ)) := by
  refine PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mpr ⟨q, hq_nonneg, ?_⟩
  ext j
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (congrFun hq_row j).symm

/-- If a dual-feasible vector attains the same objective value on every
point of a face, then every positive dual coordinate comes from a row active along the whole face.
-/
private lemma positive_dual_support_subset_activeRowIndices
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {y : Fin m → ℝ}
    (hy : y ∈ rational_dual_feasible_region A c)
    (hF_subset : F ⊆ rational_matrix_polyhedron A b)
    (hvalue :
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ F →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x = y ⬝ᵥ (fun i ↦ (b i : ℝ))) :
    ∀ ⦃i : Fin m⦄, 0 < y i → i ∈ RationalMatrixPolyhedron.activeRowIndices A b F := by
  rcases (mem_rational_dual_feasible_region_iff.mp hy) with ⟨hy_row, hy_nonneg⟩
  intro i hi x hxF
  have hxP : x ∈ rational_matrix_polyhedron A b := hF_subset hxF
  have hx_feas :
      (A.map (Rat.castHom ℝ)) *ᵥ x ≤ fun k ↦ (b k : ℝ) :=
    (mem_rational_matrix_polyhedron A b x).mp hxP
  -- Compare the primal and dual values at `x`; equality forces the weighted slack sum to vanish.
  have hslack_dot_zero :
      y ⬝ᵥ ((fun k ↦ (b k : ℝ)) - (A.map (Rat.castHom ℝ)) *ᵥ x) = 0 := by
    calc
      y ⬝ᵥ ((fun k ↦ (b k : ℝ)) - (A.map (Rat.castHom ℝ)) *ᵥ x)
          = y ⬝ᵥ (fun k ↦ (b k : ℝ)) -
              y ⬝ᵥ ((A.map (Rat.castHom ℝ)) *ᵥ x) := by
              rw [dotProduct_sub]
      _ = y ⬝ᵥ (fun k ↦ (b k : ℝ)) - (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
            rw [Matrix.dotProduct_mulVec, hy_row]
      _ = 0 := by
            calc
              y ⬝ᵥ (fun k ↦ (b k : ℝ)) - (fun j ↦ (c j : ℝ)) ⬝ᵥ x
                  = y ⬝ᵥ (fun k ↦ (b k : ℝ)) - (y ⬝ᵥ (fun i ↦ (b i : ℝ))) := by
                      rw [← hvalue hxF]
              _ = 0 := by ring
  have hsum_zero :
      ∑ k : Fin m, y k * (((fun t ↦ (b t : ℝ)) - (A.map (Rat.castHom ℝ)) *ᵥ x) k) = 0 := by
    simpa [dotProduct] using hslack_dot_zero
  have hterm_zero :
      y i * (((fun t ↦ (b t : ℝ)) - (A.map (Rat.castHom ℝ)) *ᵥ x) i) = 0 := by
    have hzero_on_univ :
        ∀ k ∈ (Finset.univ : Finset (Fin m)),
          y k * (((fun t ↦ (b t : ℝ)) - (A.map (Rat.castHom ℝ)) *ᵥ x) k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hy_nonneg k) (sub_nonneg.mpr (hx_feas k)))).1 hsum_zero
    exact hzero_on_univ i (Finset.mem_univ i)
  have hslack_zero :
      ((fun t ↦ (b t : ℝ)) - (A.map (Rat.castHom ℝ)) *ᵥ x) i = 0 := by
    exact (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt hi)
  exact (sub_eq_zero.mp hslack_zero).symm

/-- Casting a natural-valued `Finsupp` combination of active rows to
`ℝ` gives the corresponding active-row dual equation. -/
private lemma active_rows_real_vecMul_eq_of_nat_finsupp_sum
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {u : RationalMatrixPolyhedron.activeRowIndices A b F →₀ ℕ}
    (hu :
      (fun j ↦ (c j : ℚ)) =
        u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i)) :
    (fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ (u i : ℝ)) ᵥ*
        Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
      (fun j ↦ (c j : ℝ)) := by
  -- Evaluate both sides coordinatewise and rewrite the active-row `vecMul` as the same
  -- finite-support sum appearing in the witness `hu`.
  ext j
  have hqj :
      (((fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ (u i : ℚ)) ᵥ*
          RationalMatrixPolyhedron.activeRows A b F) j) = (c j : ℚ) := by
    calc
      (((fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ (u i : ℚ)) ᵥ*
          RationalMatrixPolyhedron.activeRows A b F) j)
          = ∑ i : RationalMatrixPolyhedron.activeRowIndices A b F,
              (u i : ℚ) * RationalMatrixPolyhedron.activeRows A b F i j := by
              simp [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply]
      _ = u.sum
            (fun i k ↦ (k : ℚ) * RationalMatrixPolyhedron.activeRows A b F i j) := by
            symm
            rw [Finsupp.sum_fintype]
            intro i
            simp
      _ = (u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i)) j := by
            simpa [Finsupp.sum, Pi.smul_apply, smul_eq_mul]
      _ = (c j : ℚ) := by
            simpa using (congrFun hu j).symm
  have hqjR :
      ((((fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ (u i : ℚ)) ᵥ*
          RationalMatrixPolyhedron.activeRows A b F) j : ℚ) : ℝ) = (c j : ℝ) := by
    exact_mod_cast hqj
  exact (activeRows_real_vecMul_apply A b F _ j).trans (by
    simpa [Matrix.vecMul, dotProduct] using hqjR)

/-- A vector supported on the active rows has the same dual objective
whether computed in the full row space or on the active-row subtype. -/
private lemma zero_extension_dotProduct_eq_subtype
    (α : Set (Fin m))
    {y w : Fin m → ℝ}
    (hzero : ∀ i : Fin m, i ∉ α → y i = 0) :
    y ⬝ᵥ w = (fun i : α ↦ y i.1) ⬝ᵥ (fun i : α ↦ w i.1) := by
  have hfilter :
      Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α)) (fun i ↦ y i * w i) =
        ∑ i : Fin m, y i * w i := by
    -- Inactive rows contribute zero, so the full dot product collapses to the active filter.
    exact Finset.sum_filter_of_ne (s := Finset.univ)
      (f := fun i : Fin m ↦ y i * w i)
      (p := fun i : Fin m ↦ i ∈ α) <| by
        intro i _ hi_ne
        by_contra hi_active
        have hy_zero : y i = 0 := hzero i hi_active
        apply hi_ne
        simp [hy_zero]
  have hsubtype :
      (∑ i : α, y i.1 * w i.1) =
        Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
          (fun i ↦ y i * w i) := by
    -- Rewrite the active filter as a sum over the active-row subtype itself.
    simpa using
      (Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m ↦ i ∈ α)
        (f := fun i : Fin m ↦ y i * w i))
  have hdot :
      Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
        (fun i ↦ y i * w i) =
      (fun i : α ↦ y i.1) ⬝ᵥ (fun i : α ↦ w i.1) := by
    simpa [dotProduct] using hsubtype.symm
  have hfull :
      y ⬝ᵥ w =
        Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
          (fun i ↦ y i * w i) := by
    calc
      y ⬝ᵥ w = ∑ i : Fin m, y i * w i := by
        simp [dotProduct]
      _ = Finset.sum (Finset.univ.filter (fun i : Fin m ↦ i ∈ α))
            (fun i ↦ y i * w i) := hfilter.symm
  exact hfull.trans hdot

/-- Zero-extending an active-row natural combination produces the full
dual row equation. -/
private lemma zero_extension_row_eq_of_active_finsupp_sum
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {u : RationalMatrixPolyhedron.activeRowIndices A b F →₀ ℕ}
    {yStar : Fin m → ℝ}
    (hzero :
      ∀ i : Fin m,
        i ∉ RationalMatrixPolyhedron.activeRowIndices A b F → yStar i = 0)
    (hyStar_restrict :
      (fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ yStar i.1) =
        fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ (u i : ℝ))
    (hu :
      (fun j ↦ (c j : ℚ)) =
        u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i)) :
    yStar ᵥ* (A.map (Rat.castHom ℝ)) = (fun j ↦ (c j : ℝ)) := by
  let α := RationalMatrixPolyhedron.activeRowIndices A b F
  have hactive_row :
      (fun i : α ↦ (u i : ℝ)) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
        (fun j ↦ (c j : ℝ)) := by
    simpa [α] using active_rows_real_vecMul_eq_of_nat_finsupp_sum
      (A := A) (b := b) (c := c) (F := F) hu
  -- Collapse the full-row equation to the active subsystem and then use the casted witness `hu`.
  ext j
  calc
    ((yStar ᵥ* (A.map (Rat.castHom ℝ))) j)
        = (((fun i : α ↦ yStar i.1) ᵥ*
            Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
            simpa [α] using
              (full_dual_row_eq_active_rows_reindexed_of_zero_off_active
                (A := A) (b := b) (F := F) (by
                  simpa [α] using hzero) j)
    _ = (((fun i : α ↦ (u i : ℝ)) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
          rw [hyStar_restrict]
    _ = (c j : ℝ) := congrFun hactive_row j

/-- The zero extension of an active-row natural combination has dual
objective equal to the face value at any point of the face. -/
private lemma zero_extension_dual_objective_eq_face_value
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {xStar : Fin n → ℝ}
    (hxStarF : xStar ∈ F)
    {u : RationalMatrixPolyhedron.activeRowIndices A b F →₀ ℕ}
    {yStar : Fin m → ℝ}
    (hzero :
      ∀ i : Fin m,
        i ∉ RationalMatrixPolyhedron.activeRowIndices A b F → yStar i = 0)
    (hyStar_restrict :
      (fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ yStar i.1) =
        fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ (u i : ℝ))
    (hu :
      (fun j ↦ (c j : ℚ)) =
        u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i)) :
    yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) = (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar := by
  let α := RationalMatrixPolyhedron.activeRowIndices A b F
  have hactive_rows_eval :
      (Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) *ᵥ xStar =
        (fun i : α ↦ (b i.1 : ℝ)) := by
    simpa [α] using RationalMatrixPolyhedron.activeRows_mulVec_eq (A := A) (b := b) (F := F) hxStarF
  have hactive_row :
      (fun i : α ↦ (u i : ℝ)) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
        (fun j ↦ (c j : ℝ)) := by
    simpa [α] using active_rows_real_vecMul_eq_of_nat_finsupp_sum
      (A := A) (b := b) (c := c) (F := F) hu
  -- Rewrite the full dual objective to the active subtype, evaluate the active rows on `xStar`,
  -- and finish with the casted active-row equation.
  calc
    yStar ⬝ᵥ (fun i ↦ (b i : ℝ))
        = (fun i : α ↦ yStar i.1) ⬝ᵥ (fun i : α ↦ (b i.1 : ℝ)) := by
            simpa [α] using
              zero_extension_dotProduct_eq_subtype
                (α := α) (y := yStar) (w := fun i ↦ (b i : ℝ)) (by
                  simpa [α] using hzero)
    _ = (fun i : α ↦ (u i : ℝ)) ⬝ᵥ (fun i : α ↦ (b i.1 : ℝ)) := by
          rw [hyStar_restrict]
    _ = (fun i : α ↦ (u i : ℝ)) ⬝ᵥ
          ((Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) *ᵥ xStar) := by
          rw [hactive_rows_eval]
    _ = (((fun i : α ↦ (u i : ℝ)) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) ⬝ᵥ xStar) := by
          rw [Matrix.dotProduct_mulVec]
    _ = (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar := by
          rw [hactive_row]

/-- An integral active-row combination extends by zero to an integral
optimal solution of the full dual system. -/
private lemma active_row_nat_combination_gives_integral_dual_optimum
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {xStar : Fin n → ℝ}
    (hxStarP : xStar ∈ rational_matrix_polyhedron A b)
    (hxStarF : xStar ∈ F)
    {u : RationalMatrixPolyhedron.activeRowIndices A b F →₀ ℕ}
    (hu :
      (fun j ↦ (c j : ℚ)) =
        u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i)) :
    rational_dual_has_integral_optimal_solution A b c := by
  let α := RationalMatrixPolyhedron.activeRowIndices A b F
  let yStar : Fin m → ℝ := fun i ↦ if hi : i ∈ α then (u ⟨i, hi⟩ : ℝ) else 0
  have hzero : ∀ i : Fin m, i ∉ α → yStar i = 0 := by
    intro i hi
    simp [yStar, hi]
  have hyStar_restrict :
      (fun i : α ↦ yStar i.1) = fun i : α ↦ (u i : ℝ) := by
    -- On an active row, the zero extension reads back the original coefficient.
    funext i
    simp [yStar]
  have hyStar_feasible : yStar ∈ rational_dual_feasible_region A c := by
    -- The zero extension satisfies the full dual row equation and is coordinatewise nonnegative.
    refine (mem_rational_dual_feasible_region_iff).2 ?_
    refine ⟨?_, ?_⟩
    · simpa using zero_extension_row_eq_of_active_finsupp_sum
        (A := A) (b := b) (c := c) (F := F) (yStar := yStar) hzero hyStar_restrict hu
    · intro i
      by_cases hi : i ∈ α
      · simp [yStar, hi]
      · simp [yStar, hi]
  have hyStar_integer : yStar ∈ integerVectors m := by
    -- Every active coordinate is a natural number, while the inactive coordinates are zero.
    rw [mem_integerVectors_iff_forall]
    intro i
    by_cases hi : i ∈ α
    · refine ⟨Int.ofNat (u ⟨i, hi⟩), ?_⟩
      simp [yStar, hi]
    · refine ⟨0, ?_⟩
      simp [yStar, hi]
  have hyStar_value :
      yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) = (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar := by
    -- On the face, the active rows evaluate to `b`, so the zero-extended dual objective matches
    -- the primal objective value at `xStar`.
    simpa using zero_extension_dual_objective_eq_face_value
      (A := A) (b := b) (c := c) (F := F) (xStar := xStar) hxStarF
      (yStar := yStar) hzero hyStar_restrict hu
  refine ⟨yStar, hyStar_feasible, hyStar_integer, ?_⟩
  refine ⟨⟨yStar, hyStar_feasible, rfl⟩, ?_⟩
  intro r hr
  rcases hr with ⟨y, hy_feasible, rfl⟩
  rcases (mem_rational_dual_feasible_region_iff.mp hy_feasible) with ⟨hy_row, hy_nonneg⟩
  have hxStar_primal :
      xStar ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
    simpa [primal_feasible_region, rational_matrix_polyhedron] using hxStarP
  have hy_dual :
      y ∈ dual_feasible_region (A.map (Rat.castHom ℝ)) (fun j ↦ (c j : ℝ)) := by
    exact (mem_dual_feasible_region_iff
      (A.map (Rat.castHom ℝ)) (fun j ↦ (c j : ℝ)) y).2 ⟨hy_row, hy_nonneg⟩
  -- Weak duality gives the lower bound for every feasible dual objective value.
  calc
    yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) = (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar := hyStar_value
    _ ≤ y ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
          exact weak_duality_feasible_pair
            (A := A.map (Rat.castHom ℝ))
            (b := fun i ↦ (b i : ℝ))
            (c := fun j ↦ (c j : ℝ))
            hxStar_primal hy_dual

/-- Cone membership in the active rows can be rewritten as a
nonnegative coefficient function on the active-row subtype itself. -/
private lemma exists_nonnegative_active_rows_solution_of_mem_hull
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    (hc :
      (fun j ↦ (c j : ℚ)) ∈
        (PointedCone.hull ℚ (Set.range (RationalMatrixPolyhedron.activeRows A b F)) :
          Set (Fin n → ℚ))) :
    ∃ q : RationalMatrixPolyhedron.activeRowIndices A b F → ℚ,
      q ᵥ* RationalMatrixPolyhedron.activeRows A b F = (fun j ↦ (c j : ℚ)) ∧
        0 ≤ q := by
  obtain ⟨q, hq_nonneg, hq⟩ := PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mp hc
  refine ⟨q, ?_, hq_nonneg⟩
  ext j
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (congrFun hq j).symm

/-- A nonnegative active-row solution turns any face point into a finite
primal optimum for the corresponding integral objective. -/
private lemma rational_primal_has_finite_optimum_of_active_rows_solution
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {xStar : Fin n → ℝ}
    (hxStarF : xStar ∈ F)
    (hF_subset : F ⊆ rational_matrix_polyhedron A b)
    {q : RationalMatrixPolyhedron.activeRowIndices A b F → ℚ}
    (hq_row :
      q ᵥ* RationalMatrixPolyhedron.activeRows A b F = fun j ↦ (c j : ℚ))
    (hq_nonneg : 0 ≤ q) :
    rational_primal_has_finite_optimum A b c := by
  let α := RationalMatrixPolyhedron.activeRowIndices A b F
  let y0 : Fin m → ℝ := fun i ↦ if hi : i ∈ α then (q ⟨i, hi⟩ : ℝ) else 0
  let cR : Fin n → ℝ := fun j ↦ (c j : ℝ)
  have hxStarP : xStar ∈ rational_matrix_polyhedron A b := hF_subset hxStarF
  have hzero : ∀ i : Fin m, i ∉ α → y0 i = 0 := by
    intro i hi
    simp [y0, hi]
  have hy0_restrict :
      (fun i : α ↦ y0 i.1) = fun i : α ↦ (q i : ℝ) := by
    -- On active rows, zero extension reads back the original coefficient function.
    funext i
    simp [y0]
  have hq_row_real :
      (fun i : α ↦ (q i : ℝ)) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
        cR := by
    -- Cast the rational active-row equation coordinatewise to `ℝ`.
    ext j
    have hqj :
        (q ᵥ* RationalMatrixPolyhedron.activeRows A b F) j = (c j : ℚ) := congrFun hq_row j
    have hqjR :
        ((((q ᵥ* RationalMatrixPolyhedron.activeRows A b F) j : ℚ) : ℝ)) = (c j : ℝ) := by
      exact_mod_cast hqj
    exact (activeRows_real_vecMul_apply A b F _ j).trans (by
      simpa [cR, Matrix.vecMul, dotProduct] using hqjR)
  have hy0_feasible : y0 ∈ rational_dual_feasible_region A c := by
    -- The zero extension satisfies the full dual row equation and preserves nonnegativity.
    refine (mem_rational_dual_feasible_region_iff).2 ?_
    refine ⟨?_, ?_⟩
    · ext j
      calc
        (y0 ᵥ* (A.map (Rat.castHom ℝ))) j
            = (((fun i : α ↦ y0 i.1) ᵥ*
                Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
                  simpa [α] using
                    (full_dual_row_eq_active_rows_reindexed_of_zero_off_active
                      (A := A) (b := b) (F := F) hzero j)
        _ = (((fun i : α ↦ (q i : ℝ)) ᵥ*
              Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
              rw [hy0_restrict]
        _ = (cR j) := congrFun hq_row_real j
    · intro i
      by_cases hi : i ∈ α
      · simpa [y0, hi] using hq_nonneg ⟨i, hi⟩
      · simp [y0, hi]
  have hy0_dual :
      y0 ∈ dual_feasible_region (A.map (Rat.castHom ℝ)) cR := by
    rcases (mem_rational_dual_feasible_region_iff.mp hy0_feasible) with ⟨hy0_row, hy0_nonneg⟩
    exact (mem_dual_feasible_region_iff (A.map (Rat.castHom ℝ)) cR y0).2
      ⟨hy0_row, hy0_nonneg⟩
  have hy0_value :
      y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) = cR ⬝ᵥ xStar := by
    have hactive_rows_eval :
        (Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) *ᵥ xStar =
          (fun i : α ↦ (b i.1 : ℝ)) := by
      simpa [α] using RationalMatrixPolyhedron.activeRows_mulVec_eq (A := A) (b := b) (F := F) hxStarF
    -- Evaluate the active rows at `xStar`, then collapse the zero extension back to the face.
    calc
      y0 ⬝ᵥ (fun i ↦ (b i : ℝ))
          = (fun i : α ↦ y0 i.1) ⬝ᵥ (fun i : α ↦ (b i.1 : ℝ)) := by
              simpa [α] using
                zero_extension_dotProduct_eq_subtype
                  (α := α) (y := y0) (w := fun i ↦ (b i : ℝ)) hzero
      _ = (fun i : α ↦ (q i : ℝ)) ⬝ᵥ (fun i : α ↦ (b i.1 : ℝ)) := by
            rw [hy0_restrict]
      _ = (fun i : α ↦ (q i : ℝ)) ⬝ᵥ
            ((Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) *ᵥ xStar) := by
            rw [hactive_rows_eval]
      _ = (((fun i : α ↦ (q i : ℝ)) ᵥ*
            Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) ⬝ᵥ xStar) := by
            rw [Matrix.dotProduct_mulVec]
      _ = cR ⬝ᵥ xStar := by
            rw [hq_row_real]
  refine ⟨xStar, hxStarP, ?_⟩
  refine ⟨⟨xStar, hxStarP, rfl⟩, ?_⟩
  intro r hr
  rcases hr with ⟨x, hxP, rfl⟩
  have hx_primal :
      x ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
    simpa [primal_feasible_region, rational_matrix_polyhedron] using hxP
  -- Weak duality against the zero extension shows that `xStar` attains the greatest value.
  calc
    cR ⬝ᵥ x ≤ y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
      exact weak_duality_feasible_pair
        (A := A.map (Rat.castHom ℝ))
        (b := fun i ↦ (b i : ℝ))
        (c := cR)
        hx_primal hy0_dual
    _ = cR ⬝ᵥ xStar := hy0_value

/-- An integral dual optimum whose value is constant on a face gives an
`ℕ`-valued active-row `Finsupp` witness for that objective. -/
private lemma active_row_nat_finsupp_of_integral_dual_value_on_face
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    (F : Set (Fin n → ℝ))
    {y : Fin m → ℝ}
    (hy : y ∈ rational_dual_feasible_region A c)
    (hy_integer : y ∈ integerVectors m)
    (hF_subset : F ⊆ rational_matrix_polyhedron A b)
    (hvalue :
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ F →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x = y ⬝ᵥ (fun i ↦ (b i : ℝ))) :
    ∃ u : RationalMatrixPolyhedron.activeRowIndices A b F →₀ ℕ,
      (fun j ↦ (c j : ℚ)) =
        u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i) := by
  let α := RationalMatrixPolyhedron.activeRowIndices A b F
  rcases (mem_rational_dual_feasible_region_iff.mp hy) with ⟨hy_row, hy_nonneg⟩
  obtain ⟨z, hz⟩ := (mem_integerVectors_iff.mp hy_integer)
  have hsupport :
      ∀ ⦃i : Fin m⦄, 0 < y i → i ∈ α :=
    positive_dual_support_subset_activeRowIndices
      (A := A) (b := b) (c := c) (F := F) hy hF_subset hvalue
  have hzero : ∀ i : Fin m, i ∉ α → y i = 0 := by
    intro i hi
    exact dual_coordinate_eq_zero_of_not_active A b F hy_nonneg hsupport hi
  let u : α →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : α ↦ Int.toNat (z i.1))
  have hy_restrict :
      (fun i : α ↦ y i.1) = fun i : α ↦ (u i : ℝ) := by
    -- Integer-valued nonnegative coordinates become natural-number coefficients on the face.
    funext i
    have hyi_eq : y i.1 = (z i.1 : ℝ) := by
      simpa [Function.comp] using congrFun hz i.1
    have hzi_nonneg : 0 ≤ z i.1 := by
      have hyi_nonneg : 0 ≤ y i.1 := hy_nonneg i.1
      rw [hyi_eq] at hyi_nonneg
      exact_mod_cast hyi_nonneg
    have htoNat_cast : ((Int.toNat (z i.1) : ℕ) : ℝ) = (z i.1 : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hzi_nonneg)
    calc
      y i.1 = (z i.1 : ℝ) := hyi_eq
      _ = (Int.toNat (z i.1) : ℝ) := by symm; exact htoNat_cast
      _ = (u i : ℝ) := by simp [u]
  have hy_row_active :
      (fun i : α ↦ y i.1) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
        (fun j ↦ (c j : ℝ)) := by
    -- Zero off the inactive rows and then collapse the full dual system to the active subsystem.
    ext j
    calc
      ((fun i : α ↦ y i.1) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j
          = (y ᵥ* (A.map (Rat.castHom ℝ))) j := by
              symm
              simpa [α] using
                (full_dual_row_eq_active_rows_reindexed_of_zero_off_active
                  (A := A) (b := b) (F := F) hzero j)
      _ = (c j : ℝ) := congrFun hy_row j
  have hu_row_real :
      (fun i : α ↦ (u i : ℝ)) ᵥ*
          Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
        (fun j ↦ (c j : ℝ)) := by
    rw [← hy_restrict]
    exact hy_row_active
  refine ⟨u, ?_⟩
  ext j
  have hujR :
      ((((fun i : α ↦ (u i : ℚ)) ᵥ* RationalMatrixPolyhedron.activeRows A b F) j : ℚ) : ℝ) =
        (c j : ℝ) := by
    calc
      ((((fun i : α ↦ (u i : ℚ)) ᵥ* RationalMatrixPolyhedron.activeRows A b F) j : ℚ) : ℝ)
          = (((fun i : α ↦ (u i : ℝ)) ᵥ*
              Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
                symm
                exact (activeRows_real_vecMul_apply A b F _ j).trans
                  (by simp [Matrix.vecMul, dotProduct, α] <;> rfl)
      _ = (c j : ℝ) := congrFun hu_row_real j
  have huj :
      ((fun i : α ↦ (u i : ℚ)) ᵥ* RationalMatrixPolyhedron.activeRows A b F) j = (c j : ℚ) := by
    exact_mod_cast hujR
  calc
    (fun t ↦ (c t : ℚ)) j
        = ((fun i : α ↦ (u i : ℚ)) ᵥ* RationalMatrixPolyhedron.activeRows A b F) j := by
            simpa using huj.symm
    _ = ∑ i : α, (u i : ℚ) * RationalMatrixPolyhedron.activeRows A b F i j := by
          rfl
    _ = (u.sum (fun i k ↦ k • RationalMatrixPolyhedron.activeRows A b F i)) j := by
          symm
          rw [Finsupp.sum_fintype]
          · simp [Pi.smul_apply, smul_eq_mul]
          · intro i
            simp

/-- Facewise Hilbert bases on all nonempty extreme faces imply total dual
integrality of the system. -/
theorem totally_dual_integral_of_active_rows_hilbert_basis
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hfaces :
      ∀ (F : Set (Fin n → ℝ))
        (_hF_nonempty : F.Nonempty)
        (_hF_extreme : IsExtreme ℝ (rational_matrix_polyhedron A b) F),
          PointedCone.IsRationalHilbertBasis (RationalMatrixPolyhedron.activeRows A b F)) :
    totally_dual_integral A b := by
  intro c hc
  rcases hc with ⟨xStar, hxStarP, hopt⟩
  let cR : Fin n → ℝ := fun j ↦ (c j : ℝ)
  let F := face_set (rational_matrix_polyhedron A b) cR (cR ⬝ᵥ xStar)
  have hF_data :
      F.Nonempty ∧ IsExtreme ℝ (rational_matrix_polyhedron A b) F := by
    -- The optimal equality face is the source-faithful face to which the Hilbert-basis
    -- hypothesis applies.
    simpa [F, cR] using optimal_face_is_extreme A b cR hxStarP hopt
  rcases hF_data with ⟨hF_nonempty, hF_extreme⟩
  have hxStarF : xStar ∈ F := by
    simpa [F, cR] using (mem_face_set_iff).2 ⟨hxStarP, rfl⟩
  have hvalid : is_valid_inequality (rational_matrix_polyhedron A b) cR (cR ⬝ᵥ xStar) := by
    -- The attained primal optimum makes the objective hyperplane through `xStar` valid.
    apply is_valid_inequality_iff.mpr
    intro x hxP
    exact hopt.2 ⟨x, hxP, rfl⟩
  obtain ⟨y, hy_nonneg, hy_row, hy_value⟩ :=
    exists_nonneg_multiplier_of_attained_valid_inequality
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) cR (cR ⬝ᵥ xStar) hvalid hF_nonempty
  have hy : y ∈ rational_dual_feasible_region A c := by
    exact (mem_rational_dual_feasible_region_iff).2 ⟨by simpa [cR] using hy_row, hy_nonneg⟩
  have hvalue_on_face :
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ F →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x = y ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
    intro x hxF
    have hx_eq : cR ⬝ᵥ x = cR ⬝ᵥ xStar := by
      simpa [F] using (mem_face_set_iff.mp hxF).2
    calc
      (fun j ↦ (c j : ℝ)) ⬝ᵥ x = cR ⬝ᵥ x := by rfl
      _ = cR ⬝ᵥ xStar := hx_eq
      _ = y ⬝ᵥ (fun i ↦ (b i : ℝ)) := hy_value.symm
  have hsupport :
      ∀ ⦃i : Fin m⦄, 0 < y i → i ∈ RationalMatrixPolyhedron.activeRowIndices A b F :=
    positive_dual_support_subset_activeRowIndices
      (A := A) (b := b) (c := c) (F := F) hy hF_extreme.subset hvalue_on_face
  obtain ⟨yF, hyF_row, hyF_nonneg⟩ :=
    restricted_real_solution_on_active_rows (A := A) (b := b) (c := c) (F := F) hy hsupport
  obtain ⟨q, hq_row, hq_nonneg⟩ :=
    Matrix.exists_rat_nonneg_vecMul
      (RationalMatrixPolyhedron.activeRows A b F) (fun j ↦ (c j : ℚ))
      ⟨yF, by simpa using hyF_row, hyF_nonneg⟩
  obtain ⟨u, hu⟩ :=
    hfaces F hF_nonempty hF_extreme c
      (mem_hull_active_rows_of_nonnegative_solution
        (A := A) (b := b) (c := c) (F := F) hq_row hq_nonneg)
  exact active_row_nat_combination_gives_integral_dual_optimum
    (A := A) (b := b) (c := c) (F := F) hxStarP hxStarF hu

/-- A rational system `A x ≤ b` is totally dual integral exactly when the rows tight throughout
each nonempty extreme face of its real feasible region form a rational Hilbert basis. -/
theorem totally_dual_integral_iff_active_rows_hilbert_basis
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    totally_dual_integral A b ↔
      ∀ (F : Set (Fin n → ℝ))
        (_hF_nonempty : F.Nonempty)
        (_hF_extreme : IsExtreme ℝ (rational_matrix_polyhedron A b) F),
          PointedCone.IsRationalHilbertBasis (RationalMatrixPolyhedron.activeRows A b F) := by
  constructor
  · intro hTDI
    intro F hF_nonempty hF_extreme c hc
    let α := RationalMatrixPolyhedron.activeRowIndices A b F
    let cR : Fin n → ℝ := fun j ↦ (c j : ℝ)
    obtain ⟨xStar, hxStarF⟩ := hF_nonempty
    have hF_subset : F ⊆ rational_matrix_polyhedron A b := hF_extreme.subset
    obtain ⟨q, hq_row, hq_nonneg⟩ :=
      exists_nonnegative_active_rows_solution_of_mem_hull
        (A := A) (b := b) (c := c) (F := F) hc
    have hfinite :
        rational_primal_has_finite_optimum A b c :=
      rational_primal_has_finite_optimum_of_active_rows_solution
        (A := A) (b := b) (c := c) (F := F) hxStarF hF_subset hq_row hq_nonneg
    obtain ⟨yStar, hyStar, hyStar_integer, hyStar_opt⟩ := hTDI c hfinite
    let y0 : Fin m → ℝ := fun i ↦ if hi : i ∈ α then (q ⟨i, hi⟩ : ℝ) else 0
    have hzero : ∀ i : Fin m, i ∉ α → y0 i = 0 := by
      intro i hi
      simp [y0, hi]
    have hy0_restrict :
        (fun i : α ↦ y0 i.1) = fun i : α ↦ (q i : ℝ) := by
      -- On active rows, the zero extension reads back the original face multiplier.
      funext i
      simp [y0]
    have hq_row_real :
        (fun i : α ↦ (q i : ℝ)) ᵥ*
            Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ) =
          cR := by
      -- Cast the active-row equation from `ℚ` to `ℝ` coordinatewise.
      ext j
      have hqj :
          (q ᵥ* RationalMatrixPolyhedron.activeRows A b F) j = (c j : ℚ) := congrFun hq_row j
      have hqjR :
          ((((q ᵥ* RationalMatrixPolyhedron.activeRows A b F) j : ℚ) : ℝ)) = (c j : ℝ) := by
        exact_mod_cast hqj
      exact (activeRows_real_vecMul_apply A b F _ j).trans (by
        simpa [cR, Matrix.vecMul, dotProduct] using hqjR)
    have hy0_feasible : y0 ∈ rational_dual_feasible_region A c := by
      -- The cone witness becomes a full dual-feasible vector by zero extension off the face.
      refine (mem_rational_dual_feasible_region_iff).2 ?_
      refine ⟨?_, ?_⟩
      · ext j
        calc
          (y0 ᵥ* (A.map (Rat.castHom ℝ))) j
              = (((fun i : α ↦ y0 i.1) ᵥ*
                  Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
                    simpa [α] using
                      (full_dual_row_eq_active_rows_reindexed_of_zero_off_active
                        (A := A) (b := b) (F := F) hzero j)
          _ = (((fun i : α ↦ (q i : ℝ)) ᵥ*
                Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) j) := by
                rw [hy0_restrict]
          _ = (cR j) := congrFun hq_row_real j
      · intro i
        by_cases hi : i ∈ α
        · simpa [y0, hi] using hq_nonneg ⟨i, hi⟩
        · simp [y0, hi]
    have hy0_dual :
        y0 ∈ dual_feasible_region (A.map (Rat.castHom ℝ)) cR := by
      rcases (mem_rational_dual_feasible_region_iff.mp hy0_feasible) with ⟨hy0_row, hy0_nonneg⟩
      exact (mem_dual_feasible_region_iff (A.map (Rat.castHom ℝ)) cR y0).2
        ⟨hy0_row, hy0_nonneg⟩
    have hy0_value_on_face :
        ∀ ⦃x : Fin n → ℝ⦄, x ∈ F → cR ⬝ᵥ x = y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
      intro x hxF
      have hactive_rows_eval :
          (Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) *ᵥ x =
            (fun i : α ↦ (b i.1 : ℝ)) := by
        simpa [α] using RationalMatrixPolyhedron.activeRows_mulVec_eq (A := A) (b := b) (F := F) hxF
      -- Every point of the face satisfies the same active-row equalities, so the dual value is
      -- constant on the whole face.
      calc
        cR ⬝ᵥ x
            = (((fun i : α ↦ (q i : ℝ)) ᵥ*
                Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) ⬝ᵥ x) := by
                  rw [hq_row_real]
        _ = (fun i : α ↦ (q i : ℝ)) ⬝ᵥ
              ((Matrix.map (RationalMatrixPolyhedron.activeRows A b F) (Rat.castHom ℝ)) *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec]
        _ = (fun i : α ↦ (q i : ℝ)) ⬝ᵥ (fun i : α ↦ (b i.1 : ℝ)) := by
              rw [hactive_rows_eval]
        _ = (fun i : α ↦ y0 i.1) ⬝ᵥ (fun i : α ↦ (b i.1 : ℝ)) := by
              rw [hy0_restrict]
        _ = y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
              symm
              simpa [α] using
                zero_extension_dotProduct_eq_subtype
                  (α := α) (y := y0) (w := fun i ↦ (b i : ℝ)) hzero
    have hxStarP : xStar ∈ rational_matrix_polyhedron A b := hF_subset hxStarF
    have hyStar_dual :
        yStar ∈ dual_feasible_region (A.map (Rat.castHom ℝ)) cR := by
      rcases (mem_rational_dual_feasible_region_iff.mp hyStar) with ⟨hyStar_row, hyStar_nonneg⟩
      exact (mem_dual_feasible_region_iff (A.map (Rat.castHom ℝ)) cR yStar).2
        ⟨hyStar_row, hyStar_nonneg⟩
    have hyStar_obj_le : yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) ≤ y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
      exact hyStar_opt.2 ⟨y0, hy0_feasible, rfl⟩
    have hyStar_obj_ge :
        cR ⬝ᵥ xStar ≤ yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
      have hxStar_primal :
          xStar ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
        simpa [primal_feasible_region, rational_matrix_polyhedron] using hxStarP
      exact weak_duality_feasible_pair
        (A := A.map (Rat.castHom ℝ))
        (b := fun i ↦ (b i : ℝ))
        (c := cR)
        hxStar_primal hyStar_dual
    have hy0_value_xStar : cR ⬝ᵥ xStar = y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) :=
      hy0_value_on_face hxStarF
    have hyStar_value_xStar :
        yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) = cR ⬝ᵥ xStar := by
      refine le_antisymm ?_ hyStar_obj_ge
      calc
        yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) ≤ y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) := hyStar_obj_le
        _ = cR ⬝ᵥ xStar := hy0_value_xStar.symm
    have hyStar_value_on_face :
        ∀ ⦃x : Fin n → ℝ⦄, x ∈ F →
          (fun j ↦ (c j : ℝ)) ⬝ᵥ x = yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
      intro x hxF
      calc
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x = cR ⬝ᵥ x := by rfl
        _ = y0 ⬝ᵥ (fun i ↦ (b i : ℝ)) := hy0_value_on_face hxF
        _ = cR ⬝ᵥ xStar := hy0_value_xStar.symm
        _ = yStar ⬝ᵥ (fun i ↦ (b i : ℝ)) := hyStar_value_xStar.symm
    -- The integral optimal dual multiplier is supported on the active rows, so its active
    -- restriction is the required Hilbert-basis witness.
    exact active_row_nat_finsupp_of_integral_dual_value_on_face
      (A := A) (b := b) (c := c) (F := F) hyStar hyStar_integer hF_subset hyStar_value_on_face
  · intro hfaces
    exact totally_dual_integral_of_active_rows_hilbert_basis
      (A := A) (b := b) hfaces

/-- One positive integer denominator makes the scaled active rows on every nonempty extreme
subset of the original feasible polyhedron a rational Hilbert basis. -/
lemma exists_scaling_active_rows_hilbert_basis
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ k : ℕ+,
      ∀ (F : Set (Fin n → ℝ))
        (_hF_nonempty : F.Nonempty)
        (_hF_extreme : IsExtreme ℝ (rational_matrix_polyhedron A b) F),
          PointedCone.IsRationalHilbertBasis
            (RationalMatrixPolyhedron.activeRows (((k : ℚ)⁻¹) • A) (((k : ℚ)⁻¹) • b) F) := by
  rcases PointedCone.exists_isRationalHilbertBasis_scale_all_subsets A with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro F _hF_nonempty _hF_extreme
  have hrows :
      PointedCone.IsRationalHilbertBasis
        (fun i : RationalMatrixPolyhedron.activeRowIndices A b F ↦ ((k : ℚ)⁻¹) • A i.1) :=
    hk (RationalMatrixPolyhedron.activeRowIndices A b F)
  -- Transport the subset-wise witness to the active-row family of the uniformly scaled system.
  rw [← RationalMatrixPolyhedron.activeRowIndices_pnat_inv_smul_eq A b F k] at hrows
  unfold RationalMatrixPolyhedron.activeRows
  exact hrows

/-- Let `A x ≤ b` be a rational system. Then there exists a positive integer `k`
such that the scaled system `(A / k) x ≤ b / k` is totally dual integral. -/
theorem exists_scaling_totally_dual_integral
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ k : ℕ+, LinearProgramming.totally_dual_integral (((k : ℚ)⁻¹) • A) (((k : ℚ)⁻¹) • b) := by
  rcases exists_scaling_active_rows_hilbert_basis A b with
    ⟨k, hk⟩
  refine ⟨k, ?_⟩
  refine totally_dual_integral_of_active_rows_hilbert_basis
    (((k : ℚ)⁻¹) • A) (((k : ℚ)⁻¹) • b) ?_
  intro F hF_nonempty hF_extreme
  have hF_extreme_original : IsExtreme ℝ (rational_matrix_polyhedron A b) F := by
    simpa [RationalMatrixPolyhedron.pnat_inv_smul_eq A b k] using hF_extreme
  exact hk F hF_nonempty hF_extreme_original

/-- An integral objective attaining its maximum at a feasible point lies in the rational
cone of the integer rows that are tight at that point. -/
private lemma integralObjective_mem_activeRowConeOfIsGreatest
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℚ)
    (c : Fin n → ℤ) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b)
    (hopt :
      IsGreatest
        ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
          rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b)
        ((fun j ↦ (c j : ℝ)) ⬝ᵥ xStar)) :
    ∃ S : Finset (Fin m),
      (∀ i, i ∈ S ↔
        (((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ xStar) i = (b i : ℝ)) ∧
      (fun j ↦ (c j : ℚ)) ∈
        (PointedCone.hull ℚ
          (Set.range fun k : Fin S.card ↦
            fun j ↦ (A (((Finset.equivFin S).symm k : S) : Fin m) j : ℚ)) :
          Set (Fin n → ℚ)) := by
  classical
  let AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  let AR : Matrix (Fin m) (Fin n) ℝ := AQ.map (Rat.castHom ℝ)
  let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
  let cR : Fin n → ℝ := fun j ↦ (c j : ℝ)
  let δ : ℝ := cR ⬝ᵥ xStar
  have hxStarReal : xStar ∈ primal_feasible_region AR bR := hxStar
  have hvalid : is_valid_inequality (primal_feasible_region AR bR) cR δ := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    exact hopt.2 ⟨x, hx, rfl⟩
  have hattained : (face_set (primal_feasible_region AR bR) cR δ).Nonempty := by
    refine ⟨xStar, (mem_face_set_iff).2 ⟨hxStarReal, rfl⟩⟩
  obtain ⟨y, hyNonneg, hyRow, hyValue⟩ :=
    exists_nonneg_multiplier_of_attained_valid_inequality AR bR cR δ hvalid hattained
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ (AR *ᵥ xStar) i = bR i
  have hS : ∀ i, i ∈ S ↔ (AR *ᵥ xStar) i = bR i := by
    intro i
    simp [S]
  have hxFace : xStar ∈ face_set (primal_feasible_region AR bR) cR δ :=
    (mem_face_set_iff).2 ⟨hxStarReal, rfl⟩
  have hxSupported :
      xStar ∈ active_constraint_face AR bR {i : Fin m | 0 < y i} :=
    (mem_face_set_iff_mem_active_constraint_face_of_support hyNonneg hyRow hyValue).mp hxFace
  have hyZero : ∀ i : Fin m, i ∉ S → y i = 0 := by
    intro i hi
    have hnotPos : ¬ 0 < y i := by
      intro hpos
      exact hi ((hS i).2 ((mem_active_constraint_face_iff.mp hxSupported).1 i hpos))
    exact le_antisymm (le_of_not_gt hnotPos) (hyNonneg i)
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let M : Matrix (Fin S.card) (Fin n) ℚ :=
    Matrix.of fun k j ↦ (A ((e k : S) : Fin m) j : ℚ)
  let yS : Fin S.card → ℝ := fun k ↦ y ((e k : S) : Fin m)
  have hySRow : yS ᵥ* M.map (Rat.castHom ℝ) = cR := by
    ext j
    have hfiltered :
        Finset.sum S (fun i ↦ y i * AR i j) = ∑ i : Fin m, y i * AR i j := by
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro i hiUniv hiS
      simp [hyZero i hiS]
    calc
      (yS ᵥ* M.map (Rat.castHom ℝ)) j =
          ∑ k : Fin S.card, y ((e k : S) : Fin m) * AR ((e k : S) : Fin m) j := by
            simp [yS, M, AR, AQ, Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply]
      _ = ∑ i : S, y i.1 * AR i.1 j := by
            exact Fintype.sum_equiv e
              (fun k : Fin S.card ↦ y ((e k : S) : Fin m) * AR ((e k : S) : Fin m) j)
              (fun i : S ↦ y i.1 * AR i.1 j) (fun k ↦ rfl)
      _ = Finset.sum S (fun i ↦ y i * AR i j) := by
            simpa using (Finset.sum_attach S (fun i ↦ y i * AR i j))
      _ = ∑ i : Fin m, y i * AR i j := hfiltered
      _ = (y ᵥ* AR) j := rfl
      _ = cR j := congrFun hyRow j
  have hySNonneg : 0 ≤ yS := by
    intro k
    exact hyNonneg _
  have hySRowCast :
      yS ᵥ* M.map (Rat.castHom ℝ) = (fun j ↦ (c j : ℝ)) := by
    simpa [cR] using hySRow
  obtain ⟨q, hqRow, hqNonneg⟩ :=
    Matrix.exists_rat_nonneg_vecMul M (fun j ↦ (c j : ℚ))
      ⟨yS, hySRowCast, hySNonneg⟩
  refine ⟨S, ?_, ?_⟩
  · intro i
    simpa [AQ, AR, bR] using hS i
  · refine PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mpr ⟨q, hqNonneg, ?_⟩
    ext j
    simpa [M, e, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using (congrFun hqRow j).symm

/-- A nonnegative rational combination of valid integer rows gives a valid inequality
with the same combination of right-hand sides. -/
private lemma nonnegativeIntegralRowCombination_valid
    {m q : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℚ)
    (idx : Fin q → Fin m) (qCoeff : Fin q → ℚ) (h : Fin n → ℤ)
    (hqNonneg : ∀ k, 0 ≤ qCoeff k)
    (hrow : (fun j ↦ (h j : ℚ)) =
      ∑ k : Fin q, qCoeff k • (fun j ↦ (A (idx k) j : ℚ)))
    {x : Fin n → ℝ}
    (hx : x ∈ rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b) :
    (fun j ↦ (h j : ℝ)) ⬝ᵥ x ≤ ∑ k : Fin q, (qCoeff k : ℝ) * (b (idx k) : ℝ) := by
  have hxRows : ∀ i, (((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ x) i ≤
      (b i : ℝ) := by
    exact (mem_rational_matrix_polyhedron _ _ _).mp hx
  have hrowReal : (fun j ↦ (h j : ℝ)) =
      ∑ k : Fin q, (qCoeff k : ℝ) • (fun j ↦ (A (idx k) j : ℝ)) := by
    ext j
    have hj := congrFun hrow j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    exact_mod_cast hj
  calc
    (fun j ↦ (h j : ℝ)) ⬝ᵥ x =
        (∑ k : Fin q, (qCoeff k : ℝ) • (fun j ↦ (A (idx k) j : ℝ))) ⬝ᵥ x := by
          rw [hrowReal]
    _ = ∑ k : Fin q, (qCoeff k : ℝ) *
        ((((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ x) (idx k)) := by
          simp [sum_dotProduct, smul_dotProduct, Matrix.mulVec]
    _ ≤ ∑ k : Fin q, (qCoeff k : ℝ) * (b (idx k) : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hqNonnegReal : (0 : ℝ) ≤ qCoeff k := by
            exact_mod_cast hqNonneg k
          exact mul_le_mul_of_nonneg_left (hxRows (idx k)) hqNonnegReal

/-- A feasible integral dual point is optimal when its objective value equals that of
a feasible primal point for the same rational system. -/
private lemma integralDualCertificateOfPrimalEquality
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℤ)
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : x ∈ rational_matrix_polyhedron A b)
    (hy : y ∈ LinearProgramming.rational_dual_feasible_region A c)
    (hyIntegral : y ∈ integerVectors m)
    (hvalue : y ⬝ᵥ (fun i ↦ (b i : ℝ)) = (fun j ↦ (c j : ℝ)) ⬝ᵥ x) :
    LinearProgramming.rational_dual_has_integral_optimal_solution A b c := by
  rw [LinearProgramming.rational_dual_has_integral_optimal_solution_iff]
  refine ⟨y, hy, hyIntegral, ?_⟩
  refine ⟨⟨y, hy, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hxReal :
      x ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
    -- Normalize the rational primal presentation to the real weak-duality interface.
    simpa [rational_matrix_polyhedron, primal_feasible_region] using hx
  have huReal :
      u ∈ dual_feasible_region (A.map (Rat.castHom ℝ)) (fun j ↦ (c j : ℝ)) := by
    -- The rational dual owner has the same real feasible set after unfolding.
    simpa [LinearProgramming.rational_dual_feasible_region, dual_feasible_region] using hu
  calc
    y ⬝ᵥ (fun i ↦ (b i : ℝ)) = (fun j ↦ (c j : ℝ)) ⬝ᵥ x := hvalue
    _ ≤ u ⬝ᵥ (fun i ↦ (b i : ℝ)) :=
      weak_duality_feasible_pair (A.map (Rat.castHom ℝ))
        (fun i ↦ (b i : ℝ)) (fun j ↦ (c j : ℝ)) hxReal huReal

/-- For every subset of an integer row family, there is a finite integral Hilbert basis
of the rational cone generated by that subset. -/
private lemma existsHilbertBasesForAllRowSubsets
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ t : Finset (Fin m) → ℕ,
      ∃ h : ∀ S : Finset (Fin m), Fin (t S) → Fin n → ℤ,
        (∀ (S : Finset (Fin m)) (j : Fin (t S)), (fun u ↦ (h S j u : ℚ)) ∈
          (PointedCone.hull ℚ
            (Set.range fun k : Fin S.card ↦
              fun u ↦ (A (((Finset.equivFin S).symm k : S) : Fin m) u : ℚ)) :
            Set (Fin n → ℚ))) ∧
        ∀ (S : Finset (Fin m)) (z : Fin n → ℤ), (fun u ↦ (z u : ℚ)) ∈
            (PointedCone.hull ℚ
              (Set.range fun k : Fin S.card ↦
                fun u ↦ (A (((Finset.equivFin S).symm k : S) : Fin m) u : ℚ)) :
              Set (Fin n → ℚ)) →
          ∃ μ : Fin (t S) →₀ ℕ, z = μ.sum (fun j c ↦ c • h S j) := by
  classical
  have hEach : ∀ S : Finset (Fin m),
      ∃ q : ℕ, ∃ basis : Fin q → Fin n → ℤ,
        (∀ j, (fun u ↦ (basis j u : ℚ)) ∈
          (PointedCone.hull ℚ
            (Set.range fun k : Fin S.card ↦
              fun u ↦ (A (((Finset.equivFin S).symm k : S) : Fin m) u : ℚ)) :
            Set (Fin n → ℚ))) ∧
        ∀ z, (fun u ↦ (z u : ℚ)) ∈
            (PointedCone.hull ℚ
              (Set.range fun k : Fin S.card ↦
                fun u ↦ (A (((Finset.equivFin S).symm k : S) : Fin m) u : ℚ)) :
              Set (Fin n → ℚ)) →
          ∃ μ : Fin q →₀ ℕ, z = μ.sum (fun j c ↦ c • basis j) := by
    intro S
    -- Apply the finite-cone Hilbert-basis lemma to the rows enumerated by this subset.
    exact PointedCone.exists_finite_integral_hilbert_basis
      (fun k : Fin S.card ↦ A (((Finset.equivFin S).symm k : S) : Fin m))
  choose t h hmem hgenerate using hEach
  exact ⟨t, h, hmem, hgenerate⟩

/-- At a point where all contributing rows are tight, a rational combination of
integer rows evaluates to the same combination of their right-hand sides. -/
private lemma integralRowCombination_value_of_tight
    {m q : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℚ)
    (idx : Fin q → Fin m) (qCoeff : Fin q → ℚ) (h : Fin n → ℤ)
    (hrow : (fun j ↦ (h j : ℚ)) =
      ∑ k : Fin q, qCoeff k • (fun j ↦ (A (idx k) j : ℚ)))
    (x : Fin n → ℝ)
    (htight : ∀ k, (((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ x) (idx k) =
      (b (idx k) : ℝ)) :
    (fun j ↦ (h j : ℝ)) ⬝ᵥ x =
      ∑ k : Fin q, (qCoeff k : ℝ) * (b (idx k) : ℝ) := by
  have hrowReal : (fun j ↦ (h j : ℝ)) =
      ∑ k : Fin q, (qCoeff k : ℝ) • (fun j ↦ (A (idx k) j : ℝ)) := by
    ext j
    have hj := congrFun hrow j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    exact_mod_cast hj
  calc
    (fun j ↦ (h j : ℝ)) ⬝ᵥ x =
        (∑ k : Fin q, (qCoeff k : ℝ) • (fun j ↦ (A (idx k) j : ℝ))) ⬝ᵥ x := by
          rw [hrowReal]
    _ = ∑ k : Fin q, (qCoeff k : ℝ) *
        ((((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ x) (idx k)) := by
          simp [sum_dotProduct, smul_dotProduct, Matrix.mulVec]
    _ = ∑ k : Fin q, (qCoeff k : ℝ) * (b (idx k) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [htight k]

/-- Adding finite integral Hilbert bases for the row cones preserves the feasible
region and gives a feasible integral dual certificate matching each attained integral
objective value. -/
private lemma existsIntegralHilbertAugmentationWithOptimalCertificates
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℚ) :
    ∃ k : ℕ, ∃ C : Matrix (Fin k) (Fin n) ℤ, ∃ d : Fin k → ℚ,
      rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b =
          rational_matrix_polyhedron (C.map (Int.castRingHom ℚ)) d ∧
        ∀ (c : Fin n → ℤ) (xStar : Fin n → ℝ),
          xStar ∈ rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b →
          IsGreatest
            ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
              rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b)
            ((fun j ↦ (c j : ℝ)) ⬝ᵥ xStar) →
          ∃ y : Fin k → ℝ,
            y ∈ LinearProgramming.rational_dual_feasible_region (C.map (Int.castRingHom ℚ)) c ∧
            y ∈ integerVectors k ∧
            y ⬝ᵥ (fun i ↦ (d i : ℝ)) = (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar := by
  classical
  obtain ⟨t, h, hmem, hgenerate⟩ := existsHilbertBasesForAllRowSubsets A
  have hRepresent : ∀ (S : Finset (Fin m)) (j : Fin (t S)),
      ∃ coeff : Fin S.card → ℚ, (∀ l, 0 ≤ coeff l) ∧
        (fun u ↦ (h S j u : ℚ)) =
          ∑ l : Fin S.card, coeff l •
            (fun u ↦ (A (((Finset.equivFin S).symm l : S) : Fin m) u : ℚ)) := by
    intro S j
    -- Every chosen Hilbert vector lies in its row cone, so choose explicit rational coefficients.
    exact PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mp (hmem S j)
  choose qCoeff hqNonneg hqRow using hRepresent
  let Row := Sum (Fin m) (Sigma fun S : Finset (Fin m) ↦ Fin (t S))
  let k : ℕ := Fintype.card Row
  let e : Fin k ≃ Row := (Fintype.equivFin Row).symm
  let C : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun r u ↦
    match e r with
    | Sum.inl i => A i u
    | Sum.inr p => h p.1 p.2 u
  let d : Fin k → ℚ := fun r ↦
    match e r with
    | Sum.inl i => b i
    | Sum.inr p =>
        ∑ l : Fin p.1.card, qCoeff p.1 p.2 l *
          b (((Finset.equivFin p.1).symm l : p.1) : Fin m)
  have hPolyhedron :
      rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b =
        rational_matrix_polyhedron (C.map (Int.castRingHom ℚ)) d := by
    ext x
    rw [mem_rational_matrix_polyhedron, mem_rational_matrix_polyhedron]
    constructor
    · intro hx r
      generalize her : e r = row
      cases row with
      | inl i =>
          -- The original rows occur unchanged in the left summand.
          simpa [C, d, her, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] using hx i
      | inr p =>
          rcases p with ⟨S, j⟩
          have hvalid := nonnegativeIntegralRowCombination_valid A b
            (fun l : Fin S.card ↦ ((Finset.equivFin S).symm l : S))
            (qCoeff S j) (h S j) (hqNonneg S j) (hqRow S j) hx
          simpa [C, d, her, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] using hvalid
    · intro hx i
      -- Pull the original inequality back along the left-summand row embedding.
      have hi := hx (e.symm (Sum.inl i))
      simpa [C, d, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] using hi
  refine ⟨k, C, d, hPolyhedron, ?_⟩
  intro c xStar hxStar hopt
  obtain ⟨S, hactive, hcCone⟩ :=
    integralObjective_mem_activeRowConeOfIsGreatest A b c xStar hxStar hopt
  obtain ⟨μ, hμ⟩ := hgenerate S c hcCone
  let inj : Fin (t S) → Fin k := fun j ↦ e.symm (Sum.inr ⟨S, j⟩)
  let y : Fin k → ℝ := fun r ↦
    ∑ j : Fin (t S), if inj j = r then (μ j : ℝ) else 0
  have hyAggregate (f : Fin k → ℝ) :
      ∑ r : Fin k, y r * f r = ∑ j : Fin (t S), (μ j : ℝ) * f (inj j) := by
    -- Swap the two finite sums; each embedded Hilbert row contributes at one index only.
    calc
      ∑ r : Fin k, y r * f r =
          ∑ r : Fin k, ∑ j : Fin (t S),
            (if inj j = r then (μ j : ℝ) else 0) * f r := by
              simp_rw [y, Finset.sum_mul]
      _ = ∑ j : Fin (t S), ∑ r : Fin k,
          (if inj j = r then (μ j : ℝ) else 0) * f r := by
            rw [Finset.sum_comm]
      _ = ∑ j : Fin (t S), (μ j : ℝ) * f (inj j) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp
  have hμReal : (fun u ↦ (c u : ℝ)) =
      ∑ j : Fin (t S), (μ j : ℝ) • (fun u ↦ (h S j u : ℝ)) := by
    ext u
    have huZ : c u = ∑ j : Fin (t S), (μ j : ℤ) * h S j u := by
      have hu := congrFun hμ u
      have hzeroH : ∀ j : Fin (t S), (0 : ℕ) • h S j = 0 := by
        intro j
        simp
      rw [Finsupp.sum_fintype _ _ hzeroH] at hu
      simpa [nsmul_eq_mul] using hu
    calc
      (c u : ℝ) = ((∑ j : Fin (t S), (μ j : ℤ) * h S j u : ℤ) : ℝ) := by
        exact_mod_cast huZ
      _ = ∑ j : Fin (t S), (μ j : ℝ) * (h S j u : ℝ) := by simp
      _ = (∑ j : Fin (t S), (μ j : ℝ) • (fun v ↦ (h S j v : ℝ))) u := by
        simp [Pi.smul_apply]
  have hyRow :
      y ᵥ* ((C.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) =
        (fun u ↦ (c u : ℝ)) := by
    ext u
    calc
      (y ᵥ* ((C.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ))) u =
          ∑ r : Fin k, y r * (C r u : ℝ) := by
            simp [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply]
      _ = ∑ j : Fin (t S), (μ j : ℝ) * (C (inj j) u : ℝ) :=
        hyAggregate (fun r ↦ (C r u : ℝ))
      _ = ∑ j : Fin (t S), (μ j : ℝ) * (h S j u : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [C, inj]
      _ = (c u : ℝ) := by
            simpa [Pi.smul_apply] using (congrFun hμReal u).symm
  have hyNonneg : 0 ≤ y := by
    intro r
    refine Finset.sum_nonneg fun j hj ↦ ?_
    by_cases hjr : inj j = r
    · simp [hjr]
    · simp [hjr]
  have hyIntegral : y ∈ integerVectors k := by
    rw [mem_integerVectors_iff]
    refine ⟨fun r ↦ ∑ j : Fin (t S), if inj j = r then (μ j : ℤ) else 0, ?_⟩
    funext r
    simp [y]
  have hyFeasible :
      y ∈ LinearProgramming.rational_dual_feasible_region (C.map (Int.castRingHom ℚ)) c := by
    rw [LinearProgramming.mem_rational_dual_feasible_region_iff]
    exact ⟨hyRow, hyNonneg⟩
  have hdActive : ∀ j : Fin (t S),
      (d (inj j) : ℝ) = (fun u ↦ (h S j u : ℝ)) ⬝ᵥ xStar := by
    intro j
    have htight : ∀ l : Fin S.card,
        (((A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) *ᵥ xStar)
            (((Finset.equivFin S).symm l : S) : Fin m) =
          (b (((Finset.equivFin S).symm l : S) : Fin m) : ℝ) := by
      intro l
      exact (hactive _).mp ((Finset.equivFin S).symm l).property
    have hvalue := integralRowCombination_value_of_tight A b
      (fun l : Fin S.card ↦ ((Finset.equivFin S).symm l : S))
      (qCoeff S j) (h S j) (hqRow S j) xStar htight
    calc
      (d (inj j) : ℝ) =
          ∑ l : Fin S.card, (qCoeff S j l : ℝ) *
            (b (((Finset.equivFin S).symm l : S) : Fin m) : ℝ) := by
              simp [d, inj]
      _ = (fun u ↦ (h S j u : ℝ)) ⬝ᵥ xStar := hvalue.symm
  have hyValue :
      y ⬝ᵥ (fun r ↦ (d r : ℝ)) = (fun u ↦ (c u : ℝ)) ⬝ᵥ xStar := by
    calc
      y ⬝ᵥ (fun r ↦ (d r : ℝ)) =
          ∑ j : Fin (t S), (μ j : ℝ) * (d (inj j) : ℝ) :=
        hyAggregate (fun r ↦ (d r : ℝ))
      _ = ∑ j : Fin (t S), (μ j : ℝ) *
          ((fun u ↦ (h S j u : ℝ)) ⬝ᵥ xStar) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hdActive j]
      _ = (∑ j : Fin (t S), (μ j : ℝ) • (fun u ↦ (h S j u : ℝ))) ⬝ᵥ xStar := by
            simp [sum_dotProduct, smul_dotProduct]
      _ = (fun u ↦ (c u : ℝ)) ⬝ᵥ xStar := by rw [hμReal]
  exact ⟨y, hyFeasible, hyIntegral, hyValue⟩

/-- Every rational polyhedron has a totally dual integral description with an integer
coefficient matrix and a rational right-hand side. -/
theorem exists_tdi_integral_matrix
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℤ, ∃ b : Fin m → ℚ,
      P = rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b ∧
        LinearProgramming.totally_dual_integral (A.map (Int.castRingHom ℚ)) b := by
  obtain ⟨m, A, b, hPresentation⟩ := hP.exists_integral_matrix_presentation
  obtain ⟨k, C, d, hAugmentation, hCertificates⟩ :=
    existsIntegralHilbertAugmentationWithOptimalCertificates A b
  refine ⟨k, C, d, hPresentation.trans hAugmentation, ?_⟩
  rw [LinearProgramming.totally_dual_integral_iff]
  intro c hFinite
  rw [LinearProgramming.rational_primal_has_finite_optimum_iff] at hFinite
  rcases hFinite with ⟨xStar, hxStar, hOptimal⟩
  have hxOriginal :
      xStar ∈ rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b := by
    rw [hAugmentation]
    exact hxStar
  have hOptimalOriginal :
      IsGreatest
        ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
          rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b)
        ((fun j ↦ (c j : ℝ)) ⬝ᵥ xStar) := by
    simpa only [hAugmentation] using hOptimal
  obtain ⟨y, hyFeasible, hyIntegral, hyValue⟩ :=
    hCertificates c xStar hxOriginal hOptimalOriginal
  -- Equality with the attained primal value turns the certificate into a dual optimum.
  exact integralDualCertificateOfPrimalEquality
    (C.map (Int.castRingHom ℚ)) d c xStar y hxStar hyFeasible hyIntegral hyValue

/-- For a rational matrix system, flooring the right-hand side preserves total dual
integrality if it leaves the real primal feasible set unchanged. -/
theorem totally_dual_integral_floor_rhs_of_eq
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hPolyhedron : rational_matrix_polyhedron A b =
      rational_matrix_polyhedron A (Int.cast ∘ fun i ↦ Int.floor (b i)))
    (hTDI : LinearProgramming.totally_dual_integral A b) :
    LinearProgramming.totally_dual_integral A (Int.cast ∘ fun i ↦ Int.floor (b i)) := by
  rw [LinearProgramming.totally_dual_integral_iff]
  intro c hFiniteFloor
  rw [LinearProgramming.rational_primal_has_finite_optimum_iff] at hFiniteFloor
  rcases hFiniteFloor with ⟨xStar, hxFloor, hOptimalFloor⟩
  have hxOriginal : xStar ∈ rational_matrix_polyhedron A b := by
    rw [hPolyhedron]
    exact hxFloor
  have hOptimalOriginal :
      IsGreatest
        ((fun x : Fin n → ℝ ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x) ''
          rational_matrix_polyhedron A b)
        ((fun j ↦ (c j : ℝ)) ⬝ᵥ xStar) := by
    simpa only [hPolyhedron] using hOptimalFloor
  have hFiniteOriginal : LinearProgramming.rational_primal_has_finite_optimum A b c := by
    rw [LinearProgramming.rational_primal_has_finite_optimum_iff]
    exact ⟨xStar, hxOriginal, hOptimalOriginal⟩
  have hDualOriginal := hTDI c hFiniteOriginal
  rw [LinearProgramming.rational_dual_has_integral_optimal_solution_iff] at hDualOriginal
  rcases hDualOriginal with ⟨y, hyFeasible, hyIntegral, hyOptimal⟩
  have hOldValue :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar = y ⬝ᵥ fun i ↦ (b i : ℝ) :=
    primalDualOptimalValuesEq (A.map (Rat.castHom ℝ))
      (fun i ↦ (b i : ℝ)) (fun j ↦ (c j : ℝ))
      (by simpa only [primal_objective_values, rational_matrix_polyhedron] using hOptimalOriginal)
      (by simpa only [dual_objective_values, rational_dual_feasible_region] using hyOptimal)
  have hyNonnegative : 0 ≤ y :=
    (LinearProgramming.mem_rational_dual_feasible_region_iff.mp hyFeasible).2
  have hFloorValueLeOld :
      y ⬝ᵥ (fun i ↦ ((((Int.cast ∘ fun j ↦ Int.floor (b j)) i) : ℚ) : ℝ)) ≤
        y ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
    -- Nonnegative dual multipliers preserve the coordinatewise floor inequality.
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hyNonnegative i)
    have hFloorLe : (((Int.floor (b i) : ℤ) : ℚ) : ℝ) ≤ (b i : ℝ) := by
      exact (Rat.cast_le).mpr (Int.floor_le (b i))
    simpa using hFloorLe
  have hxFloorReal :
      xStar ∈ primal_feasible_region (A.map (Rat.castHom ℝ))
        (fun i ↦ ((((Int.cast ∘ fun j ↦ Int.floor (b j)) i) : ℚ) : ℝ)) := by
    simpa [rational_matrix_polyhedron, primal_feasible_region] using hxFloor
  have hyReal :
      y ∈ dual_feasible_region (A.map (Rat.castHom ℝ)) (fun j ↦ (c j : ℝ)) := by
    simpa [LinearProgramming.rational_dual_feasible_region, dual_feasible_region] using hyFeasible
  have hWeakFloor :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar ≤
        y ⬝ᵥ (fun i ↦ ((((Int.cast ∘ fun j ↦ Int.floor (b j)) i) : ℚ) : ℝ)) :=
    weak_duality_feasible_pair (A.map (Rat.castHom ℝ))
      (fun i ↦ ((((Int.cast ∘ fun j ↦ Int.floor (b j)) i) : ℚ) : ℝ))
      (fun j ↦ (c j : ℝ)) hxFloorReal hyReal
  have hFloorValue :
      y ⬝ᵥ (fun i ↦ ((((Int.cast ∘ fun j ↦ Int.floor (b j)) i) : ℚ) : ℝ)) =
        (fun j ↦ (c j : ℝ)) ⬝ᵥ xStar := by
    exact le_antisymm (hFloorValueLeOld.trans_eq hOldValue.symm) hWeakFloor
  -- The same integral dual point is optimal for the floored system.
  exact integralDualCertificateOfPrimalEquality A
    (Int.cast ∘ fun i ↦ Int.floor (b i)) c xStar y hxFloor hyFeasible hyIntegral hFloorValue

/-- Every integral rational polyhedron has a totally dual integral description with
an integer coefficient matrix and an integer right-hand side. -/
theorem exists_tdi_integral_system
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P)
    (hPi : ReasLib.Optimization.IntegerProgramming.is_integral P) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℤ, ∃ b : Fin m → ℤ,
      P = rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) (Int.cast ∘ b) ∧
        LinearProgramming.totally_dual_integral (A.map (Int.castRingHom ℚ)) (Int.cast ∘ b) := by
  obtain ⟨m, A, b, hPresentation, hTDI⟩ :=
    exists_tdi_integral_matrix P hP
  let bFloor : Fin m → ℤ := fun i ↦ Int.floor (b i)
  have hPresentedIntegral :
      ReasLib.Optimization.IntegerProgramming.is_integral (rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b) := by
    rw [← hPresentation]
    exact hPi
  have hFloorEquality := RationalMatrixPolyhedron.eq_floor_rhs_of_is_integral A b hPresentedIntegral
  refine ⟨m, A, bFloor, ?_, ?_⟩
  · -- Compose the original presentation with equality after flooring.
    have hFloorEquality' :
        rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) b =
          rational_matrix_polyhedron (A.map (Int.castRingHom ℚ)) (Int.cast ∘ bFloor) := by
      simpa [bFloor] using hFloorEquality
    exact hPresentation.trans hFloorEquality'
  · -- Transfer the TDI certificate across the unchanged feasible set.
    simpa [bFloor] using
      (totally_dual_integral_floor_rhs_of_eq
        (A.map (Int.castRingHom ℚ)) b hFloorEquality hTDI)

end LinearProgramming
