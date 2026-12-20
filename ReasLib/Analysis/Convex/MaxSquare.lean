/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PiecewiseQuadratic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Squares of maxima of linear forms

`InnerProductSpace.maxSquareObjective` takes the maximum of zero and finitely
many inner products, squares it, and divides by `2 * α`. For a cyclic family
of test points at which the corresponding forms are uniquely active with
common value `α > 0`, this construction gives a finite closed convex
piecewise-quadratic function. Along each nonnegative ray through a test point,
the module gives the quadratic value and the supporting affine inequality from
the active normal.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace InnerProductSpace

/-- The square of the maximum of zero and the inner products with a finite family
of normals, scaled by division by `2 * α`. -/
noncomputable def maxSquareObjective {ι : Type*} [Fintype ι] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ι → E) (α : ℝ) (z : E) : ℝ :=
  (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
    (fun i : Option ι ↦ inner ℝ (i.elim 0 n) z)) ^ 2 / (2 * α)

/-- Evaluating the max-square objective takes the finite maximum over the given
normals and the zero normal. -/
theorem maxSquareObjective_apply {ι : Type*} [Fintype ι] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ι → E) (α : ℝ) (z : E) :
    maxSquareObjective n α z =
      (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
        (fun i : Option ι ↦ inner ℝ (i.elim 0 n) z)) ^ 2 / (2 * α) :=
  rfl

end InnerProductSpace

namespace ConsensusADMM

/-- A finite family of active linear forms with a common positive self-product
defines a nonnegative closed convex piecewise-quadratic max-square objective. -/
lemma maxSquareObjective_spec
    {N : ℕ} [NeZero N] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : ZMod N → E) (α : ℝ) (alpha_pos : 0 < α)
    (self_eq : ∀ i, inner ℝ (n i) (p i) = α)
    (active : ∀ i j, j ≠ i → inner ℝ (n j) (p i) < α) :
    ∃ f : E → ℝ,
      IsFiniteClosedConvexPiecewiseQuadratic f ∧
        f 0 = 0 ∧ (∀ z, 0 ≤ f z) ∧
        ∀ (t : ℝ), 0 ≤ t → ∀ i,
          f (t • p i) = t ^ 2 * α / 2 ∧
            ∀ z, f (t • p i) + inner ℝ (t • n i) (z - t • p i) ≤ f z := by
  classical
  -- Adjoin the zero form so the finite maximum is globally nonnegative.
  let a (i : Option (ZMod N)) : E := i.elim 0 n
  have indices_nonempty : (Finset.univ : Finset (Option (ZMod N))).Nonempty :=
    ⟨none, Finset.mem_univ none⟩
  let h : E → ℝ := fun z ↦
    Finset.univ.sup' indices_nonempty (fun i ↦ inner ℝ (a i) z)
  let f := InnerProductSpace.maxSquareObjective n α
  have two_pos : (0 : ℝ) < 2 := by
    norm_num
  have denominator_pos : 0 < 2 * α := mul_pos two_pos alpha_pos
  have h_nonneg (z : E) : 0 ≤ h z := by
    -- The zero form is one of the competitors in the finite maximum.
    have zero_le := Finset.le_sup'
      (fun i : Option (ZMod N) ↦ inner ℝ (a i) z) (Finset.mem_univ none)
    simpa only [h, a, Option.elim_none, inner_zero_left] using zero_le
  have h_convex : ConvexOn ℝ Set.univ h := by
    -- Each linear form lies below the corresponding convex combination of the
    -- two finite maxima, so their maximum is convex.
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ c d hc hd _
    apply Finset.sup'_le
    intro i hi
    have x_le : inner ℝ (a i) x ≤ h x := by
      exact Finset.le_sup' (fun j : Option (ZMod N) ↦ inner ℝ (a j) x) hi
    have y_le : inner ℝ (a i) y ≤ h y := by
      exact Finset.le_sup' (fun j : Option (ZMod N) ↦ inner ℝ (a j) y) hi
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left x_le hc)
      (mul_le_mul_of_nonneg_left y_le hd)
  have h_continuous : Continuous h := by
    -- Finite maxima of continuous linear forms are continuous.
    dsimp only [h]
    exact Continuous.finset_sup'_apply indices_nonempty
      (fun _ _ ↦ continuous_const.inner continuous_id)
  have f_convex : ConvexOn ℝ Set.univ f := by
    -- Squaring preserves convexity on a nonnegative convex function, and the
    -- remaining scalar is positive.
    have square_convex := h_convex.pow (fun z _ ↦ h_nonneg z) 2
    have scaled_convex := ConvexOn.smul (inv_nonneg.mpr denominator_pos.le) square_convex
    change ConvexOn ℝ Set.univ (fun z ↦ h z ^ 2 / (2 * α))
    simpa only [Pi.smul_apply, Pi.pow_apply, div_eq_mul_inv, smul_eq_mul, mul_comm] using scaled_convex
  have f_continuous : Continuous f := by
    -- The max-square formula is a quotient by one nonzero constant.
    change Continuous (fun z ↦ h z ^ 2 / (2 * α))
    exact (h_continuous.pow 2).div_const (2 * α)
  have f_closed_epigraph : IsClosed {q : E × ℝ | f q.1 ≤ q.2} := by
    -- Continuity gives the closed epigraph required by the project predicate.
    simpa only [Set.mem_univ, true_and] using
      (isClosed_univ.epigraph f_continuous.continuousOn)
  have h_zero : h 0 = 0 := by
    -- Every linear form vanishes at the origin.
    dsimp only [h]
    apply Finset.sup'_eq_of_forall
    intro i _
    simp only [inner_zero_right]
  have f_zero : f 0 = 0 := by
    change h 0 ^ 2 / (2 * α) = 0
    rw [h_zero]
    norm_num
  have f_nonneg (z : E) : 0 ≤ f z := by
    exact div_nonneg (sq_nonneg (h z)) denominator_pos.le
  -- Reindex the active cells by `Fin` to match the piecewise-quadratic API.
  let e := Fintype.equivFin (Option (ZMod N))
  let cells : Fin (Fintype.card (Option (ZMod N))) → Set E := fun i ↦
    {z | ∀ j, inner ℝ (a (e.symm j)) z ≤ inner ℝ (a (e.symm i)) z}
  let q : Fin (Fintype.card (Option (ZMod N))) → E →L[ℝ] E := fun i ↦
    α⁻¹ • InnerProductSpace.rankOne ℝ (a (e.symm i)) (a (e.symm i))
  let l : Fin (Fintype.card (Option (ZMod N))) → E := fun _ ↦ 0
  let c : Fin (Fintype.card (Option (ZMod N))) → ℝ := fun _ ↦ 0
  have cells_polyhedral (i : Fin (Fintype.card (Option (ZMod N)))) :
      Set.IsPolyhedral (cells i) := by
    -- A cell is the finite intersection saying that its chosen form dominates
    -- every competing form.
    rw [Set.isPolyhedral_iff]
    refine ⟨Fintype.card (Option (ZMod N)),
      fun j ↦ a (e.symm j) - a (e.symm i), fun _ ↦ 0, ?_⟩
    ext z
    simp only [cells, Set.mem_ofPred_eq, inner_sub_left, sub_nonpos]
  have cells_cover (z : E) : ∃ i, z ∈ cells i := by
    -- Choose a form attaining the finite maximum and use its maximizing
    -- inequality as the cell-membership certificate.
    obtain ⟨r, _, maximum_eq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.univ) indices_nonempty (fun i ↦ inner ℝ (a i) z)
    refine ⟨e r, ?_⟩
    dsimp only [cells, Set.mem_ofPred_eq]
    intro j
    have competitor_le := Finset.le_sup'
      (fun i : Option (ZMod N) ↦ inner ℝ (a i) z)
      (Finset.mem_univ (e.symm j))
    rw [maximum_eq] at competitor_le
    simpa only [Equiv.symm_apply_apply] using competitor_le
  have h_eq_on_cell (i : Fin (Fintype.card (Option (ZMod N))))
      (z : E) (hz : z ∈ cells i) :
      h z = inner ℝ (a (e.symm i)) z := by
    -- Cell membership supplies the upper bound, while the active form itself
    -- supplies the reverse finite-maximum bound.
    apply le_antisymm
    · dsimp only [h]
      dsimp only [cells, Set.mem_ofPred_eq] at hz
      apply Finset.sup'_le
      intro r _
      simpa only [Equiv.symm_apply_apply] using hz (e r)
    · dsimp only [h]
      exact Finset.le_sup'
        (fun r : Option (ZMod N) ↦ inner ℝ (a r) z)
        (Finset.mem_univ (e.symm i))
  have quadratic_formula (i : Fin (Fintype.card (Option (ZMod N))))
      (z : E) (hz : z ∈ cells i) :
      f z = inner ℝ (q i z) z / 2 + inner ℝ (l i) z + c i := by
    -- On one active cell the finite maximum is one linear form, whose square
    -- is represented by the corresponding scaled rank-one quadratic map.
    change h z ^ 2 / (2 * α) = _
    rw [h_eq_on_cell i z hz]
    simp only [q, l, c, smul_apply,
      InnerProductSpace.rankOne_apply, real_inner_smul_left, inner_zero_left, add_zero]
    field_simp [alpha_pos.ne']
  have piecewise : IsFiniteClosedConvexPiecewiseQuadratic f := by
    -- Assemble the convexity, closedness, finite cover, and cell formulas.
    rw [finiteClosedConvexPiecewiseQuadratic_iff]
    exact ⟨f_convex, f_closed_epigraph,
      Fintype.card (Option (ZMod N)), cells, q, l, c, cells_cover,
      fun i ↦ ⟨cells_polyhedral i, quadratic_formula i⟩⟩
  refine ⟨f, piecewise, f_zero, f_nonneg, ?_⟩
  intro t ht i
  have h_ray : h (t • p i) = t * α := by
    -- At a nonnegative point of the `i`th ray, its own form has value `t * α`
    -- and every other form is no larger.
    apply le_antisymm
    · dsimp only [h]
      apply Finset.sup'_le
      intro r _
      cases r with
      | none =>
          simp only [a, Option.elim_none, inner_zero_left]
          exact mul_nonneg ht alpha_pos.le
      | some j =>
          change inner ℝ (n j) (t • p i) ≤ t * α
          rw [inner_smul_right]
          by_cases hji : j = i
          · subst j
            rw [self_eq]
          · exact mul_le_mul_of_nonneg_left (active i j hji).le ht
    · have selected_le := Finset.le_sup'
        (fun r : Option (ZMod N) ↦ inner ℝ (a r) (t • p i))
        (Finset.mem_univ (some i))
      simpa only [h, a, Option.elim_some, inner_smul_right, self_eq i] using selected_le
  have ray_value : f (t • p i) = t ^ 2 * α / 2 := by
    -- Substitute the active value and cancel the positive common self-product.
    change h (t • p i) ^ 2 / (2 * α) = _
    rw [h_ray]
    field_simp [alpha_pos.ne']
  refine ⟨ray_value, ?_⟩
  intro z
  have selected_le : inner ℝ (n i) z ≤ h z := by
    have form_le := Finset.le_sup'
      (fun r : Option (ZMod N) ↦ inner ℝ (a r) z)
      (Finset.mem_univ (some i))
    simpa only [h, a, Option.elim_some] using form_le
  have scaled_selected_le : t * inner ℝ (n i) z ≤ t * h z :=
    mul_le_mul_of_nonneg_left selected_le ht
  have square_nonneg : 0 ≤ (h z - t * α) ^ 2 := sq_nonneg _
  -- The scalar inequality is the supporting-line inequality for the square on
  -- the nonnegative half-line, after multiplying by the positive denominator.
  rw [ray_value]
  simp only [inner_sub_right, real_inner_smul_left, inner_smul_right, self_eq i]
  change t ^ 2 * α / 2 + (t * inner ℝ (n i) z - t * (t * α)) ≤ h z ^ 2 / (2 * α)
  apply (le_div_iff₀ denominator_pos).2
  nlinarith

end ConsensusADMM
