/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Asphericity
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Seminorm.RowPullback
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Asphericity bounds for finite support functions

The support function of a nonempty finite row family is bounded above by the
Euclidean norm of the vector of row inner products. When the rows span the
space, this pullback seminorm is a norm. For a zero-sum family of `m ≥ 2` rows,
the supporting functionals at the origin contain the pullback dual ball of
radius `1 / √(m (m - 1))` and lie in the pullback dual unit ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

public section

open scoped BigOperators
open InnerProductSpace

universe u

namespace SupportFunction

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} (a : Fin m → E)

/-- The finite support function is pointwise bounded by the Euclidean
pullback seminorm coming from the row inner-product map. -/
theorem range_toReal_le_rowPullback
    (hm : 0 < m) :
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a)
    ∀ x : E, (support_function_primal (Set.range a) x).toReal ≤ p x := by
  let p : Seminorm ℝ E := Seminorm.comp (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))) (rowInnerMap a)
  change ∀ x : E, (support_function_primal (Set.range a) x).toReal ≤ p x
  intro x
  have hnonempty : (Set.range fun i : Fin m ↦ inner ℝ (a i) x).Nonempty := by
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hm
    exact ⟨inner ℝ (a i) x, ⟨i, rfl⟩⟩
  -- Each coordinate of the Euclidean row vector is bounded by its Euclidean norm.
  have hcoord_bound (i : Fin m) : inner ℝ (a i) x ≤ p x := by
    have hbasis :
        |inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) (rowInnerMap a x)| ≤
          ‖rowInnerMap a x‖ := by
      calc
        |inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) (rowInnerMap a x)| ≤
            ‖(EuclideanSpace.basisFun (Fin m) ℝ) i‖ * ‖rowInnerMap a x‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖rowInnerMap a x‖ := by simp
    have hcoord :
        inner ℝ (a i) x ≤ ‖rowInnerMap a x‖ := by
      have hrewrite :
          inner ℝ (a i) x =
            inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) (rowInnerMap a x) := by
        calc
          inner ℝ (a i) x = rowInnerMap a x i := by simp [rowInnerMap_apply]
          _ = inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) (rowInnerMap a x) := by
                symm
                simpa using
                  (EuclideanSpace.basisFun_inner
                    (ι := Fin m) (𝕜 := ℝ) (x := rowInnerMap a x) (i := i))
      calc
        inner ℝ (a i) x =
            inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) (rowInnerMap a x) := hrewrite
        _ ≤ |inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) (rowInnerMap a x)| :=
              le_abs_self _
        _ ≤ ‖rowInnerMap a x‖ := hbasis
    simpa [p] using hcoord
  -- The support value is the supremum of those coordinates, so the same bound passes to `sSup`.
  rw [support_function_primal_range_toReal_eq_sSup_inner]
  exact csSup_le hnonempty fun b hb ↦ by
    rcases hb with ⟨i, rfl⟩
    exact hcoord_bound i

/-- For a nonempty row family, every supporting functional at zero of the finite range support
function belongs to the dual closed ball of radius `1` for the pullback seminorm. -/
theorem _root_.supporting_functional_mem_dualClosedBall_one
    (hm : 0 < m) {g : StrongDual ℝ E}
    (hg : ∀ y : E, (support_function_primal (Set.range a) (0 : E)).toReal + g y ≤
      (support_function_primal (Set.range a) y).toReal) :
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a)
    g ∈ dualClosedBall p 1 := by
  let p : Seminorm ℝ E := Seminorm.comp (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))) (rowInnerMap a)
  change g ∈ dualClosedBall p 1
  rw [mem_dualClosedBall_iff]
  have hzero : (support_function_primal (Set.range a) (0 : E)).toReal = 0 := by
    have hrows : (Set.range a).Nonempty :=
      Set.range_nonempty_iff_nonempty.mpr (Fin.pos_iff_nonempty.mp hm)
    rw [support_function_primal_zero_eq_zero_of_nonempty hrows, EReal.toReal_zero]
  intro x
  have hx_upper :
      g x ≤ p x := by
    have hx_support : g x ≤ (support_function_primal (Set.range a) x).toReal := by
      linarith [hg x, hzero]
    calc
      g x ≤ (support_function_primal (Set.range a) x).toReal := hx_support
      _ ≤ p x := range_toReal_le_rowPullback (a := a) hm x
  have hx_lower :
      -p x ≤ g x := by
    have hneg_upper :
        g (-x) ≤ p (-x) := by
      have hneg_support : g (-x) ≤ (support_function_primal (Set.range a) (-x)).toReal := by
        linarith [hg (-x), hzero]
      calc
        g (-x) ≤ (support_function_primal (Set.range a) (-x)).toReal := hneg_support
        _ ≤ p (-x) := range_toReal_le_rowPullback (a := a) hm (-x)
    have hneg_upper' : -g x ≤ p x := by
      simpa [p] using hneg_upper
    linarith
  simpa [p] using (abs_le.mpr ⟨hx_lower, hx_upper⟩)

/-- A functional in the pullback dual ball vanishes on the kernel of the row map. -/
private theorem dualFunctional_eq_zero_on_rowKernel
    {γ : ℝ} {g : StrongDual ℝ E}
    (hg : g ∈ dualClosedBall
      (Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a))
      γ) :
    ∀ x : E, rowInnerMap a x = 0 → g x = 0 := by
  -- Rewrite the dual-ball hypothesis as the pointwise bound defining the pullback dual ball.
  rw [mem_dualClosedBall_iff] at hg
  intro x hx
  have hbound := hg x
  -- If the row map vanishes, the pullback seminorm vanishes as well.
  have hp :
      (Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a)) x = 0 := by
    simp [Seminorm.comp_apply, hx]
  have habs : |g x| ≤ 0 := by
    simpa [hp] using hbound
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

/-- Once a dual-ball functional kills the row kernel, it depends only on
the row-image point. -/
private theorem dualFunctional_eq_of_rowMap_eq
    {γ : ℝ} {g : StrongDual ℝ E}
    (hg : g ∈ dualClosedBall
      (Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a))
      γ)
    {x y : E} (hxy : rowInnerMap a x = rowInnerMap a y) :
    g x = g y := by
  -- Compare `x` and `y` through their difference, which lies in the row-kernel.
  have hkernel : rowInnerMap a (x - y) = 0 := by
    simp [LinearMap.map_sub, hxy]
  have hzero :
      g (x - y) = 0 :=
    dualFunctional_eq_zero_on_rowKernel (a := a) hg (x - y) hkernel
  have hsub : g x - g y = 0 := by
    simpa using hzero
  linarith

/-- The pullback dual-ball estimate descends the functional to the row
range with the same operator-norm bound. -/
private theorem dualFunctional_descends_to_rowRange
    {γ : ℝ} (hγ : 0 ≤ γ) {g : StrongDual ℝ E}
    (hg : g ∈ dualClosedBall
      (Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a))
      γ) :
    ∃ ψ : StrongDual ℝ (LinearMap.range (rowInnerMap a)),
      (∀ x : E, ψ ((rowInnerMap a).rangeRestrict x) = g x) ∧ ‖ψ‖ ≤ γ := by
  classical
  let pre : LinearMap.range (rowInnerMap a) → E := fun z =>
    Classical.choose ((LinearMap.surjective_rangeRestrict (f := rowInnerMap a)) z)
  have hpre : ∀ z : LinearMap.range (rowInnerMap a),
      (rowInnerMap a).rangeRestrict (pre z) = z := by
    intro z
    exact Classical.choose_spec ((LinearMap.surjective_rangeRestrict (f := rowInnerMap a)) z)
  let ψlin : LinearMap.range (rowInnerMap a) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ g (pre z)
      map_add' := by
        intro z₁ z₂
        -- The chosen preimages of `z₁ + z₂` and of `z₁`, `z₂` represent the same row-image.
        have hrow :
            rowInnerMap a (pre (z₁ + z₂)) = rowInnerMap a (pre z₁ + pre z₂) := by
          have hrestrict :
              (rowInnerMap a).rangeRestrict (pre (z₁ + z₂)) =
                (rowInnerMap a).rangeRestrict (pre z₁ + pre z₂) := by
            rw [hpre, LinearMap.map_add, hpre, hpre]
          exact congrArg Subtype.val hrestrict
        calc
          g (pre (z₁ + z₂)) = g (pre z₁ + pre z₂) :=
            dualFunctional_eq_of_rowMap_eq (a := a) hg hrow
          _ = g (pre z₁) + g (pre z₂) := by simp
      map_smul' := by
        intro c z
        -- The same row-image comparison also handles scalar multiples.
        have hrow :
            rowInnerMap a (pre (c • z)) = rowInnerMap a (c • pre z) := by
          have hrestrict :
              (rowInnerMap a).rangeRestrict (pre (c • z)) =
                (rowInnerMap a).rangeRestrict (c • pre z) := by
            rw [hpre, LinearMap.map_smul, hpre]
          exact congrArg Subtype.val hrestrict
        calc
          g (pre (c • z)) = g (c • pre z) :=
            dualFunctional_eq_of_rowMap_eq (a := a) hg hrow
          _ = c * g (pre z) := by simp }
  have hg' := (mem_dualClosedBall_iff _ _ _).1 hg
  have hψlin_bound : ∀ z : LinearMap.range (rowInnerMap a), ‖ψlin z‖ ≤ γ * ‖z‖ := by
    intro z
    -- Read the original dual-ball estimate on the chosen preimage and rewrite its seminorm value
    -- as the norm of the row-image point `z`.
    have hbound := hg' (pre z)
    have hp :
        (Seminorm.comp
          (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
          (rowInnerMap a)) (pre z) = ‖z‖ := by
      change ‖rowInnerMap a (pre z)‖ = ‖z‖
      exact congrArg norm (congrArg Subtype.val (hpre z))
    simpa [ψlin, Real.norm_eq_abs, hp] using hbound
  let ψ : StrongDual ℝ (LinearMap.range (rowInnerMap a)) := ψlin.mkContinuous γ hψlin_bound
  refine ⟨ψ, ?_, ?_⟩
  · intro x
    -- The descended functional agrees with `g` because both chosen preimages have the same row
    -- image.
    have hrow :
        rowInnerMap a (pre ((rowInnerMap a).rangeRestrict x)) = rowInnerMap a x := by
      exact congrArg Subtype.val (hpre ((rowInnerMap a).rangeRestrict x))
    calc
      ψ ((rowInnerMap a).rangeRestrict x) = g (pre ((rowInnerMap a).rangeRestrict x)) := by
        rfl
      _ = g x := dualFunctional_eq_of_rowMap_eq (a := a) hg hrow
  · -- Package the same bound as an operator-norm estimate for the descended continuous functional.
    simpa [ψ] using LinearMap.mkContinuous_norm_le ψlin hγ hψlin_bound

/-- After descending to the row range, Hahn-Banach and the Riesz map produce
a coefficient vector on `Fin m` representing the functional on every row-image point. -/
private theorem rowRangeFunctional_has_euclideanCoefficients
    {γ : ℝ} {ψ : StrongDual ℝ (LinearMap.range (rowInnerMap a))}
    (hψ : ‖ψ‖ ≤ γ) :
    ∃ u : EuclideanSpace ℝ (Fin m),
      ‖u‖ ≤ γ ∧
        ∀ y : E,
          ψ ((rowInnerMap a).rangeRestrict y) =
            ∑ i : Fin m, u i * inner ℝ (a i) y := by
  obtain ⟨ψext, hψext_apply, hψext_norm⟩ :=
    exists_extension_norm_eq (LinearMap.range (rowInnerMap a)) ψ
  let u : EuclideanSpace ℝ (Fin m) := (InnerProductSpace.toDual ℝ _).symm ψext
  refine ⟨u, ?_, ?_⟩
  · -- The representing vector inherits the same norm bound through Hahn-Banach and Riesz.
    calc
      ‖u‖ = ‖ψext‖ := by simp [u]
      _ = ‖ψ‖ := hψext_norm
      _ ≤ γ := hψ
  · intro y
    -- Evaluate the Hahn-Banach extension on the row-image and rewrite it by the Riesz formula.
    calc
      ψ ((rowInnerMap a).rangeRestrict y) = ψext ((rowInnerMap a).rangeRestrict y) := by
        symm
        exact hψext_apply ((rowInnerMap a).rangeRestrict y)
      _ = inner ℝ u (rowInnerMap a y) := by
        simp [u]
      _ = ∑ i : Fin m, u i * inner ℝ (a i) y := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl ?_
        intro i hi
        change inner ℝ (u.ofLp i) (inner ℝ (a i) y) = u.ofLp i * inner ℝ (a i) y
        simpa using
          (RCLike.inner_apply' (x := u.ofLp i) (y := inner ℝ (a i) y))

/-- Subtracting the mean from a coefficient vector produces a zero-sum
family. -/
private theorem recentered_coefficients_sum_zero
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin m)) :
    let μ : ℝ := (∑ j : Fin m, u j) / m
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ u i - μ)
    ∑ i : Fin m, v i = 0 := by
  dsimp
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hmul : (m : ℝ) * ((∑ j : Fin m, u j) / m) = ∑ j : Fin m, u j := by
    field_simp [hm_ne]
  -- Expand the centered sum and evaluate the constant term using the cardinality of `Fin m`.
  calc
    ∑ i : Fin m, (u i - (∑ j : Fin m, u j) / m)
        = (∑ i : Fin m, u i) - ∑ i : Fin m, ((∑ j : Fin m, u j) / m) := by
            rw [Finset.sum_sub_distrib]
    _ = (∑ i : Fin m, u i) - (m : ℝ) * ((∑ j : Fin m, u j) / m) := by
            simp
    _ = (∑ i : Fin m, u i) - ∑ j : Fin m, u j := by
            rw [hmul]
    _ = 0 := by
            ring

/-- Recentering the coefficient vector does not change the represented
functional because the row family sums to zero. -/
private theorem recentered_coefficients_preserve_functional
    (hzero_sum : ∑ i : Fin m, a i = 0) (u : EuclideanSpace ℝ (Fin m)) :
    let μ : ℝ := (∑ j : Fin m, u j) / m
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ u i - μ)
    ∀ y : E,
      (∑ i : Fin m, u i * inner ℝ (a i) y) =
        ∑ i : Fin m, v i * inner ℝ (a i) y := by
  dsimp
  intro y
  have hsum_inner : ∑ i : Fin m, inner ℝ (a i) y = 0 := by
    -- Apply the inner product to the zero-sum relation `∑ i, a i = 0`.
    have hinner_zero := congrArg (fun z : E ↦ inner ℝ z y) hzero_sum
    simpa [sum_inner] using hinner_zero
  let μ : ℝ := (∑ j : Fin m, u j) / m
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ u i - μ)
  -- Rewrite the original coefficients as the centered coefficients plus the constant mean shift.
  calc
    ∑ i : Fin m, u i * inner ℝ (a i) y = ∑ i : Fin m, ((v i + μ) * inner ℝ (a i) y) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [v, μ]
    _ = ∑ i : Fin m, (v i * inner ℝ (a i) y + μ * inner ℝ (a i) y) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    _ = (∑ i : Fin m, v i * inner ℝ (a i) y) + ∑ i : Fin m, μ * inner ℝ (a i) y := by
      rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin m, v i * inner ℝ (a i) y) + μ * ∑ i : Fin m, inner ℝ (a i) y := by
      rw [Finset.mul_sum]
    _ = ∑ i : Fin m, v i * inner ℝ (a i) y := by
      rw [hsum_inner, mul_zero, add_zero]
    _ = ∑ i : Fin m, (u i - (∑ j : Fin m, u j) / m) * inner ℝ (a i) y := by
      simp [v, μ]

/-- Recentering a coefficient vector subtracts exactly the variance term
`m * μ^2` from the sum of squares. -/
private theorem recentered_coefficients_sq_sum
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin m)) :
    let μ : ℝ := (∑ j : Fin m, u j) / m
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ u i - μ)
    ∑ i : Fin m, (v i) ^ 2 = ∑ i : Fin m, (u i) ^ 2 - (m : ℝ) * μ ^ 2 := by
  dsimp
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hsum_u :
      ∑ i : Fin m, u i = (m : ℝ) * ((∑ j : Fin m, u j) / m) := by
    field_simp [hm_ne]
  -- Expand the centered square coordinatewise and collect the constant and linear terms.
  calc
    ∑ i : Fin m, (u i - (∑ j : Fin m, u j) / m) ^ 2
        = ∑ i : Fin m,
            (((u i) ^ 2 - 2 * ((∑ j : Fin m, u j) / m) * u i) +
              ((∑ j : Fin m, u j) / m) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
    _ = (∑ i : Fin m, ((u i) ^ 2 - 2 * ((∑ j : Fin m, u j) / m) * u i)) +
          ∑ i : Fin m, ((∑ j : Fin m, u j) / m) ^ 2 := by
            rw [Finset.sum_add_distrib]
    _ = ((∑ i : Fin m, (u i) ^ 2) - ∑ i : Fin m, 2 * ((∑ j : Fin m, u j) / m) * u i) +
          ∑ i : Fin m, ((∑ j : Fin m, u j) / m) ^ 2 := by
            rw [Finset.sum_sub_distrib]
    _ = ((∑ i : Fin m, (u i) ^ 2) - (2 * ((∑ j : Fin m, u j) / m)) * (∑ i : Fin m, u i)) +
          (m : ℝ) * ((∑ j : Fin m, u j) / m) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
            rw [Fintype.card_fin, nsmul_eq_mul]
    _ = ((∑ i : Fin m, (u i) ^ 2) -
          (2 * ((∑ j : Fin m, u j) / m)) * ((m : ℝ) * ((∑ j : Fin m, u j) / m))) +
          (m : ℝ) * ((∑ j : Fin m, u j) / m) ^ 2 := by
            nth_rewrite 2 [hsum_u]
            rfl
    _ = ∑ i : Fin m, (u i) ^ 2 - (m : ℝ) * (((∑ j : Fin m, u j) / m) ^ 2) := by
            ring

/-- A zero-sum coefficient family satisfies the sharp one-coordinate square
estimate coming from the complement-sum Cauchy-Schwarz argument. -/
private theorem mul_sq_le_pred_mul_sum_sq_of_sum_eq_zero
    (hm : 2 ≤ m) {v : EuclideanSpace ℝ (Fin m)}
    (hsum : ∑ i : Fin m, v i = 0) :
    ∀ i : Fin m, (m : ℝ) * (v i) ^ 2 ≤ (m - 1 : ℝ) * (∑ j : Fin m, (v j) ^ 2) := by
  intro i
  let s : Finset (Fin m) := Finset.univ.erase i
  have hsum_erase : s.sum (fun j ↦ v j) = -v i := by
    -- Isolate the `i`-th coefficient from the zero-sum relation.
    have hsplit := hsum
    dsimp [s] at hsplit ⊢
    rw [← Finset.sum_erase_add (Finset.univ) (fun j : Fin m ↦ v j) (Finset.mem_univ i)] at hsplit
    linarith
  have hsq_erase :
      (s.sum fun j ↦ v j) ^ 2 ≤
        (s.card : ℝ) * (s.sum fun j ↦ (v j) ^ 2) := by
    -- Apply the finite Cauchy-Schwarz estimate on the complement of `{i}`.
    simpa [s] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j : Fin m ↦ v j))
  have hcard :
      (s.card : ℝ) = (m - 1 : ℝ) := by
    have hm_one : 1 ≤ m := by
      linarith
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub hm_one]
    norm_num
  have hsq_i :
      (v i) ^ 2 ≤ (m - 1 : ℝ) * (s.sum fun j ↦ (v j) ^ 2) := by
    simpa [hsum_erase, hcard, sq] using hsq_erase
  have hsq_split :
      ∑ j : Fin m, (v j) ^ 2 = (v i) ^ 2 + s.sum (fun j ↦ (v j) ^ 2) := by
    -- Split the total squared mass into the chosen coordinate and its complement.
    dsimp [s]
    nth_rewrite 1 [← Finset.sum_erase_add
      (Finset.univ) (fun j : Fin m ↦ (v j) ^ 2) (Finset.mem_univ i)]
    ring
  have hm_real : (2 : ℝ) ≤ m := by
    exact_mod_cast hm
  nlinarith [hsq_i, hsq_split]

/-- The sharp square bound on a zero-sum family implies that shifting every
coordinate by `1 / m` makes the family nonnegative. -/
private theorem zero_sum_small_sq_sum_shift_nonneg
    (hm : 2 ≤ m) {v : EuclideanSpace ℝ (Fin m)}
    (hsum : ∑ i : Fin m, v i = 0)
    (hsmall : ∑ i : Fin m, (v i) ^ 2 ≤ 1 / ((m : ℝ) * (m - 1 : ℝ))) :
    ∀ i : Fin m, 0 ≤ v i + 1 / (m : ℝ) := by
  intro i
  have hm_real : (2 : ℝ) ≤ m := by
    exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := by
    linarith
  have hm_sub_nonneg : 0 ≤ (m - 1 : ℝ) := by
    nlinarith
  have hm_sub_ne : (m - 1 : ℝ) ≠ 0 := by
    nlinarith
  have hcoord :=
    mul_sq_le_pred_mul_sum_sq_of_sum_eq_zero (m := m) hm hsum i
  have hsq : (v i) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    -- Feed the sharp coordinate inequality the global smallness bound on `∑ v_i^2`.
    have hcoord' : (m : ℝ) * (v i) ^ 2 ≤ 1 / (m : ℝ) := by
      calc
        (m : ℝ) * (v i) ^ 2 ≤ (m - 1 : ℝ) * (∑ j : Fin m, (v j) ^ 2) := hcoord
        _ ≤ (m - 1 : ℝ) * (1 / ((m : ℝ) * (m - 1 : ℝ))) := by
              gcongr
        _ = 1 / (m : ℝ) := by
              field_simp [hm_ne, hm_sub_ne]
    have hmul : (m : ℝ) ^ 2 * (v i) ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hcoord' hm_pos.le
      simpa [pow_two, hm_ne, mul_assoc, mul_left_comm, mul_comm, one_div] using this
    have hsq' : (v i) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ (show 0 < (m : ℝ) ^ 2 by positivity)]
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hpow : 1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 := by
      field_simp [hm_ne]
    rw [← hpow]
    exact hsq'
  by_contra hneg
  have hneg' : v i + 1 / (m : ℝ) < 0 := lt_of_not_ge hneg
  have hupper : 1 / (m : ℝ) < -v i := by
    linarith
  have hsq_lt : (1 / (m : ℝ)) ^ 2 < (v i) ^ 2 := by
    have hdiv_pos : 0 < 1 / (m : ℝ) := by
      positivity
    have : (1 / (m : ℝ)) ^ 2 < (-v i) ^ 2 := by
      nlinarith [hupper, hdiv_pos]
    simpa [sq] using this
  linarith

/-- Shifting a zero-sum family by the barycenter packages it as a point of
the standard simplex. -/
private theorem centered_shift_to_stdSimplex
    (hm : 0 < m) {v : EuclideanSpace ℝ (Fin m)}
    (hsum : ∑ i : Fin m, v i = 0)
    (hshift : ∀ i : Fin m, 0 ≤ v i + 1 / (m : ℝ)) :
    ∃ theta : Convexity.StdSimplex ℝ (Fin m), ∀ i : Fin m, theta.weights i = v i + 1 / (m : ℝ) := by
  let w : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i : Fin m ↦ v i + 1 / (m : ℝ))
  have hw_nonneg : 0 ≤ w := by
    -- The shifted coordinates are nonnegative by hypothesis.
    intro i
    simpa [w] using hshift i
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hw_total : w.sum (fun _ r ↦ r) = 1 := by
    have hconst : ∑ i : Fin m, (1 / (m : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simpa [one_div] using (mul_inv_cancel₀ hm_ne)
    -- The zero-sum relation makes the shifted coefficients add up to `1`.
    calc
      w.sum (fun _ r ↦ r) = ∑ i : Fin m, (v i + 1 / (m : ℝ)) := by
        simp [w, Finsupp.sum_fintype]
      _ = (∑ i : Fin m, v i) + ∑ i : Fin m, (1 / (m : ℝ)) := by
        rw [Finset.sum_add_distrib]
      _ = 1 := by rw [hsum, zero_add, hconst]
  refine ⟨{ weights := w, nonneg := hw_nonneg, total := hw_total }, ?_⟩
  intro i
  simp [w]

/-- Every simplex-weighted average of the row inner products is bounded by
the finite support function. -/
private theorem simplex_weighted_inner_le_supportFunction
    (_hm : 0 < m) (theta : Convexity.StdSimplex ℝ (Fin m)) (y : E) :
    ∑ i : Fin m, theta.weights i * inner ℝ (a i) y ≤
      (support_function_primal (Set.range a) y).toReal := by
  have hweights_total : ∑ i : Fin m, theta.weights i = 1 := by
    simpa [Finsupp.sum_fintype] using theta.total
  have hcoord (i : Fin m) : inner ℝ (a i) y ≤ (support_function_primal (Set.range a) y).toReal := by
    -- Each row inner product is one element of the finite set whose supremum defines the support.
    rw [support_function_primal_range_toReal_eq_sSup_inner (a := a) (x := y)]
    exact le_csSup (Finite.bddAbove_range fun j : Fin m ↦ inner ℝ (a j) y) (Set.mem_range_self i)
  calc
    ∑ i : Fin m, theta.weights i * inner ℝ (a i) y ≤
        ∑ i : Fin m, theta.weights i * (support_function_primal (Set.range a) y).toReal := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_left (hcoord i) (theta.nonneg i)
    _ = (∑ i : Fin m, theta.weights i) * (support_function_primal (Set.range a) y).toReal := by
          rw [Finset.sum_mul]
    _ = (support_function_primal (Set.range a) y).toReal := by simp [hweights_total]

/-- For a zero-sum family of `m ≥ 2` rows, every functional in the pullback dual closed ball
of radius `1 / √(m (m - 1))` supports the finite range support function at zero. -/
theorem _root_.small_dualClosedBall_subset_supporting_functionals
    (hm : 2 ≤ m) (hzero_sum : ∑ i : Fin m, a i = 0) :
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (rowInnerMap a)
    dualClosedBall p (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ⊆
      {g : StrongDual ℝ E |
        ∀ y : E, (support_function_primal (Set.range a) (0 : E)).toReal + g y ≤
          (support_function_primal (Set.range a) y).toReal} := by
  let p : Seminorm ℝ E :=
    Seminorm.comp (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))) (rowInnerMap a)
  change dualClosedBall p (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ⊆
      {g : StrongDual ℝ E |
        ∀ y : E, (support_function_primal (Set.range a) (0 : E)).toReal + g y ≤
          (support_function_primal (Set.range a) y).toReal}
  intro g hg
  have hgamma0_nonneg : 0 ≤ 1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ)) := by
    positivity
  obtain ⟨ψ, hψ_apply, hψ_norm⟩ :=
    dualFunctional_descends_to_rowRange (a := a) hgamma0_nonneg hg
  obtain ⟨u, hu_norm, hu_apply⟩ :=
    rowRangeFunctional_has_euclideanCoefficients (a := a) hψ_norm
  have hm_pos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  let μ : ℝ := (∑ j : Fin m, u j) / m
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ u i - μ)
  have hv_sum_zero : ∑ i : Fin m, v i = 0 := by
    -- Subtracting the mean produces a zero-sum coefficient family.
    simpa [μ, v] using recentered_coefficients_sum_zero (m := m) hm_pos u
  have hv_apply :
      ∀ y : E,
        (∑ i : Fin m, u i * inner ℝ (a i) y) =
          ∑ i : Fin m, v i * inner ℝ (a i) y := by
    -- The zero-sum relation on the row family removes the constant mean shift exactly.
    simpa [μ, v] using recentered_coefficients_preserve_functional (a := a) hzero_sum u
  have hg_apply_centered :
      ∀ y : E, g y = ∑ i : Fin m, v i * inner ℝ (a i) y := by
    intro y
    calc
      g y = ψ ((rowInnerMap a).rangeRestrict y) := by
        symm
        exact hψ_apply y
      _ = ∑ i : Fin m, u i * inner ℝ (a i) y := hu_apply y
      _ = ∑ i : Fin m, v i * inner ℝ (a i) y := hv_apply y
  have hv_sq_sum :
      ∑ i : Fin m, (v i) ^ 2 = ∑ i : Fin m, (u i) ^ 2 - (m : ℝ) * μ ^ 2 := by
    -- The variance identity measures the change in squared norm under centering.
    simpa [μ, v] using recentered_coefficients_sq_sum (m := m) hm_pos u
  have hu_sq_sum_le :
      ∑ i : Fin m, (u i) ^ 2 ≤ 1 / ((m : ℝ) * (m - 1 : ℝ)) := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, (u i) ^ 2 := by
      exact Finset.sum_nonneg fun i hi ↦ sq_nonneg (u i)
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin m, (u i) ^ 2 := by
      have hnorm : ‖u‖ = Real.sqrt (∑ i : Fin m, (u i) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_eq u)
      calc
        ‖u‖ ^ 2 = (Real.sqrt (∑ i : Fin m, (u i) ^ 2)) ^ 2 := by rw [hnorm]
        _ = ∑ i : Fin m, (u i) ^ 2 := by rw [Real.sq_sqrt hsum_nonneg]
    have hprod_pos : 0 < (m : ℝ) * (m - 1 : ℝ) := by
      have hm_real : (2 : ℝ) ≤ m := by
        exact_mod_cast hm
      nlinarith
    have hgamma_sq :
        (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ^ 2 =
          1 / ((m : ℝ) * (m - 1 : ℝ)) := by
      have hsqrt_ne : Real.sqrt ((m : ℝ) * (m - 1 : ℝ)) ≠ 0 := by
        exact ne_of_gt (Real.sqrt_pos_of_pos hprod_pos)
      calc
        (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ^ 2
            = 1 / (Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ^ 2 := by
                field_simp [hsqrt_ne]
        _ = 1 / ((m : ℝ) * (m - 1 : ℝ)) := by
              rw [Real.sq_sqrt (le_of_lt hprod_pos)]
    have hnorm_sq_le :
        ‖u‖ ^ 2 ≤ (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ^ 2 := by
      -- Square the descended operator-norm bound to get the sum-of-squares estimate on `u`.
      have hsq := mul_self_le_mul_self (norm_nonneg u) hu_norm
      simpa [pow_two] using hsq
    rwa [hnorm_sq, hgamma_sq] at hnorm_sq_le
  have hv_sq_sum_le :
      ∑ i : Fin m, (v i) ^ 2 ≤ 1 / ((m : ℝ) * (m - 1 : ℝ)) := by
    have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
    have hmu_nonneg : 0 ≤ (m : ℝ) * μ ^ 2 := by
      exact mul_nonneg hm_nonneg (sq_nonneg μ)
    -- The centered vector loses the nonnegative variance term `m * μ^2`.
    nlinarith [hv_sq_sum, hu_sq_sum_le, hmu_nonneg]
  have hv_shift_nonneg : ∀ i : Fin m, 0 ≤ v i + 1 / (m : ℝ) := by
    -- The sharp coordinate bound makes the shifted coefficients nonnegative.
    exact zero_sum_small_sq_sum_shift_nonneg (m := m) hm hv_sum_zero hv_sq_sum_le
  obtain ⟨theta, htheta_apply⟩ :=
    centered_shift_to_stdSimplex (m := m) hm_pos hv_sum_zero hv_shift_nonneg
  have hzero : (support_function_primal (Set.range a) (0 : E)).toReal = 0 := by
    have hrows : (Set.range a).Nonempty :=
      Set.range_nonempty_iff_nonempty.mpr (Fin.pos_iff_nonempty.mp hm_pos)
    rw [support_function_primal_zero_eq_zero_of_nonempty hrows, EReal.toReal_zero]
  have hg_apply_theta :
      ∀ y : E, g y = ∑ i : Fin m, theta.weights i * inner ℝ (a i) y := by
    intro y
    have hsum_inner : ∑ i : Fin m, inner ℝ (a i) y = 0 := by
      -- The row family still sums to zero after pairing with `y`.
      have hinner_zero := congrArg (fun z : E ↦ inner ℝ z y) hzero_sum
      simpa [sum_inner] using hinner_zero
    -- Replace `v_i` by `θ_i - 1 / m` and cancel the constant shift with `∑ a_i = 0`.
    calc
      g y = ∑ i : Fin m, v i * inner ℝ (a i) y := hg_apply_centered y
      _ = ∑ i : Fin m, ((theta.weights i - 1 / (m : ℝ)) * inner ℝ (a i) y) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [htheta_apply i]
            ring
      _ = ∑ i : Fin m, theta.weights i * inner ℝ (a i) y -
            ∑ i : Fin m, (1 / (m : ℝ)) * inner ℝ (a i) y := by
            calc
              ∑ i : Fin m, (theta.weights i - 1 / (m : ℝ)) * inner ℝ (a i) y
                  = ∑ i : Fin m,
                      (theta.weights i * inner ℝ (a i) y -
                        (1 / (m : ℝ)) * inner ℝ (a i) y) := by
                          refine Finset.sum_congr rfl ?_
                          intro i hi
                          ring
              _ = ∑ i : Fin m, theta.weights i * inner ℝ (a i) y -
                    ∑ i : Fin m, (1 / (m : ℝ)) * inner ℝ (a i) y := by
                      rw [Finset.sum_sub_distrib]
      _ = ∑ i : Fin m, theta.weights i * inner ℝ (a i) y -
            (1 / (m : ℝ)) * ∑ i : Fin m, inner ℝ (a i) y := by
            rw [Finset.mul_sum]
      _ = ∑ i : Fin m, theta.weights i * inner ℝ (a i) y := by
            rw [hsum_inner, mul_zero, sub_zero]
  intro y
  -- The shifted coefficients are a simplex point, so the represented functional is bounded by the
  -- same support value.
  have hgy :
      g y ≤ (support_function_primal (Set.range a) y).toReal := by
    calc
      g y = ∑ i : Fin m, theta.weights i * inner ℝ (a i) y := hg_apply_theta y
      _ ≤ (support_function_primal (Set.range a) y).toReal :=
        simplex_weighted_inner_le_supportFunction (a := a) hm_pos theta y
  rw [hzero, zero_add]
  exact hgy

/-- For a spanning family of `m ≥ 2` rows whose sum is zero, the Euclidean row pullback
seminorm is a norm. The affine supports at zero of the real range support function lie between
its dual closed balls of radii `1 / √(m (m - 1))` and `1`. -/
theorem range_toReal_isNorm_and_asphericity
    (hm : 2 ≤ m) (hfull_row_rank : Submodule.span ℝ (Set.range a) = ⊤)
    (hzero_sum : ∑ i : Fin m, a i = 0) :
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap).comp
          (LinearMap.pi fun i ↦ (innerSL ℝ (a i)).toLinearMap))
    Seminorm.IsNorm p ∧
      SatisfiesAsphericityCondition
        (fun x ↦ (support_function_primal (Set.range a) x).toReal)
        p
        (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) 1 := by
  let p : Seminorm ℝ E := Seminorm.comp (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))) (rowInnerMap a)
  have hp_norm : Seminorm.IsNorm p :=
    Seminorm.isNorm_comp_rowInnerMap_of_span_eq_top (a := a) hfull_row_rank
  refine ⟨by simpa [p, rowInnerMap] using hp_norm, ?_⟩
  change
    SatisfiesAsphericityCondition
      (fun x ↦ (support_function_primal (Set.range a) x).toReal)
      p
      (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) 1
  have hm_pos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hgamma0_pos : 0 < 1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ)) := by
    refine one_div_pos.mpr <| Real.sqrt_pos_of_pos ?_
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hgamma0_le_one : 1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ)) ≤ 1 := by
    have hsqrt_ge : 1 ≤ Real.sqrt ((m : ℝ) * (m - 1 : ℝ)) := by
      rw [Real.one_le_sqrt]
      have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) * (m - 1 : ℝ)) := by
      exact Real.sqrt_pos_of_pos (by
        have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith)
    exact (div_le_one hsqrt_pos).2 hsqrt_ge
  have hlower :
      dualClosedBall p (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) ⊆
        {g : StrongDual ℝ E |
          ∀ y : E, (support_function_primal (Set.range a) (0 : E)).toReal + g y ≤
            (support_function_primal (Set.range a) y).toReal} := by
    simpa [p] using
      small_dualClosedBall_subset_supporting_functionals (a := a) hm hzero_sum
  have hupper :
      {g : StrongDual ℝ E |
          ∀ y : E, (support_function_primal (Set.range a) (0 : E)).toReal + g y ≤
            (support_function_primal (Set.range a) y).toReal} ⊆
        dualClosedBall p 1 := by
    intro g hg
    exact supporting_functional_mem_dualClosedBall_one (a := a) hm_pos hg
  exact ⟨hgamma0_pos, hgamma0_le_one, hlower, hupper⟩

end SupportFunction
