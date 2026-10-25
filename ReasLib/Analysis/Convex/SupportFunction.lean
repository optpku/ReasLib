/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Support function

The support function of a set in a real vector space, its primal realization on a real inner
product space, and the invariance of the primal support function under topological closure and
convex hull.
-/

universe u

open InnerProductSpace (toDualMap)

@[expose] public section

namespace SupportFunction

section Dual

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The support function of a set `C` in a real vector space `E`, the extended-real-valued
function on the dual space `Module.Dual ℝ E` that sends a dual vector `y` to the supremum of the
pairings `y x` over `x ∈ C`. -/
noncomputable def support_function (C : Set E) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup ((fun x : E ↦ (y x : EReal)) '' C)

/-- Evaluating the support function of `C` at a dual vector `y` gives the supremum of the
pairings `y x` over `x ∈ C`. -/
@[simp]
lemma support_function_apply (C : Set E) (y : Module.Dual ℝ E) :
    support_function C y = sSup ((fun x : E ↦ (y x : EReal)) '' C) :=
  rfl

/-- The support function of a nonempty finite set is the maximum of its dual pairings. -/
theorem support_function_finset_eq_sup' (s : Finset E) (hs : s.Nonempty) (y : Module.Dual ℝ E) :
    support_function (s : Set E) y = s.sup' hs (fun b ↦ (y b : EReal)) := by
  rw [support_function_apply, ← Finset.sup'_eq_csSup_image s hs]

/-- The support function of a linear image is the support function of the original set
at the pullback of the functional. -/
theorem support_function_image
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : E →ₗ[ℝ] W) (A : Set E) (l : Module.Dual ℝ W) :
    support_function (T '' A) l = support_function A (l.comp T) := by
  rw [support_function_apply, support_function_apply, Set.image_image]
  rfl

/-- The support function of an indexed union is the indexed supremum of the support functions. -/
theorem support_function_iUnion_apply
    {κ : Type*} (A : κ → Set E) (l : Module.Dual ℝ E) :
    support_function (⋃ i : κ, A i) l = ⨆ i : κ, support_function (A i) l := by
  rw [support_function_apply, Set.image_iUnion, sSup_iUnion]
  simp_rw [support_function_apply]

/-- A linear functional has the same support function on a set and on its convex hull. -/
theorem support_function_convexHull_dual_apply (A : Set E) (l : Module.Dual ℝ E) :
    support_function (convexHull ℝ A) l = support_function A l := by
  rw [support_function_apply, support_function_apply]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzA, hzy⟩ :=
      (LinearMap.convexOn l (convex_univ : Convex ℝ (Set.univ : Set E))).exists_ge_of_mem_convexHull
        (Set.subset_univ A) hy
    exact
      (show (l y : EReal) ≤ (l z : EReal) from by exact_mod_cast hzy).trans <|
        le_sSup ⟨z, hzA, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_sSup ⟨y, subset_convexHull ℝ A hy, rfl⟩

end Dual

section Primal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal support function of a set `C` in a real inner product space, obtained by
evaluating the support function along the Riesz map `toDualMap ℝ E`. -/
noncomputable abbrev support_function_primal (C : Set E) : E → EReal :=
  fun x ↦ support_function C (toDualMap ℝ E x)

/-- Evaluating the primal support function of `C` at `x` is the support function of `C` at the
dual vector corresponding to `x`. -/
@[simp]
theorem support_function_primal_apply (C : Set E) (x : E) :
    support_function_primal C x = support_function C (toDualMap ℝ E x) :=
  rfl

/-- The primal support function equals the supremum of the inner-product pairings with the points
of the set. -/
theorem support_function_eq_sSup (C : Set E) (x : E) :
    support_function_primal C x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C) := by
  simp [support_function_primal, support_function_apply]

/-- The primal support function is the pointwise supremum of the dual evaluations indexed by
the points of the set. -/
lemma support_function_primal_eq_iSup (C : Set E) :
    support_function_primal C =
      fun x ↦ ⨆ c : C, ((((toDualMap ℝ E c.1) x : ℝ) : EReal)) := by
  funext x
  rw [support_function_eq_sSup, sSup_image, iSup_subtype]
  simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]

/-- The primal support function of any subset of a real inner product space is lower
semicontinuous and has a convex real epigraph. -/
theorem support_function_closed_and_convex (C : Set E) :
    LowerSemicontinuous (support_function_primal C) ∧
      is_convex_function (support_function_primal C) := by
  rw [support_function_primal_eq_iSup]
  constructor
  · exact lowerSemicontinuous_iSup fun c ↦
      continuous_real_isClosed (toDualMap ℝ E c.1).continuous
  · exact is_convex_function_iSup fun c ↦
      Function.toEReal_isConvexFunction
        (LinearMap.convexOn (toDualMap ℝ E c.1).toLinearMap convex_univ)

/-- The primal support function of any subset of a real inner product space is lower
semicontinuous. -/
theorem support_function_lowerSemicontinuous (C : Set E) :
    LowerSemicontinuous (support_function_primal C) :=
  (support_function_closed_and_convex C).1

/-- The primal support function of any subset of a real inner product space has a convex real
epigraph. -/
theorem support_function_isConvexFunction (C : Set E) :
    is_convex_function (support_function_primal C) :=
  (support_function_closed_and_convex C).2

/-- Replacing a set by its topological closure does not change its primal support function. -/
lemma support_function_eq_support_function_closure (A : Set E) :
    support_function_primal A = support_function_primal (closure A) := by
  ext x
  rw [support_function_eq_sSup, support_function_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    exact le_sSup ⟨y, subset_closure hyA, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    let f : E → EReal := fun z ↦ (inner ℝ x z : EReal)
    have hf_cont : Continuous f := by
      simpa [f, InnerProductSpace.toDualMap_apply_apply] using
        (continuous_coe_real_ereal.comp (toDualMap ℝ E x).continuous)
    have hsubset : f '' A ⊆ Set.Iic (sSup (f '' A)) := by
      rintro _ ⟨z, hzA, rfl⟩
      exact le_sSup (Set.mem_image_of_mem f hzA)
    have hclosure :
        closure (f '' A) ⊆ Set.Iic (sSup (f '' A)) :=
      closure_minimal hsubset isClosed_Iic
    have hy_mem : f y ∈ closure (f '' A) := by
      exact (image_closure_subset_closure_image hf_cont) ⟨y, hyA, rfl⟩
    exact hclosure hy_mem

/-- Pointwise rewriting companion for closure invariance of the primal support function. -/
@[simp]
theorem support_function_closure_apply (A : Set E) (x : E) :
    support_function_primal (closure A) x = support_function_primal A x := by
  simpa [closure_closure] using
    congrArg (fun f : E → EReal ↦ f x) (support_function_eq_support_function_closure A).symm

/-- Replacing a set by its convex hull does not change its primal support function. -/
lemma support_function_eq_support_function_convexHull (A : Set E) :
    support_function_primal A = support_function_primal (convexHull ℝ A) := by
  ext x
  rw [support_function_eq_sSup, support_function_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    exact le_sSup ⟨y, subset_convexHull ℝ A hyA, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    have hconv :
        ConvexOn ℝ (Set.univ : Set E) (fun z : E ↦ inner ℝ x z) := by
      simpa [InnerProductSpace.toDualMap_apply_apply] using
        LinearMap.convexOn (toDualMap ℝ E x).toLinearMap
          (convex_univ : Convex ℝ (Set.univ : Set E))
    obtain ⟨z, hzA, hzmax⟩ :=
      hconv.exists_ge_of_mem_convexHull (Set.subset_univ A) hyA
    exact
      (show (inner ℝ x y : EReal) ≤ (inner ℝ x z : EReal) from by
        exact_mod_cast hzmax).trans <|
        le_sSup ⟨z, hzA, rfl⟩

/-- Pointwise rewriting companion for convex-hull invariance of the primal support function. -/
@[simp]
theorem support_function_convexHull_apply (A : Set E) (x : E) :
    support_function_primal (convexHull ℝ A) x = support_function_primal A x := by
  simpa [(convex_convexHull ℝ A).convexHull_eq] using
    congrArg (fun f : E → EReal ↦ f x) (support_function_eq_support_function_convexHull A).symm

section ClosedConvex

variable [FiniteDimensional ℝ E]

/-- An inner-product upper bound on every point of a set bounds its primal support function. -/
lemma supportFunctionPrimal_le_of_inner_sub_nonpos (B : Set E) (u p : E)
    (hsep : ∀ b ∈ B, inner ℝ u (b - p) ≤ 0) :
    support_function_primal B u ≤ (inner ℝ u p : EReal) := by
  -- Normalize `support_function_primal B` to the `sSup` formula and bound each pointwise pairing by `⟪u, p⟫`.
  rw [support_function_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨b, hb, rfl⟩
  have hsub : inner ℝ u b - inner ℝ u p ≤ 0 := by
    simpa [inner_sub_right] using hsep b hb
  have hreal : inner ℝ u b ≤ inner ℝ u p := by
    linarith
  have hereal : ((inner ℝ u b : ℝ) : EReal) ≤ ((inner ℝ u p : ℝ) : EReal) := by
    exact_mod_cast hreal
  simpa using hereal

/-- A point outside a nonempty closed convex set gives a direction in which that set has
strictly smaller primal support function than any set containing the point. -/
lemma existsSupportFunctionGapOfMemNotMemClosedConvex (A B : Set E) {x : E} (hxA : x ∈ A)
    (hxB : x ∉ B) (hB_nonempty : B.Nonempty) (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) :
    ∃ u, support_function_primal B u < support_function_primal A u := by
  -- Choose the metric projection of `x` onto `B`; mathlib's projection theorem gives the
  -- variational inequality needed to control the support function of `B`.
  obtain ⟨p, hpB, hpmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hB_nonempty hB_closed.isComplete hB_convex x
  let u : E := x - p
  have hsep : ∀ b ∈ B, inner ℝ u (b - p) ≤ 0 := by
    exact (norm_eq_iInf_iff_real_inner_le_zero hB_convex hpB).1 (by simpa [u] using hpmin)
  have hB_le : support_function_primal B u ≤ (inner ℝ u p : EReal) :=
    supportFunctionPrimal_le_of_inner_sub_nonpos B u p hsep
  -- The witness `x ∈ A` gives the lower bound on `support_function_primal A`.
  have hA_ge : (inner ℝ u x : EReal) ≤ support_function_primal A u := by
    rw [support_function_eq_sSup]
    exact le_sSup ⟨x, hxA, rfl⟩
  have hx_ne_p : x ≠ p := by
    intro hxp
    exact hxB (hxp ▸ hpB)
  have hu_ne_zero : u ≠ 0 := by
    exact sub_ne_zero.mpr hx_ne_p
  have hu_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
    nlinarith [norm_pos_iff.mpr hu_ne_zero]
  -- Rewrite `⟪u, x⟫` as `⟪u, p⟫ + ‖u‖²` to obtain the strict gap.
  have hinner : inner ℝ u x = inner ℝ u p + ‖u‖ ^ (2 : ℕ) := by
    calc
      inner ℝ u x = inner ℝ u (p + u) := by
        have hx_expr : x = p + u := by
          simp [u]
        rw [hx_expr]
      _ = inner ℝ u p + inner ℝ u u := by
        rw [inner_add_right]
      _ = inner ℝ u p + ‖u‖ ^ (2 : ℕ) := by
        simp
  have hp_lt_hx : inner ℝ u p < inner ℝ u x := by
    linarith
  have hcoef_lt : ((inner ℝ u p : ℝ) : EReal) < (inner ℝ u x : EReal) := by
    exact_mod_cast hp_lt_hx
  exact ⟨u, lt_of_le_of_lt hB_le (lt_of_lt_of_le hcoef_lt hA_ge)⟩

/-- Equality of primal support functions implies containment in a closed convex set. -/
lemma subset_of_support_function_eq_of_closed_convex_right
    (A B : Set E) (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) (hσ : support_function_primal A = support_function_primal B) :
    A ⊆ B := by
  intro x hxA
  by_cases hB_nonempty : B.Nonempty
  · by_contra hxB
    -- A counterexample `x ∈ A \ B` yields a strict support-function gap, contradicting `hσ`.
    obtain ⟨u, hgap⟩ :=
      existsSupportFunctionGapOfMemNotMemClosedConvex A B hxA hxB hB_nonempty hB_closed hB_convex
    have hu_eq : support_function_primal A u = support_function_primal B u := congrArg (fun f : E → EReal ↦ f u) hσ
    have hself : support_function_primal B u < support_function_primal B u := by
      have hgap' := hgap
      rw [hu_eq] at hgap'
      exact hgap'
    exact lt_irrefl _ hself
  · have hB_empty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB_nonempty
    -- If `B = ∅`, then equality of support functions forces `A = ∅` as well.
    have hA_ne_bot : support_function_primal A (0 : E) ≠ ⊥ := by
      intro hbot
      have hx_le : (inner ℝ (0 : E) x : EReal) ≤ support_function_primal A (0 : E) := by
        rw [support_function_eq_sSup]
        exact le_sSup ⟨x, hxA, rfl⟩
      rw [hbot] at hx_le
      exact EReal.coe_ne_bot (inner ℝ (0 : E) x) (le_bot_iff.mp hx_le)
    have hzero_eq : support_function_primal A (0 : E) = support_function_primal B (0 : E) := congrArg (fun f : E → EReal ↦ f 0) hσ
    have hB_bot : support_function_primal B (0 : E) = ⊥ := by
      rw [hB_empty, support_function_primal_apply, support_function_apply]
      simp
    exact (hA_ne_bot (hzero_eq.trans hB_bot)).elim

/-- Two closed convex sets are equal if and only if their primal support functions agree. -/
theorem eq_iff_support_function_eq_of_closed_convex
    (A B : Set E) (hA_closed : IsClosed A) (hA_convex : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) :
    A = B ↔ support_function_primal A = support_function_primal B := by
  constructor
  · -- The forward direction is immediate by substitution.
    intro hAB
    subst hAB
    rfl
  · intro hσ
    apply Set.Subset.antisymm
    · exact subset_of_support_function_eq_of_closed_convex_right A B hB_closed hB_convex hσ
    · exact subset_of_support_function_eq_of_closed_convex_right B A hA_closed hA_convex hσ.symm

/-- Closed convex sets with equal primal support functions are equal. -/
theorem eq_of_support_function_eq_of_closed_convex
    (A B : Set E) (hA_closed : IsClosed A) (hA_convex : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_convex : Convex ℝ B)
    (hσ : support_function_primal A = support_function_primal B) :
    A = B :=
  (eq_iff_support_function_eq_of_closed_convex
    A B hA_closed hA_convex hB_closed hB_convex).2 hσ


end ClosedConvex

end Primal

end SupportFunction

/-- The support function of the standard simplex at the algebraic dual vector defined by a
real coordinate vector is the extended-real supremum of its coordinates. -/
theorem support_function_unit_simplex_eq_coordinate_max {n : ℕ} (y : Fin n → ℝ) :
    SupportFunction.support_function (stdSimplex ℝ (Fin n))
        (dotProductEquiv ℝ (Fin n) y) =
      ⨆ i : Fin n, (y i : EReal) := by
  cases n with
  | zero =>
    simp [SupportFunction.support_function_apply, stdSimplex_of_isEmpty_index]
  | succ n =>
    obtain ⟨i0, hi0⟩ := Finite.exists_max y
    rw [SupportFunction.support_function_apply]
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      have hxy : dotProduct y x ≤ y i0 := by
        calc
          dotProduct y x = ∑ i, y i * x i := by simp [dotProduct]
          _ ≤ ∑ i, y i0 * x i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (hi0 i) (hx.1 i)
          _ = y i0 * ∑ i, x i := by
            rw [Finset.mul_sum]
          _ = y i0 := by rw [hx.2, mul_one]
      have hxy' : ((dotProduct y x : ℝ) : EReal) ≤ (y i0 : EReal) := by
        exact_mod_cast hxy
      exact hxy'.trans (le_iSup (fun i : Fin (n + 1) ↦ (y i : EReal)) i0)
    · apply iSup_le
      intro i
      refine le_sSup ?_
      refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
      simp [dotProductEquiv]

end
