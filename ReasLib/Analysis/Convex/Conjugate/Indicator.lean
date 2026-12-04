/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.Conjugate.Bilinear
public import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Fenchel conjugates of indicators and support functions

The conjugate of an extended indicator is the support function of its set. On
real coordinate space, the extended-real support function of a convex set
conjugates to the indicator of its closure. With a bilinear pairing, the
indicator of a cone conjugates to the indicator of its polar under the
nonpositive pairing convention. For a subspace with the dot product, this
becomes the indicator of its orthogonal complement.

Consequently, the extended-real support function determines a closed convex
coordinate set, and more generally it determines the closure of a convex set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 12–14.
-/

@[expose] public section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The Fenchel conjugate of the extended indicator of a set is its support function
on the algebraic dual. -/
theorem conjugate_function_extendedIndicator_eq_support_function (C : Set E) :
    conjugate_function (δ_ C) = SupportFunction.support_function C := by
  funext y
  rw [conjugate_function_apply, SupportFunction.support_function_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro r ⟨x, rfl⟩
    by_cases hx : x ∈ C
    · simpa [extendedIndicator, hx] using
        (le_sSup ⟨x, hx, rfl⟩ :
          (y x : EReal) ≤ sSup ((fun x : E ↦ (y x : EReal)) '' C))
    · simp [extendedIndicator, hx]
  · refine sSup_le ?_
    rintro r ⟨x, hx, rfl⟩
    exact le_sSup (Set.mem_range.mpr ⟨x, by simp [extendedIndicator, hx]⟩)

/-- At every algebraic dual vector, the Fenchel conjugate of the extended indicator
of a set equals the value of its support function. -/
theorem conjugate_function_extendedIndicator_apply_eq_support_function (C : Set E)
    (y : Module.Dual ℝ E) :
    conjugate_function (δ_ C) y = SupportFunction.support_function C y := by
  simpa using congrFun (conjugate_function_extendedIndicator_eq_support_function C) y

/-- The Fenchel conjugate of an extended indicator is the supremum of the pairing values
on its set, with the empty supremum taken to be `⊥`. -/
theorem fenchelConjugateBilin_indicator_apply {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : Set E) (y : F) :
    fenchelConjugateBilin p (extendedIndicator K) y = sSup ((fun x => (p x y : EReal)) '' K) := by
  rw [fenchelConjugateBilin_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · simpa [extendedIndicator_of_mem hx] using
        (le_sSup (s := (fun z => (p z y : EReal)) '' K) ⟨x, hx, rfl⟩)
    · simp [extendedIndicator_of_not_mem hx, EReal.sub_top]
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    apply le_sSup
    exact ⟨x, by simp [extendedIndicator_of_mem hx]⟩

private theorem fenchelConjugateBilin_indicator_eq_zero_of_nonpos {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ E) (y : F)
    (hy : ∀ x ∈ K, p x y ≤ 0) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) y = 0 := by
  rw [fenchelConjugateBilin_indicator_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_nonpos.mpr (hy x hx)
  · exact le_sSup ⟨0, K.zero_mem, by simp⟩

private theorem fenchelConjugateBilin_indicator_eq_top_of_exists_pos {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ E) (y : F)
    (hy : ∃ x ∈ K, 0 < p x y) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) y = ⊤ := by
  obtain ⟨x, hx, hpos⟩ := hy
  rw [fenchelConjugateBilin_indicator_apply]
  refine sSup_eq_top.mpr ?_
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨0, ⟨0, K.zero_mem, by simp⟩, by simp⟩
  | coe r =>
    obtain ⟨t, ht, hrt⟩ := exists_pos_lt_mul hpos r
    refine ⟨(p (t • x) y : EReal), ⟨t • x, K.smul_mem ht.le hx, rfl⟩, ?_⟩
    simpa [smul_eq_mul] using EReal.coe_lt_coe hrt
  | top => exact (lt_irrefl _ hb).elim


/-- The Fenchel conjugate of the extended indicator of a pointed cone is the indicator
of its signed dual under the negative pairing. -/
theorem fenchelConjugateBilin_indicator_pointedCone {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ E) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) =
      extendedIndicator (PointedCone.dual (-p) (K : Set E) : Set F) := by
  funext y
  by_cases hy : y ∈ PointedCone.dual (-p) (K : Set E)
  · rw [extendedIndicator_of_mem hy]
    refine fenchelConjugateBilin_indicator_eq_zero_of_nonpos p K y (fun x hx => ?_)
    simpa using (PointedCone.mem_dual.mp hy hx)
  · rw [extendedIndicator_of_not_mem hy]
    apply fenchelConjugateBilin_indicator_eq_top_of_exists_pos p K y
    by_contra! hn
    apply hy
    exact PointedCone.mem_dual.mpr fun x hx => by simpa using hn x hx
section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]


/-- Membership in the dual cone `ProperCone.dual (-p) K` is exactly the inequality
`p x y ≤ 0` for all `x ∈ K`. -/
lemma ProperCone.mem_dual_neg_iff {F : Type*}
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [(-p).IsContPerfPair] (K : ProperCone ℝ E) {y : F} :
    y ∈ ProperCone.dual (-p) (K : Set E) ↔ ∀ x ∈ (K : Set E), p x y ≤ 0 := by
  constructor
  · intro hy x hx
    have hneg : 0 ≤ (-p) x y := hy hx
    have hneg' : 0 ≤ -(p x y) := by simpa using hneg
    exact (neg_nonneg).1 hneg'
  · intro hy x hx
    have h : p x y ≤ 0 := hy x hx
    have hneg : 0 ≤ -(p x y) := (neg_nonneg).2 h
    simpa using hneg


/-- The Fenchel conjugate of the extended indicator of a proper cone is the indicator
of its dual under the negative of the pairing. -/
lemma fenchelConjugateBilin_indicator_properCone {F : Type*}
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [(-p).IsContPerfPair] (K : ProperCone ℝ E) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) =
      extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F) := by
  exact fenchelConjugateBilin_indicator_pointedCone p K.toSubmodule


/-- For a proper cone under a continuous perfect pairing with negative sign, its polar is
nonempty, closed and convex, its bipolar is the original cone, and the two extended
indicators are Fenchel conjugates under the pairing and its flip. -/
theorem polarCone_polar_polar_eq_and_indicator_conjugate {F : Type*}
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [(-p).IsContPerfPair] (K : ProperCone ℝ E) :
    ((ProperCone.dual (-p) (K : Set E) : Set F).Nonempty ∧
        IsClosed (ProperCone.dual (-p) (K : Set E) : Set F) ∧
        Convex ℝ (ProperCone.dual (-p) (K : Set E) : Set F)) ∧
      ProperCone.dual (-p).flip (ProperCone.dual (-p) (K : Set E) : Set F) = K ∧
      fenchelConjugateBilin p (extendedIndicator (K : Set E)) =
          extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F) ∧
        fenchelConjugateBilin p.flip
            (extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F)) =
          extendedIndicator (K : Set E) := by
  have hbipolar := ProperCone.dual_flip_dual (-p) K
  refine ⟨⟨(ProperCone.dual (-p) (K : Set E)).nonempty,
    (ProperCone.dual (-p) (K : Set E)).isClosed, (ProperCone.dual (-p) (K : Set E)).convex⟩,
    hbipolar, fenchelConjugateBilin_indicator_properCone p K, ?_⟩
  calc
    fenchelConjugateBilin p.flip
        (extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F)) =
      extendedIndicator (ProperCone.dual (-p).flip
        (ProperCone.dual (-p) (K : Set E) : Set F) : Set E) :=
      fenchelConjugateBilin_indicator_pointedCone p.flip
        (ProperCone.dual (-p) (K : Set E)).toSubmodule
    _ = extendedIndicator (K : Set E) := by rw [hbipolar]

end
