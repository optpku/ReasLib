/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

/-!
# Polar sets in real inner product spaces

The polar set `Cᵒ⊙` consists of vectors whose inner product with every point of
`C` is at most one. It is the height-one sublevel set of the extended-real
support function. In a real normed inner product space the polar is closed and
convex and contains zero. Polarity reverses inclusion, takes unions to
intersections, and takes the same value on a set and its closed convex hull.

The closed unit ball is the unique self-polar set, and the polar of a submodule
is its orthogonal complement. The based polar `polarSetAt Q x` applies the
same construction to the displacements from `x` to the points of `Q`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 7.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapters 3 and 5.
-/

public section

universe u

open scoped InnerProductSpace Matrix

namespace Set

section Seminormed

variable {𝓗 : Type u} [SeminormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The polar set `Cᵒ⊙` of `C` consists of the vectors `u` for which the inner-product
supremum of `C` at `u` is at most `1`. It is the sublevel set at height `1` of the support
function of `C`. -/
@[expose] def polarSet (C : Set 𝓗) : Set 𝓗 :=
  {u | sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 1}

scoped postfix:100 "ᵒ⊙" => Set.polarSet

/-- A vector belongs to the polar set of `C` exactly when the supremum of the inner products
`⟪x, u⟫` over `x ∈ C` is at most `1`. -/
theorem mem_polarSet_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊙ ↔ sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 1 := by
  rfl

/-- The polar-set inequality is the pointwise bound `⟪x, u⟫ ≤ 1` for all `x ∈ C`. -/
theorem mem_polarSet_iff_forall_inner_le_one {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊙ ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1 := by
  rw [mem_polarSet_iff, sSup_le_iff]
  constructor
  · intro hu x hx
    have hxu : (⟪x, u⟫_ℝ : EReal) ≤ (1 : EReal) :=
      hu _ (Set.mem_image_of_mem _ hx)
    rwa [← EReal.coe_one, EReal.coe_le_coe_iff] at hxu
  · intro hu a ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    exact hu x hx

/-- A vector `u` belongs to the polar set of `C` exactly when `⟪u, x⟫_ℝ ≤ 1`
for every `x ∈ C`. -/
theorem mem_polarSet_iff_forall_inner_left_le_one {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊙ ↔ ∀ x ∈ C, ⟪u, x⟫_ℝ ≤ 1 := by
  simpa only [real_inner_comm u] using
    (mem_polarSet_iff_forall_inner_le_one (C := C) (u := u))

/-- The polar set of `C` is the height-one sublevel set of its extended-real primal
support function. -/
theorem polarSet_eq_setOf_support_function_primal_le_one (C : Set 𝓗) :
    Cᵒ⊙ = {u | SupportFunction.support_function_primal C u ≤ (1 : EReal)} := by
  ext u
  rw [mem_polarSet_iff, mem_ofPred_eq, SupportFunction.support_function_primal_apply_eq_sSup]

end Seminormed

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- A vector lies in the polar set of `C` exactly when its inner product with every point of `C`
is at most `1`; equivalently, `Cᵒ⊙ = {u | ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1}`. -/
theorem polarSet_eq_setOf_forall_inner_le_one (C : Set 𝓗) :
    Cᵒ⊙ = {u : 𝓗 | ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1} := by
  ext u
  change u ∈ Cᵒ⊙ ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1
  exact mem_polarSet_iff_forall_inner_le_one

/-- The polar set of `C` consists of the vectors `u` with `⟪u, x⟫_ℝ ≤ 1` for every
`x ∈ C`. -/
theorem polarSet_eq_setOf_forall_inner_left_le_one (C : Set 𝓗) :
    Cᵒ⊙ = {u : 𝓗 | ∀ x ∈ C, ⟪u, x⟫_ℝ ≤ 1} := by
  ext u
  exact mem_polarSet_iff_forall_inner_left_le_one

/-- In real Euclidean space, a vector `y` belongs to the polar of `C` exactly when
`y ⬝ᵥ x ≤ 1` for every `x ∈ C`. -/
theorem mem_polarSet_iff_dotProduct {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ Cᵒ⊙ ↔ ∀ x ∈ C, y ⬝ᵥ x ≤ 1 := by
  simp [mem_polarSet_iff_forall_inner_left_le_one, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- The origin belongs to the polar set of every subset of a real inner product space. -/
theorem zero_mem_polarSet (C : Set 𝓗) : (0 : 𝓗) ∈ Cᵒ⊙ := by
  rw [mem_polarSet_iff_forall_inner_le_one]
  intro x hx
  simp

/-- The polar set of any subset of a real inner product space is closed in the norm topology.
It is the intersection of the closed halfspaces given by the inner-product bounds. -/
theorem isClosed_polarSet (C : Set 𝓗) : IsClosed (Cᵒ⊙) := by
  have hrepr : Cᵒ⊙ = ⋂ x ∈ C, {u : 𝓗 | ⟪x, u⟫_ℝ ≤ 1} := by
    ext u
    simp only [mem_polarSet_iff_forall_inner_le_one, mem_iInter, mem_ofPred_eq]
  rw [hrepr]
  exact isClosed_biInter fun x hx ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The polar set of any subset of a real inner product space is convex.
Each defining inner-product bound is preserved by convex combinations. -/
theorem convex_polarSet (C : Set 𝓗) : Convex ℝ (Cᵒ⊙) := by
  intro u hu v hv a b ha hb hab
  rw [mem_polarSet_iff_forall_inner_le_one] at hu hv ⊢
  intro x hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    a * ⟪x, u⟫_ℝ + b * ⟪x, v⟫_ℝ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hu x hx) ha)
        (mul_le_mul_of_nonneg_left (hv x hx) hb)
    _ = 1 := by simpa only [mul_one] using hab

/-- Every point of `C` and the origin belong to the bipolar set of `C`. -/
theorem union_singleton_zero_subset_polarSet_polarSet (C : Set 𝓗) :
    C ∪ ({0} : Set 𝓗) ⊆ (Cᵒ⊙)ᵒ⊙ := by
  intro x hx
  rcases hx with hxC | hx0
  · rw [mem_polarSet_iff_forall_inner_le_one]
    intro u hu
    rw [mem_polarSet_iff_forall_inner_le_one] at hu
    simpa only [real_inner_comm u x] using hu x hxC
  · rcases Set.mem_singleton_iff.mp hx0 with rfl
    exact zero_mem_polarSet (Cᵒ⊙)

/-- Enlarging a set can only shrink its polar set, since it adds inner-product bounds. -/
theorem polarSet_antitone : Antitone (polarSet : Set 𝓗 → Set 𝓗) := by
  intro C D hCD u hu
  rw [mem_polarSet_iff_forall_inner_le_one] at hu ⊢
  intro x hx
  exact hu x (hCD hx)

/-- Taking the polar set twice preserves inclusion of sets. -/
theorem polarSet_polarSet_monotone : Monotone (fun C : Set 𝓗 ↦ (Cᵒ⊙)ᵒ⊙) := by
  intro C D hCD
  exact polarSet_antitone (polarSet_antitone hCD)

/-- Taking the polar set three times gives the same set as taking it once. -/
theorem polarSet_triple_eq (C : Set 𝓗) : ((Cᵒ⊙)ᵒ⊙)ᵒ⊙ = Cᵒ⊙ := by
  apply Subset.antisymm
  · have hC : C ⊆ (Cᵒ⊙)ᵒ⊙ := by
      intro x hx
      exact union_singleton_zero_subset_polarSet_polarSet C (Or.inl hx)
    exact polarSet_antitone hC
  · intro u hu
    exact union_singleton_zero_subset_polarSet_polarSet (Cᵒ⊙) (Or.inl hu)

/-- A vector belongs to the polar set of `C` exactly when the extended-real primal support
function of `C` at that vector is at most `1`. -/
theorem mem_polarSet_iff_support_function_primal_le_one {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊙ ↔ SupportFunction.support_function_primal C u ≤ 1 := by
  rw [polarSet_eq_setOf_support_function_primal_le_one, mem_ofPred_eq]

/-- Passing to the closed convex hull of a set leaves its polar set unchanged, since its
primal support function is unchanged. -/
theorem polarSet_closure_convexHull_eq (C : Set 𝓗) :
    (closure (convexHull ℝ C))ᵒ⊙ = Cᵒ⊙ := by
  ext u
  rw [mem_polarSet_iff_support_function_primal_le_one,
    mem_polarSet_iff_support_function_primal_le_one]
  obtain ⟨hconv, hclosure⟩ := SupportFunction.support_function_primal_eq_convexHull_and_closure C
  rw [← congrFun (hconv.trans hclosure) u]

/-- The one-sided polar set of the union of two subsets of a real inner product space is
the intersection of their polar sets. -/
theorem polarSet_union (C D : Set 𝓗) :
    (C ∪ D)ᵒ⊙ = Cᵒ⊙ ∩ Dᵒ⊙ := by
  ext u
  constructor
  · intro hu
    -- Rewrite the union-side hypothesis into its pointwise form.
    rw [mem_polarSet_iff_forall_inner_le_one] at hu
    -- A point belongs to the intersection exactly when it belongs to both polar sets.
    rw [Set.mem_inter_iff, mem_polarSet_iff_forall_inner_le_one,
      mem_polarSet_iff_forall_inner_le_one]
    -- A bound on the union restricts to bounds on each subset.
    constructor
    · intro x hx
      exact hu x (Or.inl hx)
    · intro x hx
      exact hu x (Or.inr hx)
  · rw [Set.mem_inter_iff, mem_polarSet_iff_forall_inner_le_one,
      mem_polarSet_iff_forall_inner_le_one]
    intro hu
    rcases hu with ⟨hC, hD⟩
    rw [mem_polarSet_iff_forall_inner_le_one]
    -- Conversely, membership in the union is handled by cases.
    intro x hx
    rcases hx with hxC | hxD
    · exact hC x hxC
    · exact hD x hxD

/-- Every point of a subset of a real inner product space that equals its polar set has norm at
most `1`. -/
private lemma norm_le_one_of_mem_of_polarSet_eq_self {C : Set 𝓗} {x : 𝓗}
    (hx : x ∈ C) (hC : Cᵒ⊙ = C) : ‖x‖ ≤ 1 := by
  have hxpolar : x ∈ Cᵒ⊙ := by
    simpa only [hC] using hx
  have hxx : ⟪x, x⟫_ℝ ≤ 1 :=
    (mem_polarSet_iff_forall_inner_le_one.mp hxpolar) x hx
  have hnormsq : ‖x‖ ^ 2 ≤ 1 := by
    simpa only [real_inner_self_eq_norm_sq] using hxx
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hnormsq

/-- If a subset of a real inner product space lies in the closed unit ball centered at zero, then
that ball lies in its polar set. -/
theorem closedBall_zero_one_subset_polarSet_of_subset_closedBall_zero_one (C : Set 𝓗)
    (hCball : C ⊆ Metric.closedBall (0 : 𝓗) 1) :
    Metric.closedBall (0 : 𝓗) 1 ⊆ Cᵒ⊙ := by
  intro y hy
  rw [mem_polarSet_iff_forall_inner_le_one]
  intro x hx
  -- Both vectors have norm at most `1`, so Cauchy–Schwarz yields the polar inequality.
  have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hCball hx)
  have hynorm : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  calc
    ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ 1 * 1 := mul_le_mul hxnorm hynorm (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- A subset of a real inner product space that equals its polar set contains the closed unit
ball centered at zero. -/
private lemma closedBall_zero_one_subset_of_polarSet_eq_self (C : Set 𝓗) (hC : Cᵒ⊙ = C) :
    Metric.closedBall (0 : 𝓗) 1 ⊆ C := by
  have hCball : C ⊆ Metric.closedBall (0 : 𝓗) 1 := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_of_polarSet_eq_self hx hC)
  intro y hy
  have hyPolar : y ∈ Cᵒ⊙ :=
    closedBall_zero_one_subset_polarSet_of_subset_closedBall_zero_one C hCball hy
  simpa only [hC] using hyPolar

/-- A subset of a real inner product space that equals its polar set is the closed unit ball
centered at zero. The polar inequality applied to each point paired with itself bounds its norm
by `1`. Cauchy–Schwarz then places the closed unit ball in the polar set. -/
theorem eq_closedBall_zero_one_of_polarSet_eq_self (C : Set 𝓗) (hC : Cᵒ⊙ = C) :
    C = Metric.closedBall (0 : 𝓗) 1 := by
  apply subset_antisymm
  · intro x hx
    exact mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_of_polarSet_eq_self hx hC)
  · exact closedBall_zero_one_subset_of_polarSet_eq_self C hC

/-- The normalization `‖u‖⁻¹ • u` of a nonzero vector lies in the closed unit ball. -/
private theorem inv_norm_smul_mem_closedUnitBall {u : 𝓗} (hu : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ Metric.closedBall (0 : 𝓗) 1 := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
    calc
      ‖‖u‖⁻¹ • u‖ = |‖u‖⁻¹| * ‖u‖ := norm_smul _ _
      _ = ‖u‖⁻¹ * ‖u‖ := by rw [abs_of_pos (inv_pos.mpr hnorm_pos)]
      _ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
  exact mem_closedBall_zero_iff.mpr hunit.le

/-- The real inner product of a normalized nonzero vector with the original vector equals
its norm. -/
private theorem inner_inv_norm_smul_self {u : 𝓗} (hu : u ≠ 0) :
    ⟪‖u‖⁻¹ • u, u⟫_ℝ = ‖u‖ := by
  have hnorm_ne : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu).ne'
  rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    inv_mul_cancel₀ hnorm_ne, one_mul]

/-- Every vector in the polar set of the closed unit ball has norm at most `1` and hence lies
in that ball. -/
private theorem polarSet_closedUnitBall_subset_closedUnitBall :
    ((Metric.closedBall (0 : 𝓗) 1 : Set 𝓗)ᵒ⊙ : Set 𝓗) ⊆ Metric.closedBall (0 : 𝓗) 1 := by
  intro u hu
  by_cases hu0 : u = 0
  · simp [hu0]
  · rw [mem_polarSet_iff_forall_inner_le_one] at hu
    have htest := hu (‖u‖⁻¹ • u) (inv_norm_smul_mem_closedUnitBall hu0)
    rw [inner_inv_norm_smul_self hu0] at htest
    exact mem_closedBall_zero_iff.mpr htest

/-- The one-sided polar set of the closed unit ball centered at zero in a real inner product
space is the ball itself. Cauchy–Schwarz gives one inclusion, and testing the polar inequality
against the normalization of each nonzero vector gives the other. -/
theorem polarSet_closedBall_zero_one :
    ((Metric.closedBall (0 : 𝓗) 1 : Set 𝓗)ᵒ⊙ : Set 𝓗) = Metric.closedBall (0 : 𝓗) 1 := by
  apply subset_antisymm
  · exact polarSet_closedUnitBall_subset_closedUnitBall
  · exact closedBall_zero_one_subset_polarSet_of_subset_closedBall_zero_one _ Set.Subset.rfl

end Set

section

open scoped Pointwise

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-sided polar of a set `Q` based at `xBar` is the polar of the displacement set
`Q -ᵥ {xBar}`. Both the set and the base point are arbitrary. -/
abbrev polarSetAt (Q : Set E) (xBar : E) : Set E :=
  Set.polarSet (Q -ᵥ ({xBar} : Set E))

/-- A vector `s` belongs to the polar of `Q` based at `xBar` exactly when its real inner product
with each displacement `x - xBar`, for `x ∈ Q`, is at most `1`. -/
theorem mem_polarSetAt_iff {Q : Set E} {xBar s : E} :
    s ∈ polarSetAt Q xBar ↔ ∀ x ∈ Q, inner ℝ s (x - xBar) ≤ 1 := by
  rw [polarSetAt, Set.mem_polarSet_iff_forall_inner_left_le_one]
  simp only [Set.vsub_singleton, Set.forall_mem_image, vsub_eq_sub]

end

namespace Submodule

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector belongs to the height-one polar set of a real submodule exactly when it belongs
to the orthogonal complement of the submodule. -/
theorem mem_polarSet_iff_mem_orthogonal (L : Submodule ℝ E) (x : E) :
    x ∈ Set.polarSet (L : Set E) ↔ x ∈ Lᗮ := by
  rw [Set.mem_polarSet_iff_forall_inner_left_le_one, Submodule.mem_orthogonal]
  constructor
  · intro hx y hy
    apply inner_eq_zero_symm.mp
    by_contra hzero
    let t : ℝ := 2 / inner ℝ x y
    have ht : inner ℝ x (t • y) ≤ 1 := hx (t • y) (L.smul_mem t hy)
    have htwo : inner ℝ x (t • y) = 2 := by
      rw [inner_smul_right]
      exact div_mul_cancel₀ 2 hzero
    rw [htwo] at ht
    exact (not_le_of_gt one_lt_two) ht
  · intro hx y hy
    have hzero : inner ℝ x y = 0 := inner_eq_zero_symm.mp (hx y hy)
    simp [hzero]

/-- The height-one polar set of the carrier of a real submodule is the carrier of its
orthogonal complement. -/
theorem polarSet_eq_orthogonal (L : Submodule ℝ E) :
    Set.polarSet (L : Set E) = (Lᗮ : Set E) := by
  ext x
  exact L.mem_polarSet_iff_mem_orthogonal x

end Submodule
