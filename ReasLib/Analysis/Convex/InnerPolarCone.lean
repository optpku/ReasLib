/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.Analysis.Convex.PositiveCone
public import ReasLib.Analysis.InnerProductSpace.OrthogonalSet
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.InnerProductSpace.Orthogonal
import ReasLib.Algebra.Order.OrderedField

/-!
# Polar and dual cones in real inner product spaces

The polar cone consists of vectors whose inner products against the
given set are nonpositive. The dual cone uses nonnegative inner products.
Both are closed convex cones, and their intersection is the orthogonal
set. Taking closure, the convex hull, or the convex cone hull preserves
the polar cone. Polarity turns the sum of two nonempty positive cones
into the intersection of their polars. For a positive cone the height-one
polar set agrees with its polar cone, and for a linear subspace both are
the orthogonal complement. In a real Hilbert space these constructions
are expressed using `ProperCone.innerDual`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapters 6 and 7.
-/

@[expose] public section

universe u

open scoped InnerProductSpace Pointwise

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

namespace ProperCone

/-- In a real Hilbert space, membership in the inner dual of `-C` is equivalent to having
nonpositive inner products with every element of `C`. -/
theorem mem_innerDual_neg_iff [CompleteSpace 𝓗] {C : Set 𝓗} {u : 𝓗} :
    u ∈ (ProperCone.innerDual (-C) : Set 𝓗) ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 0 := by
  constructor
  · intro hu x hx
    -- Evaluate the `innerDual` condition at the negated point coming from `C`.
    have hxneg : -(-x) ∈ C := by
      simpa using hx
    have hdual : 0 ≤ ⟪-x, u⟫_ℝ :=
      (ProperCone.mem_innerDual (s := -C) (y := u)).1 hu (Set.mem_neg.mpr hxneg)
    simpa [inner_neg_left] using hdual
  · intro hu
    -- Build `innerDual` membership by testing an arbitrary point of `-C`.
    exact (ProperCone.mem_innerDual (s := -C) (y := u)).2 <| by
      intro x hx
      have hxC : -x ∈ C := Set.mem_neg.mp hx
      have hneg : ⟪-x, u⟫_ℝ ≤ 0 := hu (-x) hxC
      simpa [inner_neg_left] using hneg

/-- In a real Hilbert space, negating both the vector and the input set preserves
inner-dual membership. -/
theorem neg_mem_innerDual_neg_iff [CompleteSpace 𝓗] {C : Set 𝓗} {u : 𝓗} :
    -u ∈ (ProperCone.innerDual (-C) : Set 𝓗) ↔ u ∈ (ProperCone.innerDual C : Set 𝓗) := by
  constructor
  · intro hu
    -- Test the `-C` condition at `-x` to recover the positivity condition on `x`.
    exact (ProperCone.mem_innerDual (s := C) (y := u)).2 <| by
      intro x hx
      have hxneg : -(-x) ∈ C := by
        simpa using hx
      have hneg : 0 ≤ ⟪-x, -u⟫_ℝ :=
        (ProperCone.mem_innerDual (s := -C) (y := -u)).1 hu (Set.mem_neg.mpr hxneg)
      simpa [inner_neg_left, inner_neg_right] using hneg
  · intro hu
    -- Conversely, evaluate the `C` condition at `-x` to rebuild membership in `innerDual (-C)`.
    exact (ProperCone.mem_innerDual (s := -C) (y := -u)).2 <| by
      intro x hx
      have hxC : -x ∈ C := Set.mem_neg.mp hx
      have hpos : 0 ≤ ⟪-x, u⟫_ℝ :=
        (ProperCone.mem_innerDual (s := C) (y := u)).1 hu hxC
      simpa [inner_neg_left, inner_neg_right] using hpos

/-- The negative polar of `S` in a real Hilbert space is the proper cone of vectors `p`
such that `⟪p, x⟫_ℝ ≤ 0` for every `x ∈ S`. It is the inner dual of the pointwise negative of `S`. -/
noncomputable abbrev negativePolar [CompleteSpace 𝓗] (S : Set 𝓗) : ProperCone ℝ 𝓗 :=
  ProperCone.innerDual (-S)

/-- Membership in the negative polar is equivalent to having nonpositive inner product
with every element of the original set. -/
theorem mem_negativePolar_iff [CompleteSpace 𝓗] {S : Set 𝓗} {p : 𝓗} :
    p ∈ (negativePolar S : Set 𝓗) ↔ ∀ x ∈ S, ⟪p, x⟫_ℝ ≤ 0 := by
  simpa only [real_inner_comm p] using (mem_innerDual_neg_iff (C := S) (u := p))

/-- Pointwise negation of the negative polar carrier gives the positive inner-dual carrier. -/
theorem neg_negativePolar_eq_innerDual [CompleteSpace 𝓗] {S : Set 𝓗} :
    -(negativePolar S : Set 𝓗) = (innerDual S : Set 𝓗) :=
  Set.ext fun _ => Set.mem_neg.trans neg_mem_innerDual_neg_iff

/-- Enlarging the input set can only shrink its negative polar cone. -/
theorem negativePolar_anti [CompleteSpace 𝓗] {S₁ S₂ : Set 𝓗} (hsub : S₁ ⊆ S₂) :
    negativePolar S₂ ≤ negativePolar S₁ :=
  innerDual_le_innerDual fun _ hx => Set.mem_neg.mpr (hsub (Set.mem_neg.mp hx))

/-- The double negative polar of a proper cone in a real Hilbert space has the same carrier
as the original cone. -/
theorem negativePolar_negativePolar_eq [CompleteSpace 𝓗] (K : ProperCone ℝ 𝓗) :
    (negativePolar (negativePolar (K : Set 𝓗) : Set 𝓗) : Set 𝓗) = (K : Set 𝓗) := by
  change (innerDual (-(negativePolar (K : Set 𝓗) : Set 𝓗)) : Set 𝓗) = (K : Set 𝓗)
  rw [neg_negativePolar_eq_innerDual]
  exact congrArg (fun C : ProperCone ℝ 𝓗 => (C : Set 𝓗)) (innerDual_innerDual K)

/-- For a submodule `C` of a real Hilbert space, the inner duals of `-C` and `C` both have
carrier equal to the orthogonal complement of `C`. These are the negative and positive
polar cones of `C`, respectively. Closure under negation makes either inner-product
sign condition equivalent to vanishing on `C`. -/
theorem innerDual_neg_and_innerDual_eq_orthogonal_of_submodule [CompleteSpace 𝓗]
    (C : Submodule ℝ 𝓗) :
    (innerDual (-(C : Set 𝓗)) : Set 𝓗) = (Cᗮ : Set 𝓗) ∧
      (innerDual (C : Set 𝓗) : Set 𝓗) = (Cᗮ : Set 𝓗) := by
  constructor
  · ext u
    rw [mem_innerDual_neg_iff]
    exact C.forall_inner_nonpos_iff_mem_orthogonal
  · ext u
    change u ∈ innerDual (C : Set 𝓗) ↔ u ∈ Cᗮ
    rw [mem_innerDual]
    constructor
    · intro hu
      exact C.forall_inner_nonneg_iff_mem_orthogonal.mp fun _ hx => hu hx
    · intro hu x hx
      exact C.forall_inner_nonneg_iff_mem_orthogonal.mpr hu x hx

end ProperCone

namespace Set

/-- The polar cone of a set in a real inner product space consists of the vectors `u` for
which the extended-real supremum of the inner products `⟪x, u⟫_ℝ` over the set is nonpositive. -/
def polarCone (C : Set 𝓗) : Set 𝓗 :=
  {u | sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 0}

scoped postfix:100 "ᵒ⊖" => Set.polarCone

/-- Membership in the polar cone means that the supremum of the inner products `⟪x, u⟫` over
`x ∈ C` is nonpositive. -/
theorem mem_polarCone_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊖ ↔ sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 0 := by
  -- This is just the defining predicate of `Set.polarCone`.
  rfl

/-- A vector lies in the polar cone exactly when its inner products with all points of `C` are
nonpositive. -/
theorem mem_polarCone_iff_forall_inner_nonpos {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊖ ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 0 := by
  rw [mem_polarCone_iff, sSup_le_iff]
  constructor
  · intro hu x hx
    -- The image-set bound specializes immediately to the point `x`.
    have hxu : (⟪x, u⟫_ℝ : EReal) ≤ (0 : EReal) :=
      hu _ (Set.mem_image_of_mem _ hx)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hxu
    exact hxu
  · intro hu a ha
    -- To bound the supremum by `0`, it suffices to bound every value in the image by `0`.
    rcases ha with ⟨x, hx, rfl⟩
    -- Each image point is controlled by the assumed pointwise nonpositivity.
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact hu x hx

/-- The negative polar cone of the whole real inner product space is the singleton `{0}`. -/
theorem polarCone_univ_eq_singleton_zero :
    (univ : Set 𝓗)ᵒ⊖ = ({0} : Set 𝓗) := by
  ext u
  rw [mem_polarCone_iff_forall_inner_nonpos, Set.mem_singleton_iff]
  constructor
  · intro hu
    -- Testing at `u` forces its squared norm to vanish.
    have huu : ⟪u, u⟫_ℝ ≤ 0 := hu u (Set.mem_univ u)
    exact inner_self_eq_zero.mp (le_antisymm huu (real_inner_self_nonneg (x := u)))
  · rintro rfl
    intro y _
    simp

/-- The negative polar cone of the singleton `{0}` is the whole real inner product space. -/
theorem polarCone_singleton_zero_eq_univ :
    ({0} : Set 𝓗)ᵒ⊖ = (univ : Set 𝓗) := by
  ext u
  rw [mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · intro _
    exact Set.mem_univ u
  · intro _ y hy
    rw [Set.mem_singleton_iff.mp hy, inner_zero_left]

/-- The orthogonal set of `C` is contained in its polar cone, since vanishing inner products
are nonpositive. -/
theorem orthogonalSet_subset_polarCone (C : Set 𝓗) : orthogonalSet C ⊆ polarCone C := by
  intro u hu
  rw [mem_orthogonalSet] at hu
  rw [mem_polarCone_iff_forall_inner_nonpos]
  intro x hx
  exact (hu x hx).le

/-- The polar cone of `C` is contained in its polar set, since the inner-product bound of
`0` implies the bound of `1`. -/
theorem polarCone_subset_polarSet (C : Set 𝓗) : polarCone C ⊆ polarSet C := by
  intro u hu
  rw [mem_polarCone_iff_forall_inner_nonpos] at hu
  rw [mem_polarSet_iff_forall_inner_le_one]
  intro x hx
  exact (hu x hx).trans zero_le_one

/-- On a strictly positive cone, the polar-set bound `⟪x, u⟫ ≤ 1` forces the polar-cone
bound `⟪x, u⟫ ≤ 0` by scaling points of the cone. -/
theorem polarSet_subset_polarCone_of_isPositiveCone {C : Set 𝓗} (hC : IsPositiveCone C) :
    Cᵒ⊙ ⊆ Cᵒ⊖ := by
  intro u hu
  rw [mem_polarCone_iff_forall_inner_nonpos]
  rw [mem_polarSet_iff_forall_inner_le_one] at hu
  intro x hx
  by_contra hx_nonpos
  have hx_pos : 0 < ⟪x, u⟫_ℝ := lt_of_not_ge hx_nonpos
  let t : ℝ := 2 / ⟪x, u⟫_ℝ
  have ht : 0 < t := div_pos (by norm_num) hx_pos
  have htx : t • x ∈ C := hC.smul_subset ht (Set.smul_mem_smul_set hx)
  have hbound := hu (t • x) htx
  have hscaled : ⟪t • x, u⟫_ℝ = 2 := by
    rw [real_inner_smul_left]
    exact div_mul_cancel₀ 2 hx_pos.ne'
  rw [hscaled] at hbound
  norm_num at hbound

/-- The polar cone and the polar set of a strictly positive cone in a real inner product space
coincide. -/
theorem polarCone_eq_polarSet_of_isPositiveCone {C : Set 𝓗} (hC : IsPositiveCone C) :
    Cᵒ⊖ = Cᵒ⊙ := by
  apply Subset.antisymm
  · intro u hu
    rw [mem_polarSet_iff_forall_inner_le_one]
    rw [mem_polarCone_iff_forall_inner_nonpos] at hu
    intro x hx
    exact (hu x hx).trans (by norm_num)
  · exact polarSet_subset_polarCone_of_isPositiveCone hC

/-- In the real line, taking the inner product with `1` on the left returns the input. -/
private lemma inner_one_left_real (u : ℝ) : ⟪(1 : ℝ), u⟫_ℝ = u := by
  rw [Real.inner_apply, one_mul]

/-- The real singleton `{1}` fails to be a strictly positive cone because it omits `2 • 1`. -/
private lemma singleton_one_not_isPositiveCone : ¬ IsPositiveCone ({1} : Set ℝ) := by
  intro hC
  have hone : (1 : ℝ) ∈ ({1} : Set ℝ) := by simp
  have htwo : (2 : ℝ) • (1 : ℝ) ∈ ({1} : Set ℝ) :=
    hC.smul_subset (by norm_num) (Set.smul_mem_smul_set hone)
  norm_num [smul_eq_mul] at htwo

/-- Membership in the polar cone of the real singleton `{1}` is equivalent to `u ≤ 0`. -/
private lemma mem_polarCone_singleton_one_iff {u : ℝ} :
    u ∈ ({1} : Set ℝ)ᵒ⊖ ↔ u ≤ 0 := by
  rw [mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · intro hu
    simpa only [inner_one_left_real] using hu 1 (Set.mem_singleton 1)
  · intro hu x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simpa only [inner_one_left_real] using hu

/-- Membership in the polar set of the real singleton `{1}` is equivalent to `u ≤ 1`. -/
private lemma mem_polarSet_singleton_one_iff {u : ℝ} :
    u ∈ ({1} : Set ℝ)ᵒ⊙ ↔ u ≤ 1 := by
  rw [mem_polarSet_iff_forall_inner_le_one]
  constructor
  · intro hu
    simpa only [inner_one_left_real] using hu 1 (Set.mem_singleton 1)
  · intro hu x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simpa only [inner_one_left_real] using hu

/-- There is a subset of the real line that fails to be a strictly positive cone and whose
polar cone differs from its polar set. The singleton `{1}` has polar cone `Set.Iic 0` and
polar set `Set.Iic 1`. -/
theorem exists_not_isPositiveCone_and_polarCone_ne_polarSet :
    ∃ C : Set ℝ, ¬ IsPositiveCone C ∧ Cᵒ⊖ ≠ Cᵒ⊙ := by
  refine ⟨{1}, singleton_one_not_isPositiveCone, ?_⟩
  intro hEq
  have hone_mem_polarSet : (1 : ℝ) ∈ ({1} : Set ℝ)ᵒ⊙ :=
    mem_polarSet_singleton_one_iff.mpr le_rfl
  have hone_mem_polarCone : (1 : ℝ) ∈ ({1} : Set ℝ)ᵒ⊖ := by
    rw [hEq]
    exact hone_mem_polarSet
  rw [mem_polarCone_singleton_one_iff] at hone_mem_polarCone
  norm_num at hone_mem_polarCone

/-- Enlarging a set can only shrink its polar cone. -/
lemma polarCone_subset_of_subset {C D : Set 𝓗} (hCD : C ⊆ D) :
    Dᵒ⊖ ⊆ Cᵒ⊖ := by
  intro u hu
  rw [mem_polarCone_iff_forall_inner_nonpos] at hu ⊢
  intro x hx
  exact hu x (hCD hx)

/-- Every subset of a real inner product space is contained in its bipolar cone. -/
theorem subset_polarCone_polarCone (K : Set 𝓗) :
    K ⊆ (Kᵒ⊖)ᵒ⊖ := by
  intro x hx
  rw [mem_polarCone_iff_forall_inner_nonpos]
  intro u hu
  rw [mem_polarCone_iff_forall_inner_nonpos] at hu
  rw [real_inner_comm x u]
  exact hu x hx

/-- The triple polar cone of a set equals its polar cone. -/
theorem polarCone_triple_eq (K : Set 𝓗) :
    ((Kᵒ⊖)ᵒ⊖)ᵒ⊖ = Kᵒ⊖ := by
  exact Subset.antisymm (polarCone_subset_of_subset (subset_polarCone_polarCone K))
    (subset_polarCone_polarCone (Kᵒ⊖))

/-- A nonpositive inner-product bound against a fixed vector extends from a set to its
closed convex hull. -/
private lemma inner_nonpos_on_closure_convexHull {K : Set 𝓗} {u : 𝓗}
    (hu : ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ 0) :
    ∀ x ∈ closure (convexHull ℝ K), ⟪x, u⟫_ℝ ≤ 0 := by
  let halfspace : Set 𝓗 := {x : 𝓗 | ⟪x, u⟫_ℝ ≤ 0}
  have hK : K ⊆ halfspace := hu
  have hconvex : Convex ℝ halfspace := by
    have hlinear := (innerSLFlip ℝ u).toLinearMap.convexOn
      (convex_univ : Convex ℝ (Set.univ : Set 𝓗))
    simpa [halfspace, innerSLFlip_apply_apply] using hlinear.convex_le (0 : ℝ)
  have hclosed : IsClosed halfspace := by
    have hcontinuous : Continuous (fun x : 𝓗 ↦ ⟪x, u⟫_ℝ) :=
      continuous_id.inner continuous_const
    exact isClosed_le hcontinuous continuous_const
  exact closure_minimal (convexHull_min hK hconvex) hclosed

/-- The polar cone of the closed convex hull of a set equals the polar cone of the set. -/
theorem polarCone_closure_convexHull_eq (K : Set 𝓗) :
    (closure (convexHull ℝ K))ᵒ⊖ = Kᵒ⊖ := by
  apply Subset.antisymm
  · exact polarCone_subset_of_subset ((subset_convexHull ℝ K).trans subset_closure)
  · intro u hu
    rw [mem_polarCone_iff_forall_inner_nonpos] at hu ⊢
    exact inner_nonpos_on_closure_convexHull hu

/-- The polar cone of the pointwise sum of two nonempty strictly positive cones is contained
in the intersection of their polar cones. -/
private theorem polarCone_add_subset_inter {K₁ K₂ : Set 𝓗}
    (hK₁_cone : IsPositiveCone K₁) (hK₁_nonempty : K₁.Nonempty)
    (hK₂_cone : IsPositiveCone K₂) (hK₂_nonempty : K₂.Nonempty) :
    (K₁ + K₂)ᵒ⊖ ⊆ K₁ᵒ⊖ ∩ K₂ᵒ⊖ := by
  intro u hu
  rcases hK₁_nonempty with ⟨y₁, hy₁⟩
  rcases hK₂_nonempty with ⟨y₂, hy₂⟩
  rw [Set.mem_inter_iff, Set.mem_polarCone_iff_forall_inner_nonpos,
    Set.mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · intro x₁ hx₁
    -- Test the defining inequality on `x₁ + ε • y₂` and then let `ε ↓ 0`.
    have htest : ∀ ε > 0, ⟪x₁, u⟫_ℝ + ε * ⟪y₂, u⟫_ℝ ≤ 0 := by
      intro ε hε
      have hy₂ε : ε • y₂ ∈ K₂ :=
        hK₂_cone.smul_subset hε (Set.smul_mem_smul_set hy₂)
      have hsum : x₁ + ε • y₂ ∈ K₁ + K₂ := by
        exact Set.mem_add.2 ⟨x₁, hx₁, ε • y₂, hy₂ε, rfl⟩
      have hinner : ⟪x₁ + ε • y₂, u⟫_ℝ ≤ 0 :=
        (Set.mem_polarCone_iff_forall_inner_nonpos.1 hu) (x₁ + ε • y₂) hsum
      simpa [inner_add_left, real_inner_smul_left] using hinner
    exact le_zero_of_forall_pos_add_mul_le_zero htest
  · intro x₂ hx₂
    -- Repeat the same squeezing argument with a fixed point of `K₁`.
    have htest : ∀ ε > 0, ⟪x₂, u⟫_ℝ + ε * ⟪y₁, u⟫_ℝ ≤ 0 := by
      intro ε hε
      have hy₁ε : ε • y₁ ∈ K₁ :=
        hK₁_cone.smul_subset hε (Set.smul_mem_smul_set hy₁)
      have hsum : ε • y₁ + x₂ ∈ K₁ + K₂ := by
        exact Set.mem_add.2 ⟨ε • y₁, hy₁ε, x₂, hx₂, rfl⟩
      have hinner : ⟪ε • y₁ + x₂, u⟫_ℝ ≤ 0 :=
        (Set.mem_polarCone_iff_forall_inner_nonpos.1 hu) (ε • y₁ + x₂) hsum
      simpa [inner_add_left, real_inner_smul_left, add_comm] using hinner
    exact le_zero_of_forall_pos_add_mul_le_zero htest

/-- The intersection of the polar cones of two sets is contained in the polar cone of their
pointwise sum. -/
private theorem inter_subset_polarCone_add {K₁ K₂ : Set 𝓗} :
    K₁ᵒ⊖ ∩ K₂ᵒ⊖ ⊆ (K₁ + K₂)ᵒ⊖ := by
  intro u hu
  rw [Set.mem_inter_iff, Set.mem_polarCone_iff_forall_inner_nonpos,
    Set.mem_polarCone_iff_forall_inner_nonpos] at hu
  rw [Set.mem_polarCone_iff_forall_inner_nonpos]
  intro z hz
  rcases Set.mem_add.1 hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  -- Expand the inner product across the sum and combine the two nonpositivity bounds.
  have hx₁_nonpos : ⟪x₁, u⟫_ℝ ≤ 0 := hu.1 x₁ hx₁
  have hx₂_nonpos : ⟪x₂, u⟫_ℝ ≤ 0 := hu.2 x₂ hx₂
  simpa [inner_add_left] using add_nonpos hx₁_nonpos hx₂_nonpos

-- Proof sketch: use `mem_polarCone_iff_forall_inner_nonpos`. For the forward inclusion, fix
-- `u ∈ (K₁ + K₂)ᵒ⊖`, choose witnesses from the nonempty cones, and use the cone identities
-- `Kᵢ = (0, ∞) • Kᵢ` to test the defining inequality on `x₁ + ε • x₂` and `ε • x₁ + x₂`, then let
-- `ε ↓ 0` to recover the separate inequalities. For the reverse inclusion, add the two
-- nonpositive inner-product inequalities.
/-- In a real inner product space, the polar cone of the pointwise sum of two nonempty strictly
positive cones is the intersection of their polar cones. -/
theorem polarCone_add_eq_inter {K₁ K₂ : Set 𝓗}
    (hK₁_cone : IsPositiveCone K₁) (hK₁_nonempty : K₁.Nonempty)
    (hK₂_cone : IsPositiveCone K₂) (hK₂_nonempty : K₂.Nonempty) :
    (K₁ + K₂)ᵒ⊖ = K₁ᵒ⊖ ∩ K₂ᵒ⊖ := by
  refine Set.Subset.antisymm ?_ ?_
  · exact polarCone_add_subset_inter hK₁_cone hK₁_nonempty hK₂_cone hK₂_nonempty
  · exact inter_subset_polarCone_add

/-- In a real Hilbert space, the polar cone of `C` is the carrier of the inner dual of `-C`. -/
theorem polarCone_eq_innerDual_neg [CompleteSpace 𝓗] (C : Set 𝓗) :
    Cᵒ⊖ = (ProperCone.innerDual (-C) : Set 𝓗) := by
  ext u
  rw [mem_polarCone_iff_forall_inner_nonpos, ProperCone.mem_innerDual_neg_iff]

/-- The negative polar of a set in a real Hilbert space is the pointwise negative of its
positive inner-dual carrier. -/
theorem polarCone_eq_neg_innerDual [CompleteSpace 𝓗] (C : Set 𝓗) :
    Cᵒ⊖ = -(ProperCone.innerDual C : Set 𝓗) := by
  rw [polarCone_eq_innerDual_neg]
  simpa only [neg_neg] using
    congrArg Neg.neg (ProperCone.neg_negativePolar_eq_innerDual (S := C))

/-- The dual cone of a set in a real inner product space is the pointwise negative of its
polar cone. -/
def dualCone (C : Set 𝓗) : Set 𝓗 :=
  -Cᵒ⊖

scoped postfix:100 "ᵒ⊕" => Set.dualCone

/-- A vector lies in the dual cone exactly when its negation lies in the polar cone. -/
theorem mem_dualCone_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ Cᵒ⊕ ↔ -u ∈ Cᵒ⊖ := by
  -- This is the pointwise-negation membership rule for the definition `Cᵒ⊕ = -Cᵒ⊖`.
  rw [dualCone]
  exact Set.mem_neg

/-- In a real Hilbert space, the dual cone of a set is the carrier of its inner dual. -/
theorem dualCone_eq_innerDual [CompleteSpace 𝓗] (C : Set 𝓗) :
    Cᵒ⊕ = (ProperCone.innerDual C : Set 𝓗) := by
  ext u
  constructor
  · intro hu
    rw [mem_dualCone_iff] at hu
    rw [polarCone_eq_innerDual_neg C] at hu
    exact ProperCone.neg_mem_innerDual_neg_iff.1 hu
  · intro hu
    -- Apply the same sign-cancellation lemma in reverse, then fold back to the source definition.
    rw [mem_dualCone_iff]
    rw [polarCone_eq_innerDual_neg C]
    exact ProperCone.neg_mem_innerDual_neg_iff.2 hu

/-- A set in a real inner product space is self-dual when it coincides with its dual cone. -/
def IsSelfDual (C : Set 𝓗) : Prop :=
  C = Cᵒ⊕

/-- The self-duality predicate is exactly the equality `C = Cᵒ⊕`. -/
theorem isSelfDual_iff {C : Set 𝓗} :
    C.IsSelfDual ↔ C = Cᵒ⊕ := by
  -- This theorem simply unfolds the definition introduced above.
  rfl

/-- A vector lies in the dual cone exactly when its inner products with all points of the set
are nonnegative. -/
theorem mem_dualCone_iff_forall_inner_nonneg {C : Set 𝓗} {u : 𝓗} :
    u ∈ dualCone C ↔ ∀ x ∈ C, 0 ≤ ⟪x, u⟫_ℝ := by
  rw [mem_dualCone_iff, mem_polarCone_iff_forall_inner_nonpos]
  simp only [inner_neg_right, neg_nonpos]

/-- Enlarging a set can only shrink its dual cone. -/
theorem dualCone_subset_of_subset {C D : Set 𝓗} (hDC : D ⊆ C) :
    dualCone C ⊆ dualCone D := by
  intro u hu
  exact mem_dualCone_iff.mpr (polarCone_subset_of_subset hDC (mem_dualCone_iff.mp hu))

/-- The polar cone of any set is nonempty, since it contains the origin. -/
theorem polarCone_nonempty (C : Set 𝓗) : (polarCone C).Nonempty := by
  refine ⟨0, mem_polarCone_iff_forall_inner_nonpos.mpr ?_⟩
  intro x hx
  simp

/-- The dual cone of any set is nonempty, since it contains the origin. -/
theorem dualCone_nonempty (C : Set 𝓗) : (dualCone C).Nonempty := by
  rcases polarCone_nonempty C with ⟨u, hu⟩
  exact ⟨-u, mem_dualCone_iff.mpr (by simpa using hu)⟩

/-- The polar cone of any set in a real inner product space is closed. -/
theorem isClosed_polarCone (C : Set 𝓗) : IsClosed (polarCone C) := by
  have heq : polarCone C = ⋂ x ∈ C, {u : 𝓗 | ⟪x, u⟫_ℝ ≤ 0} := by
    ext u
    simp only [mem_polarCone_iff_forall_inner_nonpos, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun x hx ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The dual cone of any set in a real inner product space is closed. -/
theorem isClosed_dualCone (C : Set 𝓗) : IsClosed (dualCone C) := by
  exact (isClosed_polarCone C).neg

/-- The polar cone of any set in a real inner product space is convex. -/
theorem convex_polarCone (C : Set 𝓗) : Convex ℝ (polarCone C) := by
  intro u hu v hv a b ha hb hab
  rw [mem_polarCone_iff_forall_inner_nonpos] at hu hv ⊢
  intro x hx
  simpa only [inner_add_right, real_inner_smul_right] using
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu x hx))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv x hx))

/-- The dual cone of any set in a real inner product space is convex. -/
theorem convex_dualCone (C : Set 𝓗) : Convex ℝ (dualCone C) := by
  exact (convex_polarCone C).neg

/-- The polar cone equals its set of strictly positive real scalar multiples. -/
theorem isPositiveCone_polarCone (C : Set 𝓗) : IsPositiveCone (polarCone C) := by
  unfold IsPositiveCone
  refine Subset.antisymm ?_ ?_
  · intro u hu
    exact Set.mem_smul.mpr ⟨1, by simp, u, hu, by simp⟩
  · intro u hu
    rcases Set.mem_smul.mp hu with ⟨a, ha, v, hv, rfl⟩
    rw [mem_polarCone_iff_forall_inner_nonpos] at hv ⊢
    intro x hx
    simpa only [real_inner_smul_right] using
      mul_nonpos_of_nonneg_of_nonpos ha.le (hv x hx)

/-- The dual cone equals its set of strictly positive real scalar multiples. -/
theorem isPositiveCone_dualCone (C : Set 𝓗) : IsPositiveCone (dualCone C) := by
  unfold IsPositiveCone
  refine Subset.antisymm ?_ ?_
  · intro u hu
    exact Set.mem_smul.mpr ⟨1, by simp, u, hu, by simp⟩
  · intro u hu
    rcases Set.mem_smul.mp hu with ⟨a, ha, v, hv, rfl⟩
    apply mem_dualCone_iff.mpr
    simpa only [smul_neg] using
      (isPositiveCone_polarCone C).smul_subset ha
        (Set.smul_mem_smul_set (mem_dualCone_iff.mp hv))

/-- The halfspace cut out by the nonpositive inner-product inequality
with a fixed vector. -/
private def nonpositiveInnerHalfspace (u : 𝓗) : Set 𝓗 :=
  {x | ⟪x, u⟫_ℝ ≤ 0}

/-- Positive scalar multiples remain in the nonpositive inner-product
halfspace. -/
private lemma nonpositiveInnerHalfspace_smul_mem {u : 𝓗} :
    ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃x : 𝓗⦄, x ∈ nonpositiveInnerHalfspace u →
      a • x ∈ nonpositiveInnerHalfspace u := by
  intro a ha x hx
  -- Scale the first inner-product entry and preserve the sign using `ha ≥ 0`.
  dsimp [nonpositiveInnerHalfspace] at hx ⊢
  simpa [real_inner_smul_left] using mul_nonpos_of_nonneg_of_nonpos ha.le hx

/-- Sums remain in the nonpositive inner-product halfspace. -/
private lemma nonpositiveInnerHalfspace_add_mem {u : 𝓗} :
    ∀ ⦃x : 𝓗⦄, x ∈ nonpositiveInnerHalfspace u → ∀ ⦃y : 𝓗⦄,
      y ∈ nonpositiveInnerHalfspace u → x + y ∈ nonpositiveInnerHalfspace u := by
  intro x hx y hy
  -- Add the two inequalities after expanding the inner product in the first argument.
  dsimp [nonpositiveInnerHalfspace] at hx hy ⊢
  simpa [inner_add_left] using add_nonpos hx hy

/-- The nonpositive inner-product halfspace is a convex cone. -/
private def nonpositiveInnerConvexCone (u : 𝓗) : ConvexCone ℝ 𝓗 where
  carrier := nonpositiveInnerHalfspace u
  smul_mem' := nonpositiveInnerHalfspace_smul_mem
  add_mem' := nonpositiveInnerHalfspace_add_mem

/-- The nonpositive inner-product halfspace is closed. -/
private lemma nonpositiveInnerHalfspace_isClosed (u : 𝓗) :
    IsClosed (nonpositiveInnerHalfspace u) := by
  -- Realize the halfspace as the preimage of the closed ray `(-∞, 0]`.
  simpa [nonpositiveInnerHalfspace] using
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- A nonpositive inner-product inequality persists from `C` to its
convex hull, convex-cone hull, and closure. -/
private theorem nonpos_inner_halfspace_stability {C : Set 𝓗} {u : 𝓗}
    (hu : ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 0) :
    (∀ x ∈ convexHull ℝ C, ⟪x, u⟫_ℝ ≤ 0) ∧
      (∀ x ∈ (ConvexCone.hull ℝ C : Set 𝓗), ⟪x, u⟫_ℝ ≤ 0) ∧
      ∀ x ∈ closure C, ⟪x, u⟫_ℝ ≤ 0 := by
  have hC : C ⊆ nonpositiveInnerHalfspace u := by
    intro x hx
    exact hu x hx
  have hconvHull : convexHull ℝ C ⊆ nonpositiveInnerHalfspace u := by
    -- The halfspace is convex, so convex-hull minimality extends the inequality.
    refine convexHull_min hC ?_
    simpa [nonpositiveInnerConvexCone] using (nonpositiveInnerConvexCone u).convex
  have hcone : (ConvexCone.hull ℝ C : Set 𝓗) ⊆ nonpositiveInnerHalfspace u := by
    -- Convex-cone hull minimality extends the inequality.
    intro x hx
    exact (ConvexCone.hull_min (R := ℝ) (s := C) (C := nonpositiveInnerConvexCone u) hC) hx
  have hclosure : closure C ⊆ nonpositiveInnerHalfspace u := by
    -- Closedness of the halfspace transports the inequality to the closure.
    exact closure_minimal hC (nonpositiveInnerHalfspace_isClosed u)
  exact ⟨fun x hx ↦ hconvHull hx, fun x hx ↦ hcone hx, fun x hx ↦ hclosure hx⟩

/-- The polar cone is unchanged by taking the convex-cone hull, since its defining inequalities
are preserved by addition and positive scalar multiplication. -/
theorem polarCone_convexConeHull_eq (C : Set 𝓗) :
    polarCone (ConvexCone.hull ℝ C : Set 𝓗) = polarCone C := by
  ext u
  rw [mem_polarCone_iff_forall_inner_nonpos, mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · intro hu x hx
    exact hu x (by simpa only [] using (ConvexCone.subset_hull (R := ℝ) (s := C) hx))
  · intro hu
    exact (nonpos_inner_halfspace_stability (C := C) (u := u) hu).2.1


/-- The polar cone is unchanged by taking the convex hull, since its defining inequalities
are preserved by convex combinations. -/
theorem polarCone_convexHull_eq (C : Set 𝓗) :
    polarCone (convexHull ℝ C) = polarCone C := by
  apply Subset.antisymm
  · exact polarCone_subset_of_subset (subset_convexHull ℝ C)
  · rw [← polarCone_closure_convexHull_eq C]
    exact polarCone_subset_of_subset subset_closure


/-- The polar cone is unchanged by taking the closure, since the inner product with a fixed
vector is continuous. -/
theorem polarCone_closure_eq (C : Set 𝓗) :
    polarCone (closure C) = polarCone C := by
  ext u
  rw [mem_polarCone_iff_forall_inner_nonpos, mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · intro hu x hx
    exact hu x (subset_closure hx)
  · intro hu
    exact (nonpos_inner_halfspace_stability (C := C) (u := u) hu).2.2


/-- The intersection of the polar and dual cones is the orthogonal set: both sign inequalities
hold exactly when every inner product is zero. -/
theorem polarCone_inter_dualCone_eq_orthogonalSet (C : Set 𝓗) :
    polarCone C ∩ dualCone C = orthogonalSet C := by
  ext u
  rw [mem_orthogonalSet]
  constructor
  · rintro ⟨hu_neg, hu_pos⟩ x hx
    have hnonpos : ⟪x, u⟫_ℝ ≤ 0 := (mem_polarCone_iff_forall_inner_nonpos.mp hu_neg) x hx
    have hnonneg : 0 ≤ ⟪x, u⟫_ℝ := (mem_dualCone_iff_forall_inner_nonneg.mp hu_pos) x hx
    linarith
  · intro hu
    refine ⟨mem_polarCone_iff_forall_inner_nonpos.mpr ?_, mem_dualCone_iff_forall_inner_nonneg.mpr ?_⟩
    · intro x hx
      simp [hu x hx]
    · intro x hx
      simp [hu x hx]


/-- If the closure of the convex-cone hull is symmetric under negation, the polar and dual
cones coincide. -/
theorem polarCone_eq_dualCone_of_closure_convexConeHull_eq_neg {C : Set 𝓗}
    (hC_symm : closure (ConvexCone.hull ℝ C : Set 𝓗) = -closure (ConvexCone.hull ℝ C : Set 𝓗)) :
    polarCone C = dualCone C := by
  ext u
  rw [mem_polarCone_iff_forall_inner_nonpos, mem_dualCone_iff_forall_inner_nonneg]
  constructor
  · intro hu x hx
    have hu_closedCone : ∀ y ∈ closure (ConvexCone.hull ℝ C : Set 𝓗), ⟪y, u⟫_ℝ ≤ 0 := by
      have hu' : u ∈ polarCone (closure (ConvexCone.hull ℝ C : Set 𝓗)) := by
        rw [polarCone_closure_eq, polarCone_convexConeHull_eq]
        exact mem_polarCone_iff_forall_inner_nonpos.mpr hu
      exact mem_polarCone_iff_forall_inner_nonpos.mp hu'
    have hx_closedCone : x ∈ closure (ConvexCone.hull ℝ C : Set 𝓗) := by
      exact subset_closure <| by
        simpa only [] using (ConvexCone.subset_hull (R := ℝ) (s := C) hx)
    have hx_neg_mem : -x ∈ closure (ConvexCone.hull ℝ C : Set 𝓗) := by
      have hx_symm : x ∈ -closure (ConvexCone.hull ℝ C : Set 𝓗) := by
        rw [← hC_symm]
        exact hx_closedCone
      exact Set.mem_neg.mp hx_symm
    have hnonpos : ⟪-x, u⟫_ℝ ≤ 0 := hu_closedCone (-x) hx_neg_mem
    simpa [inner_neg_left] using hnonpos
  · intro hu x hx
    have hneg_u : -u ∈ polarCone C := by
      rw [mem_polarCone_iff_forall_inner_nonpos]
      intro y hy
      have hnonneg : 0 ≤ ⟪y, u⟫_ℝ := hu y hy
      simpa [inner_neg_right] using hnonneg
    have hneg_closedCone : ∀ y ∈ closure (ConvexCone.hull ℝ C : Set 𝓗), ⟪y, -u⟫_ℝ ≤ 0 := by
      have hneg_u' : -u ∈ polarCone (closure (ConvexCone.hull ℝ C : Set 𝓗)) := by
        rw [polarCone_closure_eq, polarCone_convexConeHull_eq]
        exact hneg_u
      exact mem_polarCone_iff_forall_inner_nonpos.mp hneg_u'
    have hx_closedCone : x ∈ closure (ConvexCone.hull ℝ C : Set 𝓗) := by
      exact subset_closure <| by
        simpa only [] using (ConvexCone.subset_hull (R := ℝ) (s := C) hx)
    have hx_neg_mem : -x ∈ closure (ConvexCone.hull ℝ C : Set 𝓗) := by
      have hx_symm : x ∈ -closure (ConvexCone.hull ℝ C : Set 𝓗) := by
        rw [← hC_symm]
        exact hx_closedCone
      exact Set.mem_neg.mp hx_symm
    have hnonpos : ⟪-x, -u⟫_ℝ ≤ 0 := hneg_closedCone (-x) hx_neg_mem
    simpa [inner_neg_left, inner_neg_right] using hnonpos


/-- If the closure of the convex-cone hull is symmetric under negation, the dual cone equals
the orthogonal set. -/
theorem dualCone_eq_orthogonalSet_of_closure_convexConeHull_eq_neg {C : Set 𝓗}
    (hC_symm : closure (ConvexCone.hull ℝ C : Set 𝓗) = -closure (ConvexCone.hull ℝ C : Set 𝓗)) :
    dualCone C = orthogonalSet C := by
  calc
    dualCone C = polarCone C ∩ dualCone C := by
      ext u
      constructor
      · intro hu
        have hneg : u ∈ polarCone C := by
          simpa [polarCone_eq_dualCone_of_closure_convexConeHull_eq_neg hC_symm] using hu
        exact ⟨hneg, hu⟩
      · intro hu
        exact hu.2
    _ = orthogonalSet C := polarCone_inter_dualCone_eq_orthogonalSet C


end Set

namespace Submodule

open scoped Set

/-- The negative polar cone of a real subspace is the carrier of its orthogonal complement. -/
theorem polarCone_eq_orthogonal (K : Submodule ℝ 𝓗) :
    (K : Set 𝓗)ᵒ⊖ = (Kᗮ : Set 𝓗) := by
  ext u
  rw [Set.mem_polarCone_iff_forall_inner_nonpos]
  exact K.forall_inner_nonpos_iff_mem_orthogonal

/-- For a subspace of a real inner product space, the height-one polar set, the negative polar
cone, and the carrier of the orthogonal complement coincide. -/
theorem polarSet_and_polarCone_eq_orthogonal (K : Submodule ℝ 𝓗) :
    (K : Set 𝓗)ᵒ⊙ = (K : Set 𝓗)ᵒ⊖ ∧ (K : Set 𝓗)ᵒ⊖ = (Kᗮ : Set 𝓗) :=
  ⟨(Set.polarCone_eq_polarSet_of_isPositiveCone K.isPositiveCone_coe).symm,
    K.polarCone_eq_orthogonal⟩

end Submodule
