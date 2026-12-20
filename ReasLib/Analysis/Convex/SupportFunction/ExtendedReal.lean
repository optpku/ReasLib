/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yifan Bai, Zaiwen Wen, Guangxuan Pan, Siyuan Shao
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IsLUB
import ReasLib.Data.EReal.Supremum
public import ReasLib.Analysis.Convex.FunctionOn
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Extended-real support functions

The support function of a subset of a real vector space takes the supremum of linear
evaluations. On a real inner product space, fixing an inner-product direction gives
the primal support function. Both constructions are invariant under convex hull.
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

/-- Every point of a set gives a lower bound on its support function. -/
theorem le_support_function_of_mem {C : Set E} {x : E} (hx : x ∈ C) (y : Module.Dual ℝ E) :
    (y x : EReal) ≤ support_function C y := by
  rw [support_function_apply]
  exact le_sSup ⟨x, hx, rfl⟩

/-- If the pairing image has greatest element `a`, then the support function equals `a`. -/
theorem support_function_eq_of_isGreatest_image (C : Set E) (y : Module.Dual ℝ E) {a : EReal}
    (hmax : IsGreatest ((fun x : E ↦ (y x : EReal)) '' C) a) :
    support_function C y = a := by
  rw [support_function_apply]
  exact hmax.csSup_eq

end Dual

section Primal

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal support function of `C` sends each direction `x` to the extended-real
supremum of the inner products `inner ℝ g x` for `g ∈ C`. -/
noncomputable abbrev support_function_primal (C : Set E) : E → EReal :=
  fun x ↦ support_function C ((innerₗ E).flip x)

/-- The primal support function at `x` is the supremum of the extended-real inner products
with `x` in the second argument. -/
theorem support_function_primal_apply_eq_sSup (C : Set E) (x : E) :
    support_function_primal C x = sSup ((fun g : E ↦ (inner ℝ g x : EReal)) '' C) :=
  rfl

/-- An extended-real threshold bounds the primal support in direction `u` exactly when it
bounds the inner product with `u` of every point in `C`. -/
theorem support_function_primal_le_iff {C : Set E} {u : E} {a : EReal} :
    support_function_primal C u ≤ a ↔ ∀ x ∈ C, (inner ℝ x u : EReal) ≤ a := by
  rw [support_function_primal_apply_eq_sSup, sSup_le_iff]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- The primal support function is pointwise monotone under inclusion of sets. -/
theorem support_function_primal_mono {C D : Set E} (hCD : C ⊆ D) (u : E) :
    support_function_primal C u ≤ support_function_primal D u :=
  support_function_primal_le_iff.mpr fun _ hx ↦
    le_support_function_of_mem (hCD hx) ((innerₗ E).flip u)

/-- The support halfspace of `C` in direction `u` consists of the points whose inner product
with `u` is at most the extended-real support value of `C` in that direction. -/
def supportHalfspace (C : Set E) (u : E) : Set E :=
  {x | (inner ℝ x u : EReal) ≤ support_function_primal C u}

/-- Membership in a support halfspace is the defining inner-product inequality. -/
theorem mem_supportHalfspace_iff (C : Set E) (u x : E) :
    x ∈ supportHalfspace C u ↔ (inner ℝ x u : EReal) ≤ support_function_primal C u :=
  Iff.rfl

/-- Every point of `C` belongs to its support halfspace in every direction. -/
theorem subset_supportHalfspace (C : Set E) (u : E) : C ⊆ supportHalfspace C u :=
  fun _ hx ↦ (mem_supportHalfspace_iff C u _).mpr
    (le_support_function_of_mem hx ((innerₗ E).flip u))

/-- When `C` is nonempty and its support value in direction `u` is below `⊤`, its support
halfspace is the real sublevel set at the real value of that support. -/
private theorem supportHalfspace_eq_real_of_nonempty_of_ne_top {C : Set E}
    (hC : C.Nonempty) {u : E} (ht : support_function_primal C u ≠ ⊤) :
    supportHalfspace C u = {x | inner ℝ x u ≤ (support_function_primal C u).toReal} := by
  obtain ⟨y, hy⟩ := hC
  have hy_le := (mem_supportHalfspace_iff C u y).mp (subset_supportHalfspace C u hy)
  have hb : support_function_primal C u ≠ ⊥ :=
    ((EReal.bot_lt_coe _).trans_le hy_le).ne'
  ext x
  change x ∈ supportHalfspace C u ↔ inner ℝ x u ≤ (support_function_primal C u).toReal
  rw [mem_supportHalfspace_iff, ← EReal.coe_le_coe_iff, EReal.coe_toReal ht hb]

/-- Every support halfspace is closed, including the empty and whole-space cases. -/
theorem isClosed_supportHalfspace (C : Set E) (u : E) : IsClosed (supportHalfspace C u) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · have hempty : supportHalfspace (∅ : Set E) u = ∅ := by
      ext x
      simp [mem_supportHalfspace_iff, EReal.coe_ne_bot]
    rw [hempty]
    exact isClosed_empty
  by_cases ht : support_function_primal C u = ⊤
  · have huniv : supportHalfspace C u = Set.univ := by
      ext x
      simp only [mem_supportHalfspace_iff, ht, le_top, Set.mem_univ]
    rw [huniv]
    exact isClosed_univ
  rw [supportHalfspace_eq_real_of_nonempty_of_ne_top hC ht]
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Every support halfspace is convex, including the empty and whole-space cases. -/
theorem convex_supportHalfspace (C : Set E) (u : E) : Convex ℝ (supportHalfspace C u) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · have hempty : supportHalfspace (∅ : Set E) u = ∅ := by
      ext x
      simp [mem_supportHalfspace_iff, EReal.coe_ne_bot]
    rw [hempty]
    exact convex_empty
  by_cases ht : support_function_primal C u = ⊤
  · have huniv : supportHalfspace C u = Set.univ := by
      ext x
      simp only [mem_supportHalfspace_iff, ht, le_top, Set.mem_univ]
    rw [huniv]
    exact convex_univ
  rw [supportHalfspace_eq_real_of_nonempty_of_ne_top hC ht]
  exact convex_halfSpace_le ((innerₗ E).flip u).isLinear (support_function_primal C u).toReal

/-- The primal support function of a singleton is the extended-real inner product of its
point with the given direction. -/
@[simp]
theorem support_function_primal_singleton (x u : E) :
    support_function_primal ({x} : Set E) u = (inner ℝ x u : EReal) := by
  rw [support_function_primal_apply_eq_sSup, Set.image_singleton, sSup_singleton]

open scoped Pointwise in
/-- The primal support of the translate `C - {p}` in direction `u` is nonpositive exactly when
the inner product of each displacement `z - p` for `z ∈ C` with `u` is nonpositive. -/
theorem support_function_primal_sub_singleton_le_zero_iff {C : Set E} {u p : E} :
    support_function_primal (C - ({p} : Set E)) u ≤ 0 ↔ ∀ z ∈ C, inner ℝ (z - p) u ≤ 0 := by
  rw [support_function_primal_apply_eq_sSup]
  constructor
  · intro hsup z hz
    have hmem : z - p ∈ C - ({p} : Set E) := Set.sub_mem_sub hz (Set.mem_singleton p)
    have himage : (inner ℝ (z - p) u : EReal) ∈
        (fun v : E ↦ (inner ℝ v u : EReal)) '' (C - ({p} : Set E)) :=
      ⟨z - p, hmem, rfl⟩
    exact EReal.coe_nonpos.mp ((le_sSup himage).trans hsup)
  · intro hinner
    refine sSup_le ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, q, hq, rfl⟩ := Set.mem_sub.mp hv
    have hqp : q = p := Set.mem_singleton_iff.mp hq
    subst q
    exact EReal.coe_nonpos.mpr (hinner z hz)

open scoped Pointwise in
/-- The primal support of `C` in direction `u` is bounded by the inner product of `x` with
`u` exactly when the primal support of the translate `C - {x}` in direction `u` is nonpositive. -/
theorem support_function_primal_le_inner_iff_sub_singleton_nonpos
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} {x u : H} :
    support_function_primal C u ≤ (inner ℝ x u : EReal) ↔
      support_function_primal (C - ({x} : Set H)) u ≤ 0 := by
  rw [support_function_primal_sub_singleton_le_zero_iff, support_function_primal_le_iff]
  simp only [EReal.coe_le_coe_iff, inner_sub_left, sub_nonpos]

/-- The extended-real primal support function of a nonempty set in a real inner-product space
is positively homogeneous for every bundled nonnegative scalar. -/
theorem support_function_primal_nnreal_smul (Q : Set E) (hQ : Q.Nonempty) (x : E)
    (τ : NNReal) :
    support_function_primal Q (τ • x) = (τ : EReal) * support_function_primal Q x := by
  rw [NNReal.smul_def, EReal.coe_nnreal_eq_coe_real]
  by_cases hτ : τ = 0
  · subst τ
    -- The support value at zero is the supremum of the constant-zero image of the nonempty set.
    simp only [NNReal.coe_zero, zero_smul, EReal.coe_zero, zero_mul,
      support_function_primal_apply_eq_sSup, inner_zero_right, hQ.image_const, sSup_singleton]
  · have hτpos : 0 < (τ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hτ)
    -- Pull the positive scalar through the supremum of the inner products indexed by the set.
    rw [support_function_primal_apply_eq_sSup, support_function_primal_apply_eq_sSup,
      Set.image_eq_range, Set.image_eq_range]
    simpa only [inner_smul_right, EReal.coe_mul] using
      erealPosMul_sSup_range (τ : ℝ) hτpos (fun g : Q ↦ (inner ℝ (g : E) x : EReal))

/-- A nonnegative real scalar multiplies the primal support value of a nonempty set by the
same scalar when it scales the direction. -/
theorem support_function_primal_nonneg_smul (Q : Set E) (hQ : Q.Nonempty) (x : E)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    support_function_primal Q (τ • x) = (τ : EReal) * support_function_primal Q x := by
  simpa only [NNReal.smul_def, EReal.coe_nnreal_eq_coe_real, Real.coe_toNNReal _ hτ] using
    support_function_primal_nnreal_smul Q hQ x (Real.toNNReal τ)

/-- Evaluating the primal support function of `C` at `x` is the support function of `C` at the
dual vector given by `toDualMap ℝ E x`. -/
@[simp]
theorem support_function_primal_apply (C : Set E) (x : E) :
    support_function_primal C x = support_function C (toDualMap ℝ E x) := by
  change sSup ((fun g : E ↦ (inner ℝ g x : EReal)) '' C) =
    sSup ((fun g : E ↦ (inner ℝ x g : EReal)) '' C)
  simp only [real_inner_comm x]

/-- The primal support function at `x` is the supremum of the extended-real inner products
with `x` in the first argument. -/
theorem support_function_eq_sSup (C : Set E) (x : E) :
    support_function_primal C x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C) :=
  (support_function_primal_apply C x).trans rfl

/-- The primal support function of the convex hull of `A` equals that of `A`. -/
theorem support_function_primal_convexHull_eq (A : Set E) :
    support_function_primal (convexHull ℝ A) = support_function_primal A :=
  funext fun x ↦ support_function_convexHull_dual_apply A ((innerₗ E).flip x)

/-- The primal support function of `A` equals that of its convex hull. -/
lemma support_function_eq_support_function_convexHull (A : Set E) :
    support_function_primal A = support_function_primal (convexHull ℝ A) :=
  (support_function_primal_convexHull_eq A).symm

/-- At each direction `x`, the primal support function of the convex hull of `A` has the
same value as the primal support function of `A`. -/
@[simp]
theorem support_function_convexHull_apply (A : Set E) (x : E) :
    support_function_primal (convexHull ℝ A) x = support_function_primal A x :=
  congrFun (support_function_primal_convexHull_eq A) x

/-- In a real inner-product space, the extended-real support function of the convex hull of
the union of two sets is the pointwise maximum of their primal support functions. -/
theorem support_function_primal_convexHull_union_apply (Q₁ Q₂ : Set E) (x : E) :
    support_function_primal (convexHull ℝ (Q₁ ∪ Q₂)) x =
      max (support_function_primal Q₁ x) (support_function_primal Q₂ x) := by
  rw [support_function_convexHull_apply]
  calc
    support_function_primal (Q₁ ∪ Q₂) x =
        support_function_primal Q₁ x ⊔ support_function_primal Q₂ x := by
      simp only [support_function_primal_apply_eq_sSup, Set.image_union, sSup_union]
    _ = max (support_function_primal Q₁ x) (support_function_primal Q₂ x) :=
      le_antisymm (sup_le (le_max_left _ _) (le_max_right _ _)) (max_le le_sup_left le_sup_right)

/-- The support function of the symmetric pair `{g, -g}` is `|⟪g, x⟫|`. -/
lemma primal_pair_neg_eq_abs_inner
    (g x : E) :
    SupportFunction.support_function_primal ({g, -g} : Set E) x = (((|inner ℝ g x| : ℝ)) : EReal) := by
  rw [SupportFunction.support_function_primal_apply_eq_sSup, Set.image_pair, sSup_pair]
  have hinner_neg : inner ℝ (-g) x = - inner ℝ g x := by
    simp
  -- Rewrite the `-g` contribution to the support function in the same scalar normal form.
  rw [hinner_neg, EReal.coe_neg]
  by_cases h : 0 ≤ inner ℝ g x
  · have hneg : -(inner ℝ g x) ≤ inner ℝ g x := by
      linarith
    have hneg' : (-((inner ℝ g x : ℝ) : EReal)) ≤ ((inner ℝ g x : ℝ) : EReal) := by
      exact_mod_cast hneg
    calc
      max (((inner ℝ g x : ℝ)) : EReal) (-(((inner ℝ g x : ℝ)) : EReal))
          = (((inner ℝ g x : ℝ)) : EReal) := max_eq_left hneg'
      _ = (((|inner ℝ g x| : ℝ)) : EReal) := by rw [abs_of_nonneg h]
  · have hle : inner ℝ g x ≤ 0 := le_of_not_ge h
    have hneg : inner ℝ g x ≤ -(inner ℝ g x) := by
      linarith
    have hneg' : (((inner ℝ g x : ℝ)) : EReal) ≤ -(((inner ℝ g x : ℝ)) : EReal) := by
      exact_mod_cast hneg
    calc
      max (((inner ℝ g x : ℝ)) : EReal) (-(((inner ℝ g x : ℝ)) : EReal))
          = -(((inner ℝ g x : ℝ)) : EReal) := max_eq_right hneg'
      _ = (((-(inner ℝ g x) : ℝ)) : EReal) := by rw [← EReal.coe_neg]
      _ = (((|inner ℝ g x| : ℝ)) : EReal) := by
            rw [(abs_of_nonpos hle).symm]

end Primal

section

open scoped InnerProductSpace Pointwise

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal support function of a nonempty set is strictly above `-∞` in every direction. -/
theorem bot_lt_support_function_primal (C : Set E) (hC : C.Nonempty) (u : E) :
    (⊥ : EReal) < support_function_primal C u := by
  obtain ⟨x, hx⟩ := hC
  exact (EReal.bot_lt_coe _).trans_le (le_support_function_of_mem hx ((innerₗ E).flip u))

/-- Scaling the direction of a real inner-product image is equivalent to taking the image of
the scaled set in the original direction. -/
private lemma inner_image_right_smul_eq_image_smul_set (C : Set E) (ρ : ℝ) (u : E) :
    ((fun x : E ↦ (⟪x, ρ • u⟫_ℝ : EReal)) '' C) =
      ((fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) '' (ρ • C)) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ρ • x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [real_inner_smul_left, real_inner_smul_right]
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [real_inner_smul_left, real_inner_smul_right]

/-- Precomposing the primal support function of `C` with multiplication by `ρ` gives the
primal support function of the dilated set `ρ • C` for every real scalar `ρ`. -/
theorem support_function_primal_comp_smul (C : Set E) (ρ : ℝ) :
    support_function_primal C ∘ (fun u : E ↦ ρ • u) = support_function_primal (ρ • C) := by
  funext u
  simp only [Function.comp_apply, support_function_primal_apply_eq_sSup]
  exact congrArg sSup (inner_image_right_smul_eq_image_smul_set C ρ u)

end

/-- The primal support function of a nonempty set vanishes at direction zero. -/
lemma support_function_primal_zero_eq_zero_of_nonempty
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hQ_nonempty : Q.Nonempty) :
    support_function_primal Q (0 : E) = 0 := by
  rw [support_function_primal_apply_eq_sSup]
  rcases hQ_nonempty with ⟨g, hg⟩
  have himage : ((fun z : E ↦ (inner ℝ z (0 : E) : EReal)) '' Q) = {0} := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp
    · intro ha
      rw [Set.mem_singleton_iff] at ha
      exact ⟨g, hg, by simp [ha]⟩
  rw [himage, sSup_singleton]

/-- For a finite nonempty family in a real inner-product space, the real value of the primal
support function of its range is the attained maximum of the inner products in direction `x`. -/
lemma support_function_primal_range_toReal_eq_sup_inner
    {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (x : E) :
    (support_function_primal (Set.range a) x).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ inner ℝ (a i) x) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ inner ℝ (a i) x)
  have hupper : support_function_primal (Set.range a) x ≤ (M : EReal) := by
    -- Every inner product from the finite family is bounded by the attained maximum `M`.
    rw [support_function_primal_apply_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨y, ⟨i, rfl⟩, rfl⟩
    exact show (((inner ℝ (a i) x : ℝ) : EReal) ≤ (M : EReal)) by
      exact_mod_cast
        (Finset.le_sup' (f := fun j : ι ↦ inner ℝ (a j) x) (Finset.mem_univ i))
  have hlower : (M : EReal) ≤ support_function_primal (Set.range a) x := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι ↦ inner ℝ (a j) x)
    rw [support_function_primal_apply_eq_sSup]
    have hi_mem :
        (((inner ℝ (a i) x : ℝ) : EReal)) ≤
          sSup ((fun g : E ↦ ((inner ℝ g x : ℝ) : EReal)) '' Set.range a) :=
      le_sSup ⟨a i, Set.mem_range_self i, rfl⟩
    have hM : (M : EReal) = (((inner ℝ (a i) x : ℝ) : EReal)) := by
      exact_mod_cast hi
    calc
      (M : EReal) = (((inner ℝ (a i) x : ℝ) : EReal)) := hM
      _ ≤ sSup ((fun g : E ↦ ((inner ℝ g x : ℝ) : EReal)) '' Set.range a) := hi_mem
  have hξ : support_function_primal (Set.range a) x = (M : EReal) := le_antisymm hupper hlower
  -- Passing to `toReal` recovers the finite attained maximum.
  simpa [M] using congrArg EReal.toReal hξ

/-- The real value of the primal support function of a finite range is the supremum of the
corresponding inner products. For an empty family, both real values are zero. -/
lemma support_function_primal_range_toReal_eq_sSup_inner
    {ι : Type v} [Fintype ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (x : E) :
    (support_function_primal (Set.range a) x).toReal =
      sSup (Set.range fun i : ι ↦ inner ℝ (a i) x) := by
  classical
  by_cases h : Nonempty ι
  · rw [support_function_primal_range_toReal_eq_sup_inner]
    simpa only [Finset.coe_univ, Set.image_univ] using
      (Finset.sup'_eq_csSup_image Finset.univ Finset.univ_nonempty
        (fun i : ι ↦ inner ℝ (a i) x))
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp h
    rw [Set.range_eq_empty a, support_function_primal_apply_eq_sSup, Set.image_empty,
      sSup_empty, EReal.toReal_bot, Set.range_eq_empty, Real.sSup_empty]

/-- If `s ⊆ t ⊆ closure s`, `s` is nonempty, and `t` is bounded above,
then the two `sSup` values coincide. -/
private lemma sSup_eq_of_subset_of_subset_closure
    {s t : Set EReal} (hs : s.Nonempty) (ht_bdd : BddAbove t)
    (hst : s ⊆ t) (hts : t ⊆ closure s) :
    sSup t = sSup s := by
  -- The two suprema share the same least-upper-bound data once `t` sits in `closure s`.
  refine (isLUB_csSup (hs.mono hst) ht_bdd).unique ?_
  exact
    ((isLUB_iff_of_subset_of_subset_closure hst hts).1
      (isLUB_csSup hs (ht_bdd.mono hst)))

section Closure

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replacing a set by its topological closure does not change its primal support function. -/
lemma support_function_eq_support_function_closure (A : Set E) :
    support_function_primal A = support_function_primal (closure A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [closure_empty]
  funext x
  let f : E → EReal := fun z ↦ (inner ℝ x z : EReal)
  have hf : Continuous f := continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)
  rw [support_function_eq_sSup, support_function_eq_sSup]
  exact (sSup_eq_of_subset_of_subset_closure (hA.image f)
    ⟨⊤, fun _ _ ↦ le_top⟩ (Set.image_mono subset_closure)
    (image_closure_subset_closure_image hf)).symm

/-- The extended-real primal support function of a set in a real inner-product space is unchanged
by passing to its convex hull and then to its closed convex hull.

Linear evaluations on the convex hull are bounded above by the original support value.
Continuity extends this bound to the closure, and the inclusions give the reverse inequalities. -/
theorem support_function_primal_eq_convexHull_and_closure (C : Set E) :
    support_function_primal C = support_function_primal (convexHull ℝ C) ∧
      support_function_primal (convexHull ℝ C) =
        support_function_primal (closure (convexHull ℝ C)) :=
  ⟨support_function_eq_support_function_convexHull C,
    support_function_eq_support_function_closure (convexHull ℝ C)⟩

/-- The primal support value at `x` is unchanged when `A` is replaced by its closure. -/
@[simp]
theorem support_function_closure_apply (A : Set E) (x : E) :
    support_function_primal (closure A) x = support_function_primal A x :=
  congrFun (support_function_eq_support_function_closure A).symm x

/-- The extended-real primal support function of a set in a real inner-product space equals
the primal support function of its closed convex hull. -/
theorem support_function_primal_closure_convexHull_eq (C : Set E) :
    support_function_primal (closure (convexHull ℝ C)) = support_function_primal C := by
  obtain ⟨hconv, hclosure⟩ := support_function_primal_eq_convexHull_and_closure C
  exact hclosure.symm.trans hconv.symm

end Closure

end SupportFunction

section

open scoped InnerProductSpace

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The `EReal`-valued infimum of the functional `x ↦ ⟪x, u⟫` on `D`. -/
noncomputable abbrev innerInfimumOn (D : Set 𝓗) (u : 𝓗) : EReal :=
  sInf ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' D)

/-- The inner-product infimum on `D` is the infimum of the image of `D` under
`x ↦ ⟪x, u⟫`. -/
theorem innerInfimumOn_eq_sInf_image (D : Set 𝓗) (u : 𝓗) :
    innerInfimumOn D u = sInf ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' D) := rfl

/-- In each direction, the extended-real inner-product infimum is unchanged by passing
from a set to its closed convex hull. -/
theorem innerInfimumOn_closure_convexHull_eq (C : Set 𝓗) (u : 𝓗) :
    innerInfimumOn (closure (convexHull ℝ C)) u = innerInfimumOn C u := by
  have hneg (D : Set 𝓗) :
      -SupportFunction.support_function_primal D (-u) = innerInfimumOn D u := by
    have himage : (-·) '' ((fun x : 𝓗 ↦ (⟪x, -u⟫_ℝ : EReal)) '' D) =
        (fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' D := by
      rw [Set.image_image]
      simp only [inner_neg_right, EReal.coe_neg, neg_neg]
    rw [SupportFunction.support_function_primal_apply_eq_sSup,
      EReal.sSup_eq_neg_sInf_image_neg, neg_neg, innerInfimumOn_eq_sInf_image, himage]
  rw [← hneg (closure (convexHull ℝ C)), ← hneg C,
    SupportFunction.support_function_primal_closure_convexHull_eq]

/-- The inner-product infimum over a singleton is its unique value. -/
@[simp] theorem innerInfimumOn_singleton (x u : 𝓗) :
    innerInfimumOn ({x} : Set 𝓗) u = (⟪x, u⟫_ℝ : EReal) := by
  rw [innerInfimumOn_eq_sInf_image, Set.image_singleton, sInf_singleton]

end

end

/-- Evaluating the dot product against a fixed vector gives an affine real function, whose
coercion to `EReal` has convex epigraph. -/
private lemma convexFunctionOn_ereal_dotProduct_fixed {n : Nat} (η : Fin n → ℝ) :
    ConvexFunctionOn Set.univ (fun ξ => ((dotProduct ξ η : ℝ) : EReal)) := by
  let l : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip η
  exact convexFunctionOn_of_convexOn_real (LinearMap.convexOn l convex_univ)

/-- In finite dot-product coordinates, the extended-real support function of any set is
convex. Its value is the supremum of the pairings with points of the set. -/
public theorem convexFunctionOn_supportFunctionEReal {n : Nat} (C : Set (Fin n → ℝ)) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fun ξ => sSup {z : EReal | ∃ η ∈ C, z = ((dotProduct ξ η : ℝ) : EReal)}) := by
  let f : C → (Fin n → ℝ) → EReal := fun η ξ => ((dotProduct ξ η : ℝ) : EReal)
  have hsup (ξ : Fin n → ℝ) :
      sSup {z : EReal | ∃ η ∈ C, z = ((dotProduct ξ η : ℝ) : EReal)} = ⨆ η, f η ξ := by
    let l : (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ ξ
    have himage :
        {z : EReal | ∃ η ∈ C, z = ((dotProduct ξ η : ℝ) : EReal)} =
          (fun η => (l η : EReal)) '' C := by
      ext z
      exact ⟨fun ⟨η, hη, hz⟩ => ⟨η, hη, hz.symm⟩,
        fun ⟨η, hη, hz⟩ => ⟨η, hη, hz.symm⟩⟩
    have hrange : (fun η => (l η : EReal)) '' C = Set.range (fun η : C => f η ξ) := by
      ext z
      exact ⟨fun ⟨η, hη, hz⟩ => ⟨⟨η, hη⟩, hz⟩, fun ⟨η, hz⟩ => ⟨η, η.property, hz⟩⟩
    calc
      _ = SupportFunction.support_function C l := by
        rw [SupportFunction.support_function_apply, himage]
      _ = _ := by rw [SupportFunction.support_function_apply, hrange, sSup_range]
  simp only [hsup]
  exact convexFunctionOn_iSup (fun η => convexFunctionOn_ereal_dotProduct_fixed η.1)
