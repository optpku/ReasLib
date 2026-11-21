module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Normed.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Convex.PolarCone
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Topology.Semicontinuity.EReal
import ReasLib.Data.EReal.Supremum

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

/-- Every point of a set gives a lower bound on its support function. -/
theorem le_support_function_of_mem {C : Set E} {x : E} (hx : x ∈ C) (y : Module.Dual ℝ E) :
    (y x : EReal) ≤ support_function C y := by
  rw [support_function_apply]
  exact le_sSup ⟨x, hx, rfl⟩

/-- The support function of a nonempty set is strictly above bottom. -/
theorem bot_lt_support_function (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) :
    ⊥ < support_function C y := by
  rcases hC with ⟨x, hx⟩
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hle : (y x : EReal) ≤ support_function C y := le_support_function_of_mem hx y
  rw [hbot] at hle
  exact EReal.coe_ne_bot (y x) (le_bot_iff.mp hle)

/-- The support function of a nonempty set never takes the value bottom. -/
theorem support_function_ne_bot (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) :
    support_function C y ≠ ⊥ :=
  ne_of_gt (bot_lt_support_function C hC y)

/-- If the pairing image has greatest element `a`, then the support function equals `a`. -/
theorem support_function_eq_of_isGreatest_image (C : Set E) (y : Module.Dual ℝ E) {a : EReal}
    (hmax : IsGreatest ((fun x : E ↦ (y x : EReal)) '' C) a) :
    support_function C y = a := by
  rw [support_function_apply]
  exact hmax.csSup_eq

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

open scoped InnerProductSpace Pointwise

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

/-- The extended-real inner-product image of a Minkowski sum in a fixed direction is the
pairwise-sum image of the two inner-product images. -/
private lemma inner_image_add_eq_image2_add (C D : Set E) (u : E) :
    ((fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) '' (C + D)) =
      Set.image2 (· + ·) ((fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) '' C)
        ((fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) '' D) := by
  ext r
  constructor
  · intro hr
    rcases hr with ⟨x, hx, rfl⟩
    rcases Set.mem_add.mp hx with ⟨c, hc, d, hd, rfl⟩
    -- Unpack membership in the Minkowski sum and distribute the inner product over addition.
    refine Set.mem_image2.mpr ?_
    refine ⟨(⟪c, u⟫_ℝ : EReal), ⟨c, hc, rfl⟩, (⟪d, u⟫_ℝ : EReal), ⟨d, hd, rfl⟩, ?_⟩
    simp only [inner_add_left, EReal.coe_add]
  · intro hr
    rcases Set.mem_image2.mp hr with ⟨a, ha, b, hb, hab⟩
    rcases ha with ⟨c, hc, rfl⟩
    rcases hb with ⟨d, hd, rfl⟩
    -- Reassemble the scalar witnesses into a point of the Minkowski sum.
    refine ⟨c + d, Set.mem_add.mpr ⟨c, hc, d, hd, rfl⟩, ?_⟩
    simpa only [inner_add_left, EReal.coe_add] using hab

/-- The primal support function of the Minkowski sum of two subsets of a real inner product
space is the pointwise sum of their primal support functions. -/
theorem support_function_primal_minkowski_sum_eq_add (C D : Set E) :
    support_function_primal (C + D) = support_function_primal C + support_function_primal D := by
  funext u
  have hPairing : (fun x : E ↦ (⟪u, x⟫_ℝ : EReal)) = (fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) := by
    funext x
    rw [real_inner_comm x u]
  simp only [Pi.add_apply, support_function_eq_sSup, hPairing]
  rw [inner_image_add_eq_image2_add, EReal.sSup_image2_add]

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
      simpa [f, InnerProductSpace.toDualMap_apply_apply] using!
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
      simpa [InnerProductSpace.toDualMap_apply_apply] using!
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

/-- Dilating a set by a real scalar multiplies each value in its extended-real inner-product
image by that scalar. -/
private lemma inner_image_smul_set_eq_ereal_mul_image (C : Set E) (γ : ℝ) (u : E) :
    ((fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) '' (γ • C)) =
      ((fun t : EReal ↦ (γ : EReal) * t) '' ((fun x : E ↦ (⟪x, u⟫_ℝ : EReal)) '' C)) := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨x, hx, rfl⟩
    refine ⟨(⟪x, u⟫_ℝ : EReal), ⟨x, hx, rfl⟩, ?_⟩
    simp only [real_inner_smul_left, EReal.coe_mul]
  · rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨x, hx, rfl⟩
    refine ⟨γ • x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [real_inner_smul_left, EReal.coe_mul]

/-- Multiplication by a strictly positive real scalar preserves the supremum of any set
of extended real values. -/
private lemma ereal_pos_mul_sSup (S : Set EReal) {γ : ℝ} (hγ : 0 < γ) :
    sSup ((fun t : EReal ↦ (γ : EReal) * t) '' S) = (γ : EReal) * sSup S := by
  rw [Set.image_eq_range]
  simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using
    erealPosMul_sSup_range γ hγ (fun t : S ↦ (t : EReal))

/-- Reflection through the origin preserves the real interval `[-1, 1]`. -/
private lemma neg_one_smul_Icc_neg_one_one :
    ((-1 : ℝ) • Set.Icc (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (-1 : ℝ) • y ∈ Set.Icc (-1 : ℝ) 1
    rw [neg_one_smul]
    rcases hy with ⟨hy₁, hy₂⟩
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨-x, ?_, by simp⟩
    rcases hx with ⟨hx₁, hx₂⟩
    exact ⟨by linarith, by linarith⟩

/-- The primal support function of the real interval `[-1, 1]` takes the value `1` at
direction `1`, where the right endpoint attains the supremum. -/
private lemma support_function_primal_Icc_neg_one_one_at_one :
    support_function_primal (Set.Icc (-1 : ℝ) 1) (1 : ℝ) = 1 := by
  rw [support_function_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx₁ : x ≤ 1 := hx.2
    simpa only [Real.inner_apply, one_mul] using
      (show (x : EReal) ≤ (1 : EReal) by exact_mod_cast hx₁)
  · exact le_sSup ⟨1, by simp, by simp⟩

/-- Precomposing the primal support function of `C` with multiplication by `ρ` gives the
primal support function of the dilated set `ρ • C` for every real scalar `ρ`. -/
theorem support_function_primal_comp_smul (C : Set E) (ρ : ℝ) :
    support_function_primal C ∘ (fun u : E ↦ ρ • u) = support_function_primal (ρ • C) := by
  funext u
  simp only [Function.comp_apply, support_function_eq_sSup,
    ← real_inner_comm (ρ • u), ← real_inner_comm u]
  exact congrArg sSup (inner_image_right_smul_eq_image_smul_set C ρ u)

/-- Precomposing the primal support function of any set `C` with multiplication by a strictly
positive real scalar `γ` is the same as multiplying its extended-real values by `γ`. -/
theorem support_function_primal_comp_pos_smul (C : Set E) {γ : ℝ} (hγ : 0 < γ) :
    support_function_primal C ∘ (fun u : E ↦ γ • u) =
      fun u : E ↦ (γ : EReal) * support_function_primal C u := by
  rw [support_function_primal_comp_smul]
  funext u
  simp only [support_function_eq_sSup, ← real_inner_comm u]
  rw [inner_image_smul_set_eq_ereal_mul_image C γ u]
  exact ereal_pos_mul_sSup _ hγ

/-- For the real interval `[-1, 1]`, precomposing its primal support function with multiplication
by `-1` differs from multiplying its values by `-1`. The two values at direction `1`
are `1` and `-1`, respectively. -/
theorem support_function_primal_Icc_comp_neg_one_ne :
    support_function_primal (Set.Icc (-1 : ℝ) 1) ∘ (fun u : ℝ ↦ (-1 : ℝ) • u) ≠
      fun u : ℝ ↦ ((-1 : ℝ) : EReal) * support_function_primal (Set.Icc (-1 : ℝ) 1) u := by
  intro hEq
  rw [support_function_primal_comp_smul, neg_one_smul_Icc_neg_one_one] at hEq
  have hEval := congrFun hEq (1 : ℝ)
  simp only [support_function_primal_Icc_neg_one_one_at_one, mul_one] at hEval
  have hReal : (1 : ℝ) = -1 := EReal.coe_injective (by simpa only [EReal.coe_one] using hEval)
  linarith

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

namespace SupportFunction

open Metric

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The support function of the closed unit ball in a finite-dimensional real normed space equals the dual norm. -/
theorem support_function_unit_ball_eq_dualNorm (y : Module.Dual ℝ E) :
    support_function (closedBall (0 : E) 1) y = (dualNorm y : EReal) := by
  let f : E →L[ℝ] ℝ := y.toContinuousLinearMap
  have hcompact : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  have hnonempty : (closedBall (0 : E) 1).Nonempty := nonempty_closedBall.2 zero_le_one
  obtain ⟨x, hx_mem, hx_max⟩ := hcompact.exists_isMaxOn hnonempty f.continuous.continuousOn
  have hdual_nonneg : 0 ≤ dualNorm y := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact norm_nonneg y.toContinuousLinearMap
  have hyx_nonneg : 0 ≤ y x := by
    simpa [f] using hx_max (by simp : (0 : E) ∈ closedBall (0 : E) 1)
  have hdual_le : dualNorm y ≤ y x := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    change ‖y‖ ≤ y x
    refine (ContinuousLinearMap.opNorm_le_iff hyx_nonneg).2 fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · let u : E := ‖z‖⁻¹ • z
      have hu_mem : u ∈ closedBall (0 : E) 1 := by
        refine mem_closedBall_zero_iff.mpr ?_
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have hneg_u_mem : -u ∈ closedBall (0 : E) 1 := by
        refine mem_closedBall_zero_iff.mpr ?_
        simpa using (mem_closedBall_zero_iff.mp hu_mem)
      have hu_le : y u ≤ y x := by
        simpa [f] using hx_max hu_mem
      have hneg_u_le : y (-u) ≤ y x := by
        simpa [f] using hx_max hneg_u_mem
      have hu_abs_le : |y u| ≤ y x := by
        refine abs_le.2 ⟨?_, hu_le⟩
        have hneg : -(y u) ≤ y x := by
          simpa using hneg_u_le
        simpa using neg_le_neg hneg
      have hz_decomp : ‖z‖ • u = z := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
      calc
        ‖y z‖ = ‖y (‖z‖ • u)‖ := by rw [hz_decomp]
        _ = ‖‖z‖ • y u‖ := by rw [map_smul]
        _ = ‖z‖ * ‖y u‖ := by simp
        _ ≤ ‖z‖ * y x := by
          gcongr
          simpa [Real.norm_eq_abs] using hu_abs_le
        _ = y x * ‖z‖ := by ring
  have hyx_le : y x ≤ dualNorm y := by
    calc
      y x ≤ |y x| := le_abs_self _
      _ ≤ dualNorm y * ‖x‖ := abs_apply_le_dual_norm_mul_norm y x
      _ ≤ dualNorm y := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx_mem) hdual_nonneg
  rw [support_function_apply]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro z ⟨z, hz_mem, rfl⟩
    change (y z : EReal) ≤ (dualNorm y : EReal)
    exact_mod_cast
      calc
        y z ≤ |y z| := le_abs_self _
        _ ≤ dualNorm y * ‖z‖ := abs_apply_le_dual_norm_mul_norm y z
        _ ≤ dualNorm y := by
          simpa [mul_one] using
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz_mem) hdual_nonneg
  · calc
      (dualNorm y : EReal) = (y x : EReal) := by
        exact_mod_cast (le_antisymm hyx_le hdual_le).symm
      _ ≤ sSup ((fun z : E ↦ (y z : EReal)) '' closedBall (0 : E) 1) := by
        exact le_sSup ⟨x, hx_mem, rfl⟩

end


end SupportFunction


section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- For a cone containing zero, its support function is the extended indicator of its polar cone. -/
theorem support_function_eq_indicatorFunction_polarCone
    (K : Set E) (hK : IsCone K) (h0 : (0 : E) ∈ K) :
    SupportFunction.support_function K = δ_(polar_cone K) := by
  classical
  ext y
  by_cases hy : y ∈ polar_cone K
  · rw [extendedIndicator_of_mem hy]
    apply SupportFunction.support_function_eq_of_isGreatest_image K y
    constructor
    · refine ⟨0, h0, ?_⟩
      simp
    · rintro _ ⟨x, hx, rfl⟩
      have hyx : y x ≤ 0 := (mem_polar_cone K y).mp hy x hx
      exact show ((y x : ℝ) : EReal) ≤ 0 by exact_mod_cast hyx
  · rw [extendedIndicator_of_not_mem hy]
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    have hneg : ¬ (∀ x ∈ K, y x ≤ 0) := by
      simpa [mem_polar_cone] using hy
    push Not at hneg
    rcases hneg with ⟨x, hxK, hxpos⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (r / y x)
    have hlarge : r < (n : ℝ) * y x := by
      have hmul : (r / y x) * y x < (n : ℝ) * y x :=
        mul_lt_mul_of_pos_right hn hxpos
      simpa [div_eq_mul_inv, mul_assoc, ne_of_gt hxpos] using hmul
    have hscaled : ((n : ℝ) • x) ∈ K :=
      (isCone_iff_smul_mem.mp hK) (by positivity) hxK
    have heval : y ((n : ℝ) • x) = (n : ℝ) * y x := by
      simpa only [smul_eq_mul] using y.map_smul (n : ℝ) x
    have hsupp : (((n : ℝ) * y x : ℝ) : EReal) ≤ SupportFunction.support_function K y := by
      rw [← heval]
      exact SupportFunction.le_support_function_of_mem hscaled y
    exact lt_of_lt_of_le (by exact_mod_cast hlarge) hsupp

/-- On the polar cone, the support function of a cone containing zero is zero. -/
@[simp] theorem support_function_of_mem_polar_cone
    (K : Set E) (hK : IsCone K) (h0 : (0 : E) ∈ K) {y : Module.Dual ℝ E}
    (hy : y ∈ polar_cone K) :
    SupportFunction.support_function K y = 0 := by
  rw [support_function_eq_indicatorFunction_polarCone K hK h0]
  simpa using extendedIndicator_of_mem hy

/-- Outside the polar cone, the support function of a cone containing zero is top. -/
@[simp] theorem support_function_of_not_mem_polar_cone
    (K : Set E) (hK : IsCone K) (h0 : (0 : E) ∈ K) {y : Module.Dual ℝ E}
    (hy : y ∉ polar_cone K) :
    SupportFunction.support_function K y = ⊤ := by
  rw [support_function_eq_indicatorFunction_polarCone K hK h0]
  simpa using extendedIndicator_of_not_mem hy

namespace PointedCone

/-- For a bundled pointed cone, the support function is the indicator of its polar cone. -/
theorem support_function_eq_indicatorFunction_polarCone (K : PointedCone ℝ E) :
    SupportFunction.support_function (K : Set E) = δ_(K.polarCone) :=
  _root_.support_function_eq_indicatorFunction_polarCone (K : Set E) K.isCone K.zero_mem

/-- The support function of a bundled pointed cone vanishes on its polar cone. -/
@[simp] theorem support_function_of_mem_polar_cone
    (K : PointedCone ℝ E) {y : Module.Dual ℝ E} (hy : y ∈ K.polarCone) :
    SupportFunction.support_function (K : Set E) y = 0 :=
  _root_.support_function_of_mem_polar_cone (K : Set E) K.isCone K.zero_mem hy

/-- The support function of a bundled pointed cone is top outside its polar cone. -/
@[simp] theorem support_function_of_not_mem_polar_cone
    (K : PointedCone ℝ E) {y : Module.Dual ℝ E} (hy : y ∉ K.polarCone) :
    SupportFunction.support_function (K : Set E) y = ⊤ :=
  _root_.support_function_of_not_mem_polar_cone (K : Set E) K.isCone K.zero_mem hy

end PointedCone


namespace SupportFunction

open scoped Pointwise

variable {E : Type u} [AddCommGroup E] [Module ℝ E]


/-- The support function is the indexed supremum of dual evaluations over a set. -/
lemma support_function_eq_iSup_subtype (C : Set E) (y : Module.Dual ℝ E) :
    support_function C y = ⨆ x : C, ((y (x : E) : ℝ) : EReal) := by
  rw [support_function_apply, sSup_image']


/-- A positive real scalar commutes with an indexed supremum in extended reals. -/
lemma coe_pos_mul_iSup {ι : Sort*} (f : ι → EReal) {α : ℝ} (hα : 0 < α) :
    (α : EReal) * (⨆ i, f i) = ⨆ i, (α : EReal) * f i := by
  let g : EReal → EReal := fun z ↦ (α : EReal) * z
  have hα0 : (α : EReal) ≠ 0 := by
    simp [EReal.coe_eq_zero, hα.ne']
  have hα_nonneg : 0 ≤ (α : EReal) := by
    exact_mod_cast hα.le
  have hg_cont : ContinuousAt g (⨆ i, f i) := by
    have hmul_cont :
        ContinuousAt (fun p : EReal × EReal ↦ p.1 * p.2) ((α : EReal), ⨆ i, f i) := by
      exact EReal.continuousAt_mul (.inl hα0) (.inl hα0) (.inl (EReal.coe_ne_bot α))
        (.inl (EReal.coe_ne_top α))
    have hpair :
        ContinuousAt (fun z : EReal ↦ ((α : EReal), z)) (⨆ i, f i) := by
      fun_prop
    simpa [g] using! hmul_cont.comp hpair
  have hg_mono : Monotone g := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left hab hα_nonneg
  have hgbot : g ⊥ = ⊥ := by
    simpa [g] using EReal.coe_mul_bot_of_pos (x := α) hα
  simpa [g] using Monotone.map_iSup_of_continuousAt (g := f) hg_cont hg_mono hgbot


/-- Adding a finite left constant commutes with an indexed supremum in extended reals. -/
lemma ereal_const_add_iSup {ι : Sort*} {c : EReal} (hc_top : c ≠ ⊤) (hc_bot : c ≠ ⊥)
    (f : ι → EReal) :
    c + (⨆ i, f i) = ⨆ i, c + f i := by
  let g : EReal → EReal := fun z ↦ c + z
  have hg_cont : ContinuousAt g (⨆ i, f i) := by
    have hadd_cont :
        ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (c, ⨆ i, f i) := by
      exact EReal.continuousAt_add (.inl hc_top) (.inl hc_bot)
    have hpair : ContinuousAt (fun z : EReal ↦ (c, z)) (⨆ i, f i) := by
      fun_prop
    simpa [g] using! hadd_cont.comp hpair
  have hg_mono : Monotone g := by
    intro a b hab
    simpa [g] using add_le_add_right hab c
  have hgbot : g ⊥ = ⊥ := by
    simp [g]
  simpa [g] using Monotone.map_iSup_of_continuousAt (g := f) hg_cont hg_mono hgbot


/-- Adding a non-bottom right constant commutes with an indexed supremum above bottom. -/
lemma ereal_iSup_add_const {ι : Sort*} (f : ι → EReal) {c : EReal}
    (hSup_bot : (⨆ i, f i) ≠ ⊥) (hc_bot : c ≠ ⊥) :
    (⨆ i, f i) + c = ⨆ i, f i + c := by
  let g : EReal → EReal := fun z ↦ z + c
  have hg_cont : ContinuousAt g (⨆ i, f i) := by
    have hadd_cont :
        ContinuousAt (fun p : EReal × EReal ↦ p.2 + p.1) (c, ⨆ i, f i) := by
      simpa [add_comm] using
        (EReal.continuousAt_add (.inr hSup_bot) (.inl hc_bot) :
          ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (c, ⨆ i, f i))
    have hpair : ContinuousAt (fun z : EReal ↦ (c, z)) (⨆ i, f i) := by
      fun_prop
    simpa [g] using! hadd_cont.comp hpair
  have hg_mono : Monotone g := by
    intro a b hab
    simpa [g] using add_le_add_left hab c
  have hgbot : g ⊥ = ⊥ := by
    simp [g]
  simpa [g] using Monotone.map_iSup_of_continuousAt (g := f) hg_cont hg_mono hgbot


/-- Scaling a set is equivalent to scaling the dual argument of its support function. -/
lemma support_function_smul_set_eq_support_function_smul_dual
    (C : Set E) (y : Module.Dual ℝ E) (α : ℝ) :
    support_function (α • C) y = support_function C (α • y) := by
  rw [support_function_apply, support_function_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨w, hw, rfl⟩
    exact ⟨w, hw, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨α • w, ⟨w, hw, rfl⟩, by simp⟩

/-- The support function is positively homogeneous on the dual for nonnegative scalars. -/
theorem support_function_nonneg_smul_dual
    (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) {α : ℝ} (hα : 0 ≤ α) :
    (support_function C) (α • y) = (α : EReal) * (support_function C) y := by
  rw [support_function_eq_iSup_subtype, support_function_eq_iSup_subtype]
  by_cases hα0 : α = 0
  · -- The zero scalar collapses both sides to `0`.
    subst hα0
    -- Local instance justification (proof-local temporary data): the zero-scalar simp proof needs a subtype inhabitant.
    letI : Nonempty C := hC.to_subtype
    simp
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    calc
      ⨆ x : C, ((((α • y) (x : E) : ℝ)) : EReal)
          = ⨆ x : C, (((α * y (x : E) : ℝ)) : EReal) := by
              simp
      _ = ⨆ x : C, ((α : EReal) * ((y (x : E) : ℝ) : EReal)) := by
            simp [EReal.coe_mul]
      _ = (α : EReal) * ⨆ x : C, ((y (x : E) : ℝ) : EReal) := by
            symm
            exact coe_pos_mul_iSup (f := fun x : C ↦ ((y (x : E) : ℝ) : EReal)) hα_pos

/-- The support function is subadditive on dual vectors. -/
theorem support_function_add_le
    (C : Set E) (y₁ y₂ : Module.Dual ℝ E) :
    (support_function C) (y₁ + y₂) ≤ (support_function C) y₁ + (support_function C) y₂ := by
  rw [support_function_eq_iSup_subtype, support_function_eq_iSup_subtype,
    support_function_eq_iSup_subtype]
  simpa [Pi.add_apply] using
    (EReal.iSup_add_le_add_iSup
      (u := fun x : C ↦ ((y₁ (x : E) : ℝ) : EReal))
      (v := fun x : C ↦ ((y₂ (x : E) : ℝ) : EReal)))

/-- Scaling a set by a nonnegative scalar scales its support function. -/
theorem support_function_smul_set
    (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) {α : ℝ} (hα : 0 ≤ α) :
    (support_function (α • C)) y = (α : EReal) * (support_function C) y := by
  rw [support_function_smul_set_eq_support_function_smul_dual]
  exact support_function_nonneg_smul_dual C hC y hα


/-- Function-level form of support-function scaling under nonnegative set dilation. -/
theorem support_function_smul_set_eq_smul
    (C : Set E) (hC : C.Nonempty) {α : ℝ} (hα : 0 ≤ α) :
    support_function (α • C) = (α : EReal) • support_function C := by
  ext y
  simpa [Pi.smul_apply, smul_eq_mul] using support_function_smul_set C hC y hα

/-- The support function of a Minkowski sum is the sum of support functions. -/
theorem support_function_minkowski_sum
    (A B : Set E) (y : Module.Dual ℝ E) :
    (support_function (A + B)) y = (support_function A) y + (support_function B) y := by
  refine le_antisymm ?_ ?_
  · -- Every point in the Minkowski sum splits as `a + b`, giving the upper bound pointwise.
    rw [support_function_apply]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    calc
      ((y (a + b) : ℝ) : EReal)
          = ((y a : ℝ) : EReal) + ((y b : ℝ) : EReal) := by simp
      _ ≤ (support_function A) y + (support_function B) y := by
        exact add_le_add (le_support_function_of_mem ha y) (le_support_function_of_mem hb y)
  · by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · have hσA_bot : (support_function A) y ≠ ⊥ := support_function_ne_bot A hA y
        have hσB_bot : (support_function B) y ≠ ⊥ := support_function_ne_bot B hB y
        have hBstep :
            ∀ a : A, ((y (a : E) : ℝ) : EReal) + (support_function B) y ≤ (support_function (A + B)) y := by
          intro a
          rw [support_function_eq_iSup_subtype]
          calc
            ((y (a : E) : ℝ) : EReal) + (⨆ b : B, ((y (b : E) : ℝ) : EReal))
                = ⨆ b : B, ((y (a : E) : ℝ) : EReal) + ((y (b : E) : ℝ) : EReal) := by
                    exact ereal_const_add_iSup (hc_top := EReal.coe_ne_top _)
                      (hc_bot := EReal.coe_ne_bot _)
                      (fun b : B ↦ ((y (b : E) : ℝ) : EReal))
            _ = ⨆ b : B, ((y ((a : E) + (b : E)) : ℝ) : EReal) := by
                  congr with b
                  simp
            _ ≤ (support_function (A + B)) y := by
                  refine iSup_le ?_
                  intro b
                  exact le_support_function_of_mem
                    (Set.mem_add.mpr ⟨(a : E), a.2, (b : E), b.2, rfl⟩) y
        rw [support_function_eq_iSup_subtype]
        calc
          (⨆ a : A, ((y (a : E) : ℝ) : EReal)) + (support_function B) y
              = ⨆ a : A, ((y (a : E) : ℝ) : EReal) + (support_function B) y := by
                  exact ereal_iSup_add_const
                    (f := fun a : A ↦ ((y (a : E) : ℝ) : EReal))
                    (hSup_bot := by
                      simpa [support_function_eq_iSup_subtype] using hσA_bot)
                    (hc_bot := hσB_bot)
          _ ≤ (support_function (A + B)) y := by
                refine iSup_le ?_
                intro a
                exact hBstep a
      · -- If `B` is empty, both sides collapse to `⊥`.
        have hB_empty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
        simp [hB_empty]
    · -- If `A` is empty, both sides collapse to `⊥`.
      have hA_empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
      simp [hA_empty]


/-- Function-level form of support-function Minkowski additivity. -/
theorem support_function_minkowski_sum_eq_add (A B : Set E) :
    support_function (A + B) = support_function A + support_function B := by
  ext y
  simpa using support_function_minkowski_sum A B y


end SupportFunction

end


