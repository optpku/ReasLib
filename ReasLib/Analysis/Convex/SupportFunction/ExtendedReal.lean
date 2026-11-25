module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IsLUB
import ReasLib.Data.EReal.Supremum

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

end Primal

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

/-- The primal support value at `x` is unchanged when `A` is replaced by its closure. -/
@[simp]
theorem support_function_closure_apply (A : Set E) (x : E) :
    support_function_primal (closure A) x = support_function_primal A x :=
  congrFun (support_function_eq_support_function_closure A).symm x

end Closure

end SupportFunction

end
