/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Data.EReal.RealBounds
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Bornology.Constructions
import ReasLib.Analysis.Normed.Lp.Dual
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Normed.Group.Bounded
import ReasLib.Data.EReal.Supremum
import Mathlib.Basic.Real.Pointwise
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Topology.Instances.Matrix
public import ReasLib.Analysis.AffineSpace.Hyperplane
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.PolarCone.Coordinate
import Mathlib.Analysis.Convex.Cone.Closure
import ReasLib.Analysis.Convex.InnerPolarCone

/-!
# Support functions on real coordinate spaces

The support in direction `p` is the supremum of the dot products with `p`.
The extended-real form records unbounded directions and agrees with the real
form on nonempty sets with bounded dot-product images. Its upper bounds
describe containing half-spaces, and its unit sublevel is the polar set.

The module relates support to boundedness and closure and gives formulas for
Minkowski addition, translations, and reflection. The support function of a
nonempty convex cone is the indicator of its negative polar cone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 13, Section 15, and Section 20.
-/

open scoped Pointwise

@[expose] public section

/-- The real support in direction `x` is the supremum of the image of the pairing `dotProduct x`. -/
lemma supportFunction_eq_sSup_image_dotProduct {ι : Type*} [Fintype ι] (C : Set (ι → Real))
    (x : ι → Real) :
    supportFunction C x = sSup (Set.image (fun y : ι → Real => dotProduct x y) C) := by
  classical
  have hset :
      {r : ℝ | ∃ y ∈ C, r = dotProduct x y} =
        Set.image (fun y : ι → Real => dotProduct x y) C := by
    ext r
    constructor
    · rintro ⟨y, hyC, rfl⟩
      exact ⟨y, hyC, rfl⟩
    · rintro ⟨y, hyC, rfl⟩
      exact ⟨y, hyC, rfl⟩
  simp [supportFunction, hset]

/-- The real support is the supremum of the dot products with the direction on the right. -/
theorem supportFunction_eq_sSup_image_dotProduct_right {ι : Type*} [Fintype ι]
    (C : Set (ι → ℝ)) (xStar : ι → ℝ) :
    supportFunction C xStar = sSup ((fun x => dotProduct x xStar) '' C) := by
  rw [supportFunction_eq_sSup_image_dotProduct]
  congr 1
  exact Set.image_congr' (fun x => dotProduct_comm xStar x)

/-- The infimum of the dot products equals the negative of the real support in the opposite direction. -/
theorem sInf_dotProduct_eq_neg_supportFunction {n : ℕ} (C : Set (Fin n → ℝ))
    (xStar : Fin n → ℝ) :
    sInf ((fun x => dotProduct x xStar) '' C) = -supportFunction C (-xStar) := by
  let S := (fun x => dotProduct x xStar) '' C
  have himage : (fun x => dotProduct x (-xStar)) '' C = (-1 : ℝ) • S := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_smul_set.2 ⟨dotProduct x xStar, ⟨x, hx, rfl⟩, by simp [dotProduct_neg]⟩
    · intro hr
      obtain ⟨_, ⟨x, hx, rfl⟩, heq⟩ := Set.mem_smul_set.1 hr
      exact ⟨x, hx, by simpa [dotProduct_neg] using heq⟩
  rw [supportFunction_eq_sSup_image_dotProduct_right, himage]
  change sInf S = -sSup ((-1 : ℝ) • S)
  rw [Real.sSup_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), neg_one_smul, neg_neg]

/-- A nonempty set with bounded dot products in a given direction is contained in a closed
halfspace in that direction exactly when the threshold bounds its real support. -/
theorem subset_halfspace_iff_supportFunction_le {n : ℕ} (C : Set (Fin n → ℝ))
    (xStar : Fin n → ℝ) (β : ℝ) (hCne : C.Nonempty)
    (hbdd : BddAbove ((fun x => dotProduct x xStar) '' C)) :
    C ⊆ {x | dotProduct x xStar ≤ β} ↔ supportFunction C xStar ≤ β := by
  rw [supportFunction_eq_sSup_image_dotProduct_right]
  exact (Set.image_subset_iff (t := Set.Iic β)).symm.trans
    (csSup_le_iff hbdd (hCne.image _)).symm

/-- The support function is unchanged by taking the (topological) closure of the set. -/
lemma supportFunction_eq_closure {n : Nat} (C : Set (Fin n → Real)) (xStar : Fin n → Real) :
    supportFunction C xStar = supportFunction (closure C) xStar := by
  classical
  by_cases hCempty : C = ∅
  · simp [supportFunction_eq_sSup_image_dotProduct_right, hCempty]
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.2 hCempty
  set f : (Fin n → Real) → ℝ := fun x => dotProduct x xStar
  set S : Set ℝ := Set.image f C
  set T : Set ℝ := Set.image f (closure C)
  have hSne : S.Nonempty := by
    simpa [S] using hCne.image f
  have hSsub : S ⊆ T := by
    intro r hr
    rcases hr with ⟨x, hxC, rfl⟩
    exact ⟨x, subset_closure hxC, rfl⟩
  by_cases hSbdd : BddAbove S
  · set β : ℝ := sSup S
    have hsubset : C ⊆ {x : Fin n → Real | f x ≤ β} := by
      intro x hxC
      have hxS : f x ∈ S := ⟨x, hxC, rfl⟩
      exact le_csSup hSbdd hxS
    have hcont : Continuous f := by
      simpa [f] using (Continuous.dotProduct (continuous_id) continuous_const)
    have hclosed : IsClosed ({x : Fin n → Real | f x ≤ β} : Set (Fin n → Real)) := by
      simpa [Set.preimage, Set.Iic] using (isClosed_Iic.preimage hcont)
    have hclsubset : closure C ⊆ {x : Fin n → Real | f x ≤ β} := by
      exact (IsClosed.closure_subset_iff hclosed).2 hsubset
    have hpoint : ∀ r ∈ T, r ≤ β := by
      intro r hr
      rcases hr with ⟨x, hxcl, rfl⟩
      exact hclsubset hxcl
    have hTne : T.Nonempty := by
      simpa [T] using (hCne.closure.image f)
    have hTbdd : BddAbove T := ⟨β, hpoint⟩
    have hle₁ : sSup S ≤ sSup T :=
      csSup_le_csSup hTbdd hSne hSsub
    have hle₂ : sSup T ≤ sSup S := by
      have : sSup T ≤ β := csSup_le hTne hpoint
      simpa [β] using this
    have hsSup : sSup S = sSup T := le_antisymm hle₁ hle₂
    simpa [supportFunction_eq_sSup_image_dotProduct_right, S, T, f] using hsSup
  · have hTbdd : ¬ BddAbove T := by
      intro hTbdd
      exact hSbdd (hTbdd.mono hSsub)
    simp [supportFunction_eq_sSup_image_dotProduct_right, S, T, f,
      Real.sSup_of_not_bddAbove hSbdd, Real.sSup_of_not_bddAbove hTbdd]

/-- If the dot-product image is bounded above, any member of `C` satisfies the supporting inequality. -/
lemma dotProduct_le_supportFunction {n : Nat} {C : Set (Fin n → Real)}
    {xStar y : Fin n → Real}
    (hbdd : BddAbove (Set.image (fun x : Fin n → Real => dotProduct x xStar) C)) (hy : y ∈ C) :
    dotProduct y xStar ≤ supportFunction C xStar := by
  classical
  have hyimg :
      dotProduct y xStar ∈ Set.image (fun x : Fin n → Real => dotProduct x xStar) C :=
    ⟨y, hy, rfl⟩
  simpa [supportFunction_eq_sSup_image_dotProduct_right] using (le_csSup hbdd hyimg)

/-- A bound on the dot-product image at `-xStar` gives a lower bound on the dot-product image at `xStar`. -/
lemma bddBelow_dotProduct_image_of_bddAbove_neg {n : Nat}
    (C : Set (Fin n → Real)) (xStar : Fin n → Real)
    (hbdd : BddAbove (Set.image (fun x : Fin n → Real => dotProduct x (-xStar)) C)) :
    BddBelow (Set.image (fun x : Fin n → Real => dotProduct x xStar) C) := by
  rcases hbdd with ⟨β, hβ⟩
  refine ⟨-β, ?_⟩
  rintro r ⟨y, hyC, rfl⟩
  have h : dotProduct y (-xStar) ≤ β :=
    hβ ⟨y, hyC, rfl⟩
  have h' : -(dotProduct y xStar) ≤ β := by
    simpa [dotProduct_neg] using h
  simpa using (neg_le_neg h')

/-- For a point `x ∈ C`, being a maximizer of `dotProduct · xStar` is equivalent to equality with `supportFunction`. -/
lemma isMaxOn_dotProduct_iff_eq_supportFunction {n : Nat} {C : Set (Fin n → Real)}
    (xStar x : Fin n → Real) (hxC : x ∈ C)
    (hbdd : BddAbove (Set.image (fun y : Fin n → Real => dotProduct y xStar) C)) :
    IsMaxOn (fun y : Fin n → Real => dotProduct y xStar) C x ↔
      dotProduct x xStar = supportFunction C xStar := by
  classical
  constructor
  · intro hxmax
    have hle : ∀ y ∈ C, dotProduct y xStar ≤ dotProduct x xStar := hxmax
    have hsSup_le :
        sSup (Set.image (fun y : Fin n → Real => dotProduct y xStar) C) ≤ dotProduct x xStar := by
      refine csSup_le ((show C.Nonempty from ⟨x, hxC⟩).image (fun y : Fin n → Real => dotProduct y xStar)) ?_
      intro r hr
      rcases hr with ⟨y, hyC, rfl⟩
      exact hle y hyC
    have hximg :
        dotProduct x xStar ∈ Set.image (fun y : Fin n → Real => dotProduct y xStar) C :=
      ⟨x, hxC, rfl⟩
    have hxle_sup :
        dotProduct x xStar ≤ sSup (Set.image (fun y : Fin n → Real => dotProduct y xStar) C) :=
      le_csSup hbdd hximg
    have hsSup_eq :
        sSup (Set.image (fun y : Fin n → Real => dotProduct y xStar) C) = dotProduct x xStar :=
      le_antisymm hsSup_le hxle_sup
    simp [supportFunction_eq_sSup_image_dotProduct_right, hsSup_eq]
  · intro hxEq y hyC
    have hyLe : dotProduct y xStar ≤ supportFunction C xStar :=
      dotProduct_le_supportFunction (C := C) (xStar := xStar) (y := y) hbdd hyC
    simpa [hxEq] using hyLe

/-- If the dot-product image of `C` is bounded above, then so is the dot-product image of `closure C`. -/
lemma bddAbove_dotProduct_image_closure {n : Nat} (C : Set (Fin n → Real))
    (xStar : Fin n → Real)
    (hbdd : BddAbove (Set.image (fun x : Fin n → Real => dotProduct x xStar) C)) :
    BddAbove (Set.image (fun x : Fin n → Real => dotProduct x xStar) (closure C)) := by
  classical
  rcases hbdd with ⟨β, hβ⟩
  have hsubset : C ⊆ {y : Fin n → Real | dotProduct y xStar ≤ β} :=
    fun x hx => hβ ⟨x, hx, rfl⟩
  have hclosed : IsClosed ({y : Fin n → Real | dotProduct y xStar ≤ β} : Set (Fin n → Real)) := by
    exact isClosed_Iic.preimage (continuous_id.dotProduct continuous_const)
  have hclsubset : closure C ⊆ {y : Fin n → Real | dotProduct y xStar ≤ β} :=
    (IsClosed.closure_subset_iff hclosed).2 hsubset
  refine ⟨β, ?_⟩
  rintro r ⟨y, hycl, rfl⟩
  exact hclsubset hycl

/-- Monotonicity of `supportFunction` under set inclusion (assuming nonempty domain and bounded range). -/
lemma supportFunction_mono_of_bddAbove {n : Nat} {C₁ C₂ : Set (Fin n → Real)} (xStar : Fin n → Real)
    (hsub : C₁ ⊆ C₂) (hC₁ne : C₁.Nonempty)
    (hC₂bd : BddAbove (Set.image (fun x : Fin n → Real => dotProduct x xStar) C₂)) :
    supportFunction C₁ xStar ≤ supportFunction C₂ xStar := by
  classical
  set S : Set ℝ := Set.image (fun x : Fin n → Real => dotProduct x xStar) C₁
  set T : Set ℝ := Set.image (fun x : Fin n → Real => dotProduct x xStar) C₂
  have hSne : S.Nonempty := by
    simpa [S] using hC₁ne.image (fun x : Fin n → Real => dotProduct x xStar)
  have hSsub : S ⊆ T := by
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, rfl⟩
  have hsup : sSup S ≤ sSup T := csSup_le_csSup (by simpa [T] using hC₂bd) hSne hSsub
  simpa [supportFunction_eq_sSup_image_dotProduct_right, S, T] using hsup

/-- Real support is additive under Minkowski addition of nonempty sets whose dot products
are bounded above in the tested direction. -/
theorem supportFunction_add_of_bddAbove {n : ℕ} (C₁ C₂ : Set (Fin n → ℝ))
    (xStar : Fin n → ℝ) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hbdd₁ : BddAbove ((fun x => dotProduct x xStar) '' C₁))
    (hbdd₂ : BddAbove ((fun x => dotProduct x xStar) '' C₂)) :
    supportFunction (C₁ + C₂) xStar = supportFunction C₁ xStar + supportFunction C₂ xStar := by
  let f : (Fin n → ℝ) →+ ℝ :=
    { toFun := fun x => dotProduct x xStar
      map_zero' := by simp
      map_add' := fun x y => add_dotProduct x y xStar }
  simp only [supportFunction_eq_sSup_image_dotProduct_right]
  change sSup (f '' (C₁ + C₂)) = sSup (f '' C₁) + sSup (f '' C₂)
  rw [Set.image_add]
  exact csSup_add (hs₀ := hC₁ne.image f) (hs₁ := hbdd₁)
    (ht₀ := hC₂ne.image f) (ht₁ := hbdd₂)

namespace SupportFunction

variable {n : ℕ}

/-- Extended-real support on a real coordinate space, evaluated on the dual functional
with coefficients given by the direction. -/
noncomputable def coordinate (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) : EReal :=
  support_function C (dotProductEquiv ℝ (Fin n) p)

/-- Coordinate support is the extended-real supremum of the dot products over the set. -/
theorem coordinate_apply (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    coordinate C p = sSup ((fun x => ((dotProduct x p : ℝ) : EReal)) '' C) := by
  rw [coordinate, support_function_apply]
  congr 1
  exact Set.image_congr' (fun x => congrArg (fun r : ℝ => (r : EReal)) (dotProduct_comm p x))

/-- On a nonempty set with bounded dot products in direction `p`, extended-real support
agrees with the coercion of real support. -/
theorem coordinate_eq_coe_supportFunction (C : Set (Fin n → ℝ)) (p : Fin n → ℝ)
    (hne : C.Nonempty) (hbdd : BddAbove ((fun x => dotProduct x p) '' C)) :
    coordinate C p = (supportFunction C p : EReal) := by
  rw [coordinate_apply, supportFunction_eq_sSup_image_dotProduct_right, ← Set.image_image]
  exact EReal.sSup_coe_image_eq_sSup_real _ (hne.image _) hbdd

/-- At a finite threshold, a support bound is equivalent to containing the set in the
corresponding closed halfspace. -/
theorem coordinate_le_coe_iff (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) (β : ℝ) :
    coordinate C p ≤ (β : EReal) ↔ ∀ x ∈ C, dotProduct x p ≤ β := by
  rw [coordinate_apply]
  constructor
  · intro h x hx
    have hmem : ((dotProduct x p : ℝ) : EReal) ∈
        (fun y => ((dotProduct y p : ℝ) : EReal)) '' C := ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.1 ((le_sSup hmem).trans h)
  · intro h
    apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (h x hx)

/-- The unit sublevel set of coordinate support consists of the directions whose
dot product with every point of the set is at most one. -/
theorem coordinate_sublevel_one_eq_polarSet {C : Set (Fin n → ℝ)} :
    {p | coordinate C p ≤ (1 : EReal)} = {p | ∀ x ∈ C, dotProduct x p ≤ 1} := by
  ext p
  simpa only [Set.mem_ofPred_eq, EReal.coe_one] using coordinate_le_coe_iff C p 1

/-- Coordinate support is below positive infinity exactly when the directional dot
products have a real upper bound. -/
theorem coordinate_lt_top_iff (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    coordinate C p < ⊤ ↔ ∃ β : ℝ, ∀ x ∈ C, dotProduct x p ≤ β := by
  constructor
  · intro h
    obtain ⟨β, hβ, _⟩ := EReal.exists_between_coe_real h
    exact ⟨β, (coordinate_le_coe_iff C p β).1 hβ.le⟩
  · rintro ⟨β, hβ⟩
    exact ((coordinate_le_coe_iff C p β).2 hβ).trans_lt (EReal.coe_lt_top β)

/-- The coordinate support of the whole space is positive infinity in every nonzero direction. -/
theorem coordinate_univ_eq_top_of_ne_zero {y : Fin n → ℝ} (hy : y ≠ 0) :
    coordinate Set.univ y = ⊤ := by
  by_contra h
  obtain ⟨β, hβ⟩ := (coordinate_lt_top_iff Set.univ y).1 (lt_top_iff_ne_top.2 h)
  have hyy : 0 < dotProduct y y := by
    apply lt_of_le_of_ne
    · simpa [dotProduct] using
        (Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_self_nonneg (y i)))
    · exact Ne.symm (fun heq => hy ((dotProduct_self_eq_zero (v := y)).1 heq))
  obtain ⟨m, hm⟩ := exists_nat_gt (β / dotProduct y y)
  have hle := hβ ((m : ℝ) • y) (Set.mem_univ _)
  rw [smul_dotProduct] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hyy).1 hm)

/-- The coordinate support of a nonempty set never equals negative infinity. -/
theorem coordinate_ne_bot_of_nonempty {C : Set (Fin n → ℝ)} (hC : C.Nonempty)
    (p : Fin n → ℝ) : coordinate C p ≠ ⊥ :=
  support_function_ne_bot C hC (dotProductEquiv ℝ (Fin n) p)

/-- Finite coordinate support of a nonempty set is the coercion of its real value. -/
theorem coordinate_coe_toReal {C : Set (Fin n → ℝ)} (hC : C.Nonempty) {y : Fin n → ℝ}
    (hy : coordinate C y ≠ ⊤) :
    ((coordinate C y).toReal : EReal) = coordinate C y :=
  EReal.coe_toReal hy (coordinate_ne_bot_of_nonempty hC y)

/-- The coordinate support of a bounded set never equals positive infinity. -/
theorem coordinate_ne_top_of_isBounded {C : Set (Fin n → ℝ)} (hC : Bornology.IsBounded C)
    (p : Fin n → ℝ) : coordinate C p ≠ ⊤ := by
  obtain ⟨R, _, hR⟩ := hC.exists_pos_norm_le
  apply ne_of_lt
  refine (coordinate_lt_top_iff C p).2 ⟨R * (Finset.univ.sum fun i : Fin n => |p i|), ?_⟩
  intro x hx
  exact (dotProduct_le_norm_mul_sum_abs x p).trans
    (mul_le_mul_of_nonneg_right (hR x hx) (Finset.sum_nonneg fun i _ => abs_nonneg (p i)))

/-- If the coordinate support of a set is finite in every direction, then the set is bounded. -/
theorem isBounded_of_coordinate_finite {C : Set (Fin n → ℝ)}
    (hfinite : ∀ p, coordinate C p ≠ ⊤ ∧ coordinate C p ≠ ⊥) : Bornology.IsBounded C := by
  apply Bornology.forall_isBounded_image_eval_iff.1
  intro i
  obtain ⟨U, hU⟩ := (coordinate_lt_top_iff C (Pi.single i 1)).1
    (lt_top_iff_ne_top.2 (hfinite (Pi.single i 1)).1)
  obtain ⟨V, hV⟩ := (coordinate_lt_top_iff C (Pi.single i (-1))).1
    (lt_top_iff_ne_top.2 (hfinite (Pi.single i (-1))).1)
  refine isBounded_iff_forall_norm_le.2 ⟨max |U| |V|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxU : x i ≤ U := by
    simpa only [dotProduct_single, mul_one] using hU x hx
  have hxV : -x i ≤ V := by
    simpa only [dotProduct_single, mul_neg, mul_one] using hV x hx
  rw [Real.norm_eq_abs]
  exact abs_le.2
    ⟨neg_le.mp (hxV.trans ((le_abs_self V).trans (le_max_right _ _))),
      hxU.trans ((le_abs_self U).trans (le_max_left _ _))⟩

/-- The directional pairing of a member is bounded above by the coordinate support. -/
theorem coe_dotProduct_le_coordinate {C : Set (Fin n → ℝ)} {x p : Fin n → ℝ} (hx : x ∈ C) :
    ((dotProduct x p : ℝ) : EReal) ≤ coordinate C p := by
  rw [coordinate_apply]
  exact le_sSup ⟨x, hx, rfl⟩

/-- The coordinate support of a nonempty set at the zero direction is zero. -/
theorem coordinate_zero_of_nonempty {C : Set (Fin n → ℝ)} (hCne : C.Nonempty) :
    coordinate C 0 = (0 : EReal) := by
  rw [coordinate_apply]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    simp
  · obtain ⟨x, hx⟩ := hCne
    exact le_sSup ⟨x, hx, by simp⟩

/-- If the dot product with `b` is constant at `β` on a nonempty set, its
coordinate support in direction `b` is `β`. -/
theorem coordinate_eq_of_subset_level {C : Set (Fin n → ℝ)} (hCne : C.Nonempty)
    {b : Fin n → ℝ} {β : ℝ}
    (hCsubset : C ⊆ {x : Fin n → ℝ | dotProduct x b = β}) :
    coordinate C b = (β : EReal) := by
  refine le_antisymm ((coordinate_le_coe_iff C b β).2 fun x hx => le_of_eq (hCsubset hx)) ?_
  obtain ⟨x, hx⟩ := hCne
  have hlevel : dotProduct x b = β := hCsubset hx
  simpa only [hlevel] using (coe_dotProduct_le_coordinate (p := b) hx)

/-- Coordinate support is nonnegative in every direction if the nonnegative
dilates of the nonempty set cover the coordinate space. -/
theorem coordinate_nonneg_of_nonneg_smul_cover {C : Set (Fin n → ℝ)} (hCne : C.Nonempty)
    (hCabs : ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ C, x = r • y) :
    ∀ p : Fin n → ℝ, 0 ≤ coordinate C p := by
  intro p
  by_cases hp : p = 0
  · obtain ⟨y, hy⟩ := hCne
    simpa [hp] using (coe_dotProduct_le_coordinate (p := p) hy)
  · obtain ⟨r, hr, y, hy, hpy⟩ := hCabs p
    have hrne : r ≠ 0 := by
      intro h
      exact hp (by simpa [h] using hpy)
    have hy' : r⁻¹ • p = y := by
      simpa [smul_smul, hrne] using congrArg (fun z => r⁻¹ • z) hpy
    have hdot : 0 ≤ dotProduct y p := by
      rw [← hy', dotProduct_comm, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hr) (dotProduct_self_nonneg (v := p))
    have hnonneg : (0 : EReal) ≤ ((dotProduct y p : ℝ) : EReal) := by
      exact_mod_cast hdot
    exact hnonneg.trans (coe_dotProduct_le_coordinate hy)

/-- Extended-real coordinate support is monotone under inclusion of sets. -/
theorem coordinate_mono {C D : Set (Fin n → ℝ)} (h : C ⊆ D) (p : Fin n → ℝ) :
    coordinate C p ≤ coordinate D p := by
  rw [coordinate_apply, coordinate_apply]
  exact sSup_le_sSup (Set.image_mono h)

/-- A set and its closure have equal extended-real coordinate support in every direction. -/
theorem coordinate_closure (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    coordinate (closure C) p = coordinate C p := by
  apply EReal.eq_of_forall_le_coe_iff
  intro β
  rw [coordinate_le_coe_iff, coordinate_le_coe_iff]
  exact IsClosed.closure_subset_iff
    (isClosed_Iic.preimage (continuous_id.dotProduct continuous_const))

/-- The coordinate support of a nonempty convex cone is zero on its negative polar
and positive infinity outside it. -/
theorem coordinate_convexCone_eq_polarIndicator
    (K : ConvexCone ℝ (Fin n → ℝ)) (hKne : (K : Set (Fin n → ℝ)).Nonempty) :
    coordinate (K : Set (Fin n → ℝ)) =
      extendedIndicator (PointedCone.dual (-dotProductBilin ℝ ℝ)
        (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  funext p
  by_cases hp : p ∈ PointedCone.dual (-dotProductBilin ℝ ℝ) (K : Set (Fin n → ℝ))
  · rw [extendedIndicator_of_mem hp]
    apply le_antisymm
    · simpa only [EReal.coe_zero] using (coordinate_le_coe_iff (K : Set (Fin n → ℝ)) p 0).mpr
        (PointedCone.mem_negDotProduct_dual_iff.mp hp)
    · have hcone : Set.IsPositiveCone (closure (K : Set (Fin n → ℝ))) := by
        apply Set.isPositiveCone_iff_eq_pos_smul.mpr
        refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
        · exact Set.mem_smul.mpr ⟨1, Set.mem_Ioi.mpr zero_lt_one, x, hx, one_smul ℝ x⟩
        · obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_smul.mp hx
          exact K.closure.smul_mem ht hy
      have hz : (0 : Fin n → ℝ) ∈ closure (K : Set (Fin n → ℝ)) :=
        Set.zero_mem_of_nonempty_of_isClosed_of_isPositiveCone
          (hKne.mono subset_closure) isClosed_closure hcone
      rw [← coordinate_closure]
      simpa using (coe_dotProduct_le_coordinate (p := p) hz)
  · rw [extendedIndicator_of_not_mem hp, EReal.eq_top_iff_forall_lt]
    rw [PointedCone.mem_negDotProduct_dual_iff] at hp
    push Not at hp
    obtain ⟨x, hx, hpos⟩ := hp
    intro r
    let t : ℝ := max 1 ((r + 1) / dotProduct x p)
    have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
    have hlarge : r < t * dotProduct x p :=
      (lt_add_of_pos_right r zero_lt_one).trans_le ((div_le_iff₀ hpos).mp (le_max_right _ _))
    have htx : t • x ∈ K := K.smul_mem ht hx
    have hdot : r < dotProduct (t • x) p := by
      simpa only [smul_dotProduct, smul_eq_mul] using hlarge
    exact (show (r : EReal) < (dotProduct (t • x) p : ℝ) by exact_mod_cast hdot).trans_le
      (coe_dotProduct_le_coordinate htx)

/-- The infimum of the extended-real pairings equals the negative of the coordinate
support in the opposite direction. -/
theorem sInf_dotProduct_eq_neg_coordinate (C : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    sInf ((fun x => ((dotProduct x p : ℝ) : EReal)) '' C) = -coordinate C (-p) := by
  rw [coordinate_apply, EReal.sSup_eq_neg_sInf_image_neg, neg_neg, Set.image_image]
  congr 1
  exact Set.image_congr' (fun x => by simp [dotProduct_neg])

/-- The coordinate support of a set reflected through zero is its support in the
opposite direction. -/
theorem coordinate_neg_image (C : Set (Fin n → ℝ)) (u : Fin n → ℝ) :
    coordinate ((fun x ↦ -x) '' C) u = coordinate C (-u) := by
  rw [coordinate_apply, coordinate_apply, Set.image_image]
  simp only [neg_dotProduct, dotProduct_neg]

/-- Extended-real coordinate support is additive under Minkowski addition. -/
theorem coordinate_add (C D : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    coordinate (C + D) p = coordinate C p + coordinate D p :=
  support_function_minkowski_sum C D (dotProductEquiv ℝ (Fin n) p)

/-- The coordinate support of a bounded set is dominated by `R * ‖p‖`
in every direction `p`, for some nonnegative real `R`. -/
theorem exists_coordinate_le_mul_norm_of_isBounded (C : Set (Fin n → ℝ))
    (hbounded : Bornology.IsBounded C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : Fin n → ℝ, coordinate C p ≤ ((R * ‖p‖ : ℝ) : EReal) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbounded
  refine ⟨(n : ℝ) * max M 0, mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _), ?_⟩
  intro p
  refine (coordinate_le_coe_iff C p _).2 fun x hx => ?_
  have hpair : dotProduct x p ≤ ‖p‖ * ∑ i, ‖x i‖ := by
    rw [dotProduct_comm x p]
    simpa only [dotProduct, Real.norm_eq_abs] using
      CoordinatePairing.dot_le_norm_mul_sum_abs p x
  have hsum : (∑ i, ‖x i‖) ≤ (n : ℝ) * ‖x‖ := by
    simpa [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm x
  calc
    dotProduct x p ≤ ‖p‖ * ∑ i, ‖x i‖ := hpair
    _ ≤ ‖p‖ * ((n : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ ‖p‖ * ((n : ℝ) * max M 0) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (Nat.cast_nonneg _))
        (norm_nonneg _)
    _ = _ := mul_comm _ _

open scoped Matrix

/-- Translating a set by `a` adds the pairing with `a` to its extended-real coordinate support. -/
lemma coordinate_translate {n : ℕ} (C : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    coordinate (Set.image (fun x : Fin n → ℝ => x + a) C) =
      fun xStar => coordinate C xStar + ((dotProduct a xStar : ℝ) : EReal) := by
  have hadd : (fun x : Fin n → ℝ => x + a) '' C = C + {a} := by
    change _ = Set.image2 (· + ·) C {a}
    rw [Set.image2_singleton_right]
  funext p
  rw [hadd, coordinate_add, coordinate_apply {a} p]
  simp

/-- The coordinate unit polar is the sublevel set at one of the extended-real support function. -/
lemma coordinate_polar_eq_sublevel {n : ℕ} (C : Set (Fin n → ℝ)) :
    {xStar | ∀ x ∈ C, (dotProduct x xStar : ℝ) ≤ 1} =
      {xStar | coordinate C xStar ≤ (1 : EReal)} :=
  (coordinate_sublevel_one_eq_polarSet).symm

/-- Taking the image under a fixed dot product commutes with scalar dilation of the set. -/
private lemma image_dotProduct_smul_set {n : ℕ} (C : Set (Fin n → ℝ)) (lam : ℝ)
    (xStar : Fin n → ℝ) :
    Set.image (fun x => dotProduct x xStar) (lam • C) =
      lam • Set.image (fun x => dotProduct x xStar) C := by
  classical
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (Set.mem_smul_set).1 hx with ⟨y, hyC, rfl⟩
    refine (Set.mem_smul_set).2 ?_
    refine ⟨dotProduct y xStar, ⟨y, hyC, rfl⟩, ?_⟩
    simp [smul_dotProduct, smul_eq_mul]
  · rintro hr
    rcases (Set.mem_smul_set).1 hr with ⟨s, hs, rfl⟩
    rcases hs with ⟨y, hyC, rfl⟩
    refine ⟨lam • y, ?_, ?_⟩
    · exact (Set.mem_smul_set).2 ⟨y, hyC, rfl⟩
    · simp [smul_dotProduct, smul_eq_mul]

/-- For a nonnegative scalar, real-valued coordinate support scales with the set. -/
theorem real_coordinate_smul {n : ℕ} (C : Set (Fin n → ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    supportFunction (lam • C) = fun xStar => lam * supportFunction C xStar := by
  classical
  funext xStar
  calc
    supportFunction (lam • C) xStar =
        sSup (Set.image (fun x : Fin n → ℝ => dotProduct x xStar) (lam • C)) := by
          simp [supportFunction_eq_sSup_image_dotProduct_right]
    _ = sSup (lam • Set.image (fun x : Fin n → ℝ => dotProduct x xStar) C) := by
          simp [image_dotProduct_smul_set]
    _ =
        lam • sSup (Set.image (fun x : Fin n → ℝ => dotProduct x xStar) C) := by
          exact
            (Real.sSup_smul_of_nonneg (a := lam)
              (s := Set.image (fun x : Fin n → ℝ => dotProduct x xStar) C) hlam)
    _ = lam * supportFunction C xStar := by
          simp [smul_eq_mul, supportFunction_eq_sSup_image_dotProduct_right]

open scoped Classical in
/-- The infimum and supremum of extended-real pairings over a submodule are both zero
in orthogonal directions, and are bottom and top respectively in all other directions. -/
lemma sInf_sSup_dotProduct_submodule {n : Nat} (L : Submodule ℝ (Fin n → ℝ))
    (b : Fin n → ℝ) :
    (sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
        if b ∈ orthogonalComplement n L then (0 : EReal) else (⊥ : EReal)) ∧
      (sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
        if b ∈ orthogonalComplement n L then (0 : EReal) else (⊤ : EReal)) := by
  classical
  by_cases hb : b ∈ orthogonalComplement n L
  · have himage :
        ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          ({0} : Set EReal) := by
      ext z
      constructor
      · rintro ⟨x, hxL, rfl⟩
        have horth : b ⬝ᵥ x = 0 := hb x hxL
        have hx0 : x ⬝ᵥ b = 0 := by simpa [dotProduct_comm] using horth
        simp [hx0]
      · intro hz
        have hxL : (0 : Fin n → ℝ) ∈ L := by simp
        refine ⟨0, hxL, ?_⟩
        simpa using hz.symm
    have hInf : sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
        (0 : EReal) := by
      simp [himage]
    have hSup : sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
        (0 : EReal) := by
      simp [himage]
    constructor
    · simpa [hb] using hInf
    · simpa [hb] using hSup
  · have hb' : ∃ x ∈ L, x ⬝ᵥ b ≠ 0 := by
      have hb' : ¬ ∀ x, x ∈ L → b ⬝ᵥ x = 0 := by
        simpa [orthogonalComplement] using hb
      rcases not_forall.mp hb' with ⟨x, hx⟩
      rcases (Classical.not_imp).1 hx with ⟨hxL, hneq⟩
      refine ⟨x, hxL, ?_⟩
      simpa [dotProduct_comm] using hneq
    rcases hb' with ⟨x0, hx0L, hdot0⟩
    set d : ℝ := x0 ⬝ᵥ b
    have hd : d ≠ 0 := by simpa [d] using hdot0
    have hSup :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          (⊤ : EReal) := by
      refine (sSup_eq_top).2 ?_
      intro c hc
      cases c using EReal.rec with
      | top =>
          exact (lt_irrefl (⊤ : EReal) hc).elim
      | bot =>
          refine ⟨((d : ℝ) : EReal), ?_, ?_⟩
          · refine ⟨x0, hx0L, ?_⟩
            simp [d]
          · exact EReal.bot_lt_coe d
      | coe r =>
          have hsign : 0 < d ∨ d < 0 :=
            lt_or_gt_of_ne (by simpa [eq_comm] using hd)
          cases hsign with
          | inl hpos =>
              let t : ℝ := r / d + 1
              have hlt : r < t * d := by
                have h1 : r / d < r / d + 1 := by linarith
                have h2 := mul_lt_mul_of_pos_right h1 hpos
                have hleft : (r / d) * d = r := by
                  field_simp [hpos.ne']
                have h2' : r < (r / d + 1) * d := by
                  simpa [hleft, t] using h2
                simpa [t] using h2'
              refine ⟨((t * d : ℝ) : EReal), ?_, ?_⟩
              · refine ⟨t • x0, L.smul_mem t hx0L, ?_⟩
                simp [d, t, smul_dotProduct]
              · exact (EReal.coe_lt_coe hlt)
          | inr hneg =>
              let t : ℝ := r / d - 1
              have hlt : r < t * d := by
                have h1 : r / d - 1 < r / d := by linarith
                have h2 := mul_lt_mul_of_neg_right h1 hneg
                have hleft : (r / d) * d = r := by
                  field_simp [hneg.ne']
                have h2' : r < (r / d - 1) * d := by
                  simpa [hleft, t] using h2
                simpa [t] using h2'
              refine ⟨((t * d : ℝ) : EReal), ?_, ?_⟩
              · refine ⟨t • x0, L.smul_mem t hx0L, ?_⟩
                simp [d, t, smul_dotProduct]
              · exact (EReal.coe_lt_coe hlt)
    have hInf :
        sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          (⊥ : EReal) := by
      refine (sInf_eq_bot).2 ?_
      intro c hc
      cases c using EReal.rec with
      | bot =>
          exact (lt_irrefl (⊥ : EReal) hc).elim
      | top =>
          refine ⟨((d : ℝ) : EReal), ?_, ?_⟩
          · refine ⟨x0, hx0L, ?_⟩
            simp [d]
          · exact EReal.coe_lt_top d
      | coe r =>
          have hsign : 0 < d ∨ d < 0 :=
            lt_or_gt_of_ne (by simpa [eq_comm] using hd)
          cases hsign with
          | inl hpos =>
              let t : ℝ := r / d - 1
              have hlt : t * d < r := by
                have h1 : r / d - 1 < r / d := by linarith
                have h2 := mul_lt_mul_of_pos_right h1 hpos
                have hright : (r / d) * d = r := by
                  field_simp [hpos.ne']
                have h2' : (r / d - 1) * d < r := by
                  simpa [hright, t] using h2
                simpa [t] using h2'
              refine ⟨((t * d : ℝ) : EReal), ?_, ?_⟩
              · refine ⟨t • x0, L.smul_mem t hx0L, ?_⟩
                simp [d, t, smul_dotProduct]
              · exact (EReal.coe_lt_coe hlt)
          | inr hneg =>
              let t : ℝ := r / d + 1
              have hlt : t * d < r := by
                have h1 : r / d < r / d + 1 := by linarith
                have h2 := mul_lt_mul_of_neg_right h1 hneg
                have hright : (r / d) * d = r := by
                  field_simp [hneg.ne']
                have h2' : (r / d + 1) * d < r := by
                  simpa [hright, t] using h2
                simpa [t] using h2'
              refine ⟨((t * d : ℝ) : EReal), ?_, ?_⟩
              · refine ⟨t • x0, L.smul_mem t hx0L, ?_⟩
                simp [d, t, smul_dotProduct]
              · exact (EReal.coe_lt_coe hlt)
    constructor
    · simpa [hb] using hInf
    · simpa [hb] using hSup

/-- The support function of a set containing `0` is nonnegative in every direction. -/
theorem coordinate_nonneg_of_zero_mem {C : Set (Fin n → ℝ)}
    (hC0 : (0 : Fin n → ℝ) ∈ C) (xStar : Fin n → ℝ) :
    (0 : EReal) ≤ coordinate C xStar := by
  simpa using (coe_dotProduct_le_coordinate (p := xStar) hC0)

/-- Support of a matrix image in direction `x` equals support of the original set
in direction `A.transpose.mulVec x`. -/
theorem real_image_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (C : Set (κ → ℝ)) (x : ι → ℝ) :
    supportFunction (A.mulVec '' C) x = supportFunction C (A.transpose.mulVec x) := by
  simp only [supportFunction_eq_sSup_image_dotProduct, Set.image_image]
  exact congrArg sSup (Set.image_congr' (fun y =>
    (Matrix.dotProduct_transpose_mulVec A y x).symm.trans
      (dotProduct_comm y (A.transpose.mulVec x))))

/-- Real support of a singleton in direction `x` is the dot product of `x` and its point. -/
theorem real_singleton {ι : Type*} [Fintype ι] (a x : ι → ℝ) :
    supportFunction ({a} : Set (ι → ℝ)) x = dotProduct x a := by
  simp [supportFunction_eq_sSup_image_dotProduct]

/-- A set in a finite real coordinate space is bounded if its coordinate support is below
positive infinity in every direction. This also applies to the empty set. -/
theorem isBounded_of_coordinate_ne_top
    {n : Nat} {C : Set (Fin n → Real)}
    (hTop : ∀ y : Fin n → Real, SupportFunction.coordinate C y ≠ (⊤ : EReal)) :
    Bornology.IsBounded C := by
  by_cases hC : C.Nonempty
  · exact isBounded_of_coordinate_finite fun y => ⟨hTop y, coordinate_ne_bot_of_nonempty hC y⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hC]
    exact Bornology.isBounded_empty

end SupportFunction
