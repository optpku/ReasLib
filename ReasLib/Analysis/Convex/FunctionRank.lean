/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.RecessionCone.Lineality
public import ReasLib.Analysis.Convex.RecessionFunction.Directions
public import ReasLib.Analysis.Convex.RecessionFunction.Sublinear
import ReasLib.Analysis.Convex.RecessionCone.Topology
import ReasLib.Analysis.Convex.Sublinear.EReal
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Lineality and recession rank of convex functions

The recession rank of a convex function is the affine dimension of its
effective domain minus the dimension of the lineality space of its recession
function. In a lineality direction, the recession values in the two opposite
directions are negatives of each other.

A proper convex function has rank zero exactly when it agrees with a real
affine function on an affine subspace and is positive infinity elsewhere.
For a closed proper convex function, rank equals the effective-domain
dimension exactly when there is no nonconstant line on which the function
is finite affine. The rank of a convex set agrees with the recession rank of
its extended indicator.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 8.
-/

public section

noncomputable section

open scoped Pointwise

namespace Function

/-- A direction is affine for a recession map when it is in the signed lineality space. -/
@[expose] def IsAffineDirection {E : Type*} [Neg E] (g : E → EReal) (y : E) : Prop :=
  y ∈ linealitySpace g

/-- The lineality of a map is the dimension of the span of its signed lineality space. -/
@[expose] def lineality {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → EReal) : Nat :=
  Module.finrank ℝ (Submodule.span ℝ (linealitySpace g))

/-- The rank from a supplied dimension and recession map is the dimension minus lineality. -/
@[expose] def rank {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → EReal)
    (dim : Nat) : Nat :=
  dim - lineality g


/-- If neither signed value is bottom, the value on a lineality direction is real. -/
lemma exists_real_of_mem_linealitySpace {E : Type*} [Neg E]
    {f0_plus : E → EReal} {y : E} (hy : y ∈ Function.linealitySpace f0_plus)
    (hbot : f0_plus y ≠ ⊥) (hbot_neg : f0_plus (-y) ≠ ⊥) :
    ∃ v : ℝ, f0_plus y = (v : EReal) := by
  have htop : f0_plus y ≠ ⊤ := by
    intro h
    exact hbot_neg (by simpa [h] using Function.mem_linealitySpace_iff.mp hy)
  exact ⟨(f0_plus y).toReal, (EReal.coe_toReal htop hbot).symm⟩

/-- Rank zero identifies the affine-span direction with the span of the lineality space,
provided the inclusion is available. -/
private lemma linealitySpan_eq_direction_of_rank_eq_zero {n : Nat}
    {f : (Fin n → Real) → EReal} {f0_plus : (Fin n → Real) → EReal}
    {dim_f : Nat}
    (hdim :
      dim_f =
        Module.finrank Real
          (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction)
    (hrank : Function.rank f0_plus dim_f = 0)
    (hspan :
      Submodule.span Real (Function.linealitySpace f0_plus) ≤
        (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction) :
    Submodule.span Real (Function.linealitySpace f0_plus) =
      (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction := by
  have hle : dim_f ≤ Function.lineality f0_plus :=
    Nat.sub_eq_zero_iff_le.mp hrank
  refine Submodule.eq_of_le_of_finrank_le hspan ?_
  have hle' :
      Module.finrank Real
          (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction ≤
        Module.finrank Real (Submodule.span Real (Function.linealitySpace f0_plus)) := by
    simpa [Function.lineality, hdim] using hle
  exact hle'

/-- Additive majorants keep lineality directions inside the effective domain. -/
lemma add_mem_effectiveDomain_of_mem_linealitySpace {n : Nat}
    {f : (Fin n → Real) → EReal} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hmaj : ∀ x y : Fin n → Real, f (x + y) ≤ f x + f0_plus y)
    {x0 : Fin n → Real}
    (hx0 : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    ∀ y ∈ Function.linealitySpace f0_plus,
      x0 + y ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
  intro y hy
  obtain ⟨v, hv⟩ := exists_real_of_mem_linealitySpace hy (hf0_plus.2.2 _ (by simp))
    (hf0_plus.2.2 _ (by simp))
  have hx0_top : f x0 ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → Real))) (f := f) hx0
  have hy_top : f0_plus y ≠ (⊤ : EReal) := by
    simp [hv]
  have hsum_top : (f x0 : EReal) + f0_plus y ≠ (⊤ : EReal) :=
    EReal.add_ne_top hx0_top hy_top
  have hxy_top : f (x0 + y) ≠ (⊤ : EReal) := by
    intro htop
    have htop_le : (⊤ : EReal) ≤ (f x0 : EReal) + f0_plus y := by
      simpa [htop] using (hmaj x0 y)
    exact hsum_top (top_le_iff.mp htop_le)
  have hlt : f (x0 + y) < (⊤ : EReal) := (lt_top_iff_ne_top).2 hxy_top
  have hmem :
      x0 + y ∈
        {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} := by
    exact ⟨by simp, hlt⟩
  simpa [effectiveDomain_eq] using hmem

/-- If lineality directions preserve the effective domain, then their span lies in the
direction of the affine span of the effective domain. -/
private lemma linealitySpan_le_direction {n : Nat}
    {f : (Fin n → Real) → EReal} {f0_plus : (Fin n → Real) → EReal}
    {x0 : Fin n → Real}
    (hx0 : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hmem :
      ∀ y ∈ Function.linealitySpace f0_plus,
        x0 + y ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    Submodule.span Real (Function.linealitySpace f0_plus) ≤
      (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction := by
  refine Submodule.span_le.2 ?_
  intro y hy
  have hdir := AffineSubspace.vsub_mem_direction (s := affineSpan ℝ (effectiveDomain Set.univ f))
    (subset_affineSpan ℝ _ (hmem y hy)) (subset_affineSpan ℝ _ hx0)
  simpa [vsub_eq_sub] using hdir

/-- Lineality is symmetric under negation. -/
lemma neg_mem_linealitySpace {E : Type*} [InvolutiveNeg E] {f0_plus : E → EReal}
    {y : E}
    (hy : y ∈ Function.linealitySpace f0_plus) :
    (-y) ∈ Function.linealitySpace f0_plus := by
  dsimp [Function.linealitySpace] at hy ⊢
  simp [neg_neg, hy]

/-- A proper convex, positively homogeneous map is additive in a lineality direction. -/
lemma map_add_of_mem_linealitySpace {n : Nat} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos : _root_.PositivelyHomogeneous f0_plus)
    {y1 y2 : Fin n → Real}
    (hy1 : y1 ∈ Function.linealitySpace f0_plus) :
    f0_plus (y1 + y2) = f0_plus y1 + f0_plus y2 := by
  have hconv : ConvexFunction f0_plus := by
    simpa [ConvexFunction] using hf0_plus.1
  have hnotbot : ∀ x, f0_plus x ≠ (⊥ : EReal) := by
    intro x
    exact hf0_plus.2.2 x (by simp)
  have hsub :
      ∀ x y : Fin n → Real, f0_plus (x + y) ≤ f0_plus x + f0_plus y :=
    subadditive_of_convex_posHom (hpos := hpos) hconv hnotbot
  have hle : f0_plus (y1 + y2) ≤ f0_plus y1 + f0_plus y2 := hsub y1 y2
  have hle' :
      f0_plus y2 ≤ f0_plus (y1 + y2) + f0_plus (-y1) := by
    have h := hsub (y1 + y2) (-y1)
    simpa [add_assoc, add_left_comm, add_comm] using h
  rcases exists_real_of_mem_linealitySpace hy1 (hnotbot _) (hnotbot _) with ⟨v1, hv1⟩
  have hy1_neg : f0_plus (-y1) = (-v1 : EReal) := by
    simpa [Function.linealitySpace, hv1] using hy1
  have hcancel : f0_plus y1 + f0_plus (-y1) = (0 : EReal) := by
    calc
      f0_plus y1 + f0_plus (-y1) = (v1 : EReal) + (-v1 : EReal) := by
        simp [hv1, hy1_neg]
      _ = ((v1 + -v1 : Real) : EReal) := by
        simpa using (EReal.coe_add v1 (-v1)).symm
      _ = 0 := by simp
  have hle'' :
      f0_plus y1 + f0_plus y2 ≤ f0_plus (y1 + y2) := by
    have hle'' :=
      add_le_add_right hle' (f0_plus y1)
    have hle''' :
        f0_plus y1 + f0_plus y2 ≤
          f0_plus y1 + (f0_plus (y1 + y2) + f0_plus (-y1)) := by
      simpa [add_comm] using hle''
    calc
      f0_plus y1 + f0_plus y2
          ≤ f0_plus y1 + (f0_plus (y1 + y2) + f0_plus (-y1)) := hle'''
      _ = f0_plus (y1 + y2) + (f0_plus y1 + f0_plus (-y1)) := by
            simp [add_left_comm]
      _ = f0_plus (y1 + y2) := by simp [hcancel]
  exact le_antisymm hle hle''

/-- If the lineality space is nonempty, then `f0_plus 0 = 0`. -/
private lemma map_zero_of_linealitySpace_nonempty {n : Nat} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos : _root_.PositivelyHomogeneous f0_plus)
    (hne : Set.Nonempty (Function.linealitySpace f0_plus)) :
    f0_plus (0 : Fin n → Real) = 0 := by
  rcases hne with ⟨y, hy⟩
  have hadd := map_add_of_mem_linealitySpace (f0_plus := f0_plus) hf0_plus hpos (y2 := -y) hy
  rcases exists_real_of_mem_linealitySpace hy (hf0_plus.2.2 _ (by simp))
    (hf0_plus.2.2 _ (by simp)) with ⟨v, hv⟩
  have hyneg_val : f0_plus (-y) = (-v : EReal) := by
    simpa [Function.linealitySpace, hv] using hy
  have hsum : f0_plus y + f0_plus (-y) = (0 : EReal) := by
    calc
      f0_plus y + f0_plus (-y) = (v : EReal) + (-v : EReal) := by
        simp [hv, hyneg_val]
      _ = ((v + -v : Real) : EReal) := by
        simpa using (EReal.coe_add v (-v)).symm
      _ = 0 := by simp
  calc
    f0_plus (0 : Fin n → Real) = f0_plus (y + -y) := by simp
    _ = f0_plus y + f0_plus (-y) := by
          simpa [add_comm] using hadd
    _ = 0 := hsum

/-- For a proper convex, positively homogeneous map with nonempty lineality space,
the signed-value relation extends to its linear span. -/
lemma map_neg_of_mem_linealitySpan {n : Nat} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos : _root_.PositivelyHomogeneous f0_plus)
    (hne : Set.Nonempty (Function.linealitySpace f0_plus)) :
    ∀ y ∈ Submodule.span Real (Function.linealitySpace f0_plus),
      f0_plus (-y) = - f0_plus y := by
  classical
  have hzero : f0_plus (0 : Fin n → Real) = 0 :=
    map_zero_of_linealitySpace_nonempty (f0_plus := f0_plus) hf0_plus hpos hne
  have hnotbot : ∀ z : Fin n → Real, f0_plus z ≠ (⊥ : EReal) := by
    intro z
    exact hf0_plus.2.2 z (by simp)
  intro y hy
  refine Submodule.span_induction (s := Function.linealitySpace f0_plus)
      (p := fun y _ => f0_plus (-y) = - f0_plus y) ?_ ?_ ?_ ?_ hy
  · intro y hy
    dsimp [Function.linealitySpace] at hy ⊢
    exact hy
  · simp [hzero]
  · intro x y hx hy hx' hy'
    have hx_line : x ∈ Function.linealitySpace f0_plus := by
      simpa [Function.linealitySpace] using hx'
    have hy_line : y ∈ Function.linealitySpace f0_plus := by
      simpa [Function.linealitySpace] using hy'
    have hx_neg : (-x) ∈ Function.linealitySpace f0_plus :=
      neg_mem_linealitySpace (f0_plus := f0_plus) hx_line
    have hy_neg : (-y) ∈ Function.linealitySpace f0_plus :=
      neg_mem_linealitySpace (f0_plus := f0_plus) hy_line
    have hadd :
        f0_plus (x + y) = f0_plus x + f0_plus y :=
      map_add_of_mem_linealitySpace (f0_plus := f0_plus) hf0_plus hpos hx_line
    have hadd_neg :
        f0_plus (-x + -y) = f0_plus (-x) + f0_plus (-y) :=
      map_add_of_mem_linealitySpace (f0_plus := f0_plus) hf0_plus hpos hx_neg
    calc
      f0_plus (-(x + y)) = f0_plus (-x + -y) := by
        exact congrArg f0_plus (neg_add x y)
      _ = f0_plus (-x) + f0_plus (-y) := hadd_neg
      _ = -f0_plus x + -f0_plus y := by simp [hx', hy']
      _ = - (f0_plus x + f0_plus y) := by
            have h1 : f0_plus x ≠ ⊥ ∨ f0_plus y ≠ ⊤ := Or.inl (hnotbot x)
            have h2 : f0_plus x ≠ ⊤ ∨ f0_plus y ≠ ⊥ := Or.inr (hnotbot y)
            simpa using! (EReal.neg_add (x := f0_plus x) (y := f0_plus y) h1 h2).symm
      _ = - f0_plus (x + y) := by simp [hadd]
  · intro a x hx hxlin
    by_cases ha : a = 0
    · subst ha
      simp [hzero]
    · have ha' : 0 < a ∨ a < 0 := lt_or_gt_of_ne (Ne.symm ha)
      cases ha' with
      | inl ha_pos =>
          have hleft :
              f0_plus (-(a • x)) = (a : EReal) * f0_plus (-x) := by
            simpa [smul_neg] using (hpos (-x) a ha_pos)
          calc
            f0_plus (-(a • x)) = (a : EReal) * f0_plus (-x) := hleft
            _ = - ((a : EReal) * f0_plus x) := by
                  simp [hxlin, mul_neg]
            _ = - f0_plus (a • x) := by
                  simp [hpos x a ha_pos]
      | inr ha_neg =>
          have hs : 0 < -a := by linarith
          have hleft :
              f0_plus (-(a • x)) = (-a : EReal) * f0_plus x := by
            simpa [neg_smul] using (hpos x (-a) hs)
          have hright :
              f0_plus (a • x) = (-a : EReal) * f0_plus (-x) := by
            have hsmul_eq : a • x = (-a) • (-x) := by
              simp [smul_neg, neg_smul]
            have hpos' := hpos (-x) (-a) hs
            -- rewrite the left side to `a • x` using `hsmul_eq`
            have hpos'' := hpos'
            rw [← hsmul_eq] at hpos''
            exact hpos''
          calc
            f0_plus (-(a • x)) = (-a : EReal) * f0_plus x := hleft
            _ = - ((-a : EReal) * f0_plus (-x)) := by
                  simp [hxlin, mul_neg]
            _ = - f0_plus (a • x) := by
                  simp [hright]

/-- A proper convex, positively homogeneous map agrees with a real linear functional on
the span of its nonempty lineality space. -/
lemma exists_linearMap_on_linealitySpan {n : Nat} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos : _root_.PositivelyHomogeneous f0_plus)
    (hne : Set.Nonempty (Function.linealitySpace f0_plus)) :
    ∃ aL :
      (Submodule.span Real (Function.linealitySpace f0_plus)) →ₗ[Real] Real,
      ∀ y : Submodule.span Real (Function.linealitySpace f0_plus),
        f0_plus (y : Fin n → Real) = (aL y : EReal) := by
  classical
  let L : Submodule Real (Fin n → Real) :=
    Submodule.span Real (Function.linealitySpace f0_plus)
  have hneg :
      ∀ y ∈ L, f0_plus (-y) = - f0_plus y :=
    map_neg_of_mem_linealitySpan (f0_plus := f0_plus) hf0_plus hpos hne
  have hnotbot : ∀ y : Fin n → Real, f0_plus y ≠ (⊥ : EReal) := by
    intro y
    exact hf0_plus.2.2 y (by simp)
  have hnot_top : ∀ y ∈ L, f0_plus y ≠ (⊤ : EReal) := by
    intro y hy htop
    have hyneg : f0_plus (-y) = - f0_plus y := hneg y hy
    have hbot : f0_plus (-y) = (⊥ : EReal) := by
      simpa [htop] using hyneg
    exact (hnotbot (-y)) hbot
  have hadd :
      ∀ y1 y2 : Fin n → Real, y1 ∈ L → y2 ∈ L →
        f0_plus (y1 + y2) = f0_plus y1 + f0_plus y2 := by
    intro y1 y2 hy1 hy2
    have hy1' : y1 ∈ Function.linealitySpace f0_plus := by
      simpa [Function.linealitySpace] using hneg y1 hy1
    exact map_add_of_mem_linealitySpace (f0_plus := f0_plus) hf0_plus hpos hy1'
  have hsmul :
      ∀ (t : Real) (y : Fin n → Real), y ∈ L →
        f0_plus (t • y) = (t : EReal) * f0_plus y := by
    intro t y hy
    by_cases ht : t = 0
    · subst ht
      simp [map_zero_of_linealitySpace_nonempty (f0_plus := f0_plus) hf0_plus hpos hne]
    · have ht' : 0 < t ∨ t < 0 := lt_or_gt_of_ne (Ne.symm ht)
      cases ht' with
      | inl ht_pos =>
          exact hpos y t ht_pos
      | inr ht_neg =>
          have hs : 0 < -t := by linarith
          have hpos' := hpos (-y) (-t) hs
          have ht' : t • y = (-t) • (-y) := by
            simp [smul_neg, neg_smul]
          have hpos'' : f0_plus (t • y) = (-t : EReal) * f0_plus (-y) := by
            have hpos'' := hpos'
            rw [← ht'] at hpos''
            exact hpos''
          calc
            f0_plus (t • y) = (-t : EReal) * f0_plus (-y) := hpos''
            _ = (-t : EReal) * (-f0_plus y) := by
                  simp [hneg y hy]
            _ = (t : EReal) * f0_plus y := by
                  simp [mul_neg, neg_mul, neg_neg]
  let aL : L →ₗ[Real] Real :=
    { toFun := fun y => (f0_plus (y : Fin n → Real)).toReal
      map_add' := by
        intro y1 y2
        have hy1 : (y1 : Fin n → Real) ∈ L := y1.property
        have hy2 : (y2 : Fin n → Real) ∈ L := y2.property
        have hsum := hadd (y1 : Fin n → Real) (y2 : Fin n → Real) hy1 hy2
        have htop1 : f0_plus (y1 : Fin n → Real) ≠ (⊤ : EReal) := hnot_top _ hy1
        have htop2 : f0_plus (y2 : Fin n → Real) ≠ (⊤ : EReal) := hnot_top _ hy2
        have hbot1 : f0_plus (y1 : Fin n → Real) ≠ (⊥ : EReal) := hnotbot _
        have hbot2 : f0_plus (y2 : Fin n → Real) ≠ (⊥ : EReal) := hnotbot _
        have hsum' :
            (f0_plus ((y1 : Fin n → Real) + (y2 : Fin n → Real))).toReal =
              (f0_plus (y1 : Fin n → Real) + f0_plus (y2 : Fin n → Real)).toReal := by
          simpa using congrArg EReal.toReal hsum
        calc
          (f0_plus ((y1 : Fin n → Real) + (y2 : Fin n → Real))).toReal
              = (f0_plus (y1 : Fin n → Real) + f0_plus (y2 : Fin n → Real)).toReal := hsum'
          _ = (f0_plus (y1 : Fin n → Real)).toReal +
              (f0_plus (y2 : Fin n → Real)).toReal := by
                exact EReal.toReal_add htop1 hbot1 htop2 hbot2
      map_smul' := by
        intro t y
        have hy : (y : Fin n → Real) ∈ L := y.property
        have hsmul' := hsmul t (y : Fin n → Real) hy
        have hsmul'' :
            (f0_plus (t • (y : Fin n → Real))).toReal =
              EReal.toReal ((t : EReal) * f0_plus (y : Fin n → Real)) := by
          simpa using congrArg EReal.toReal hsmul'
        calc
          (f0_plus (t • (y : Fin n → Real))).toReal
              = EReal.toReal ((t : EReal) * f0_plus (y : Fin n → Real)) := hsmul''
          _ = EReal.toReal (t : EReal) * EReal.toReal (f0_plus (y : Fin n → Real)) := by
                simpa using (EReal.toReal_mul (x := (t : EReal)) (y := f0_plus (y : Fin n → Real)))
          _ = t * (f0_plus (y : Fin n → Real)).toReal := by
                simp [EReal.toReal_coe] }
  refine ⟨aL, ?_⟩
  intro y
  have hy : (y : Fin n → Real) ∈ L := y.property
  have htop : f0_plus (y : Fin n → Real) ≠ (⊤ : EReal) := hnot_top _ hy
  have hbot : f0_plus (y : Fin n → Real) ≠ (⊥ : EReal) := hnotbot _
  simpa [aL] using (EReal.coe_toReal htop hbot).symm

/-- Rank zero for a proper convex, positively homogeneous additive majorant gives agreement
with a real affine map on the affine span of the effective domain. -/
lemma exists_affineMap_on_domainSpan_of_rank_eq_zero {n : Nat}
    {f : (Fin n → Real) → EReal} {f0_plus : (Fin n → Real) → EReal}
    {dim_f : Nat}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos : _root_.PositivelyHomogeneous f0_plus)
    (hmaj : ∀ x y : Fin n → Real, f (x + y) ≤ f x + f0_plus y)
    (hdim :
      dim_f =
        Module.finrank Real
          (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction)
    (hrank : Function.rank f0_plus dim_f = 0) :
    ∃ g : (Fin n → Real) →ᵃ[Real] Real,
      ∀ x ∈
        (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
          Set (Fin n → Real)),
        f x = (g x : EReal) := by
  classical
  have hne_dom :=
    properConvexFunctionOn_effectiveDomain_nonempty (f := f) hf
  rcases hne_dom with ⟨x0, hx0⟩
  have hspan_le :
      Submodule.span Real (Function.linealitySpace f0_plus) ≤
        (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction := by
    have hmem :
        ∀ y ∈ Function.linealitySpace f0_plus,
          x0 + y ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      exact
        add_mem_effectiveDomain_of_mem_linealitySpace (f := f) (f0_plus := f0_plus)
          hf0_plus hmaj hx0
    exact linealitySpan_le_direction (f := f) (f0_plus := f0_plus) (x0 := x0)
      hx0 hmem
  have hspan_eq :
      Submodule.span Real (Function.linealitySpace f0_plus) =
        (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction :=
    linealitySpan_eq_direction_of_rank_eq_zero (f := f) (f0_plus := f0_plus)
      (dim_f := dim_f) hdim hrank hspan_le
  let L : Submodule Real (Fin n → Real) :=
    Submodule.span Real (Function.linealitySpace f0_plus)
  have hspan_eq' :
      L =
        (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction := by
    simpa [L] using hspan_eq
  by_cases hne : Set.Nonempty (Function.linealitySpace f0_plus)
  · rcases exists_linearMap_on_linealitySpan (f0_plus := f0_plus) hf0_plus hpos hne with ⟨aL, haL⟩
    obtain ⟨a, ha⟩ := LinearMap.exists_extend (p := L) aL
    have hx0_top : f x0 ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → Real))) (f := f) hx0
    have hx0_bot : f x0 ≠ (⊥ : EReal) := hf.2.2 x0 (by simp)
    let c : Real := (f x0).toReal - a x0
    let g : (Fin n → Real) →ᵃ[Real] Real :=
      { toFun := fun x => a x + c
        linear := a
        map_vadd' := by
          intro p v
          simp [vadd_eq_add, add_assoc, add_left_comm, add_comm] }
    refine ⟨g, ?_⟩
    intro x hx
    have hx0_aff :
        x0 ∈ affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      subset_affineSpan (k := Real)
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f) hx0
    have hx_dir :
        x -ᵥ x0 ∈
          (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem hx0_aff x).2 hx
    have hx_L : x -ᵥ x0 ∈ L := by
      simpa [hspan_eq'] using hx_dir
    let yL : L := ⟨x -ᵥ x0, hx_L⟩
    have hy_real : f0_plus (x -ᵥ x0) = (aL yL : EReal) := by
      simpa using! haL yL
    have hneg :
        f0_plus (-(x -ᵥ x0)) = - f0_plus (x -ᵥ x0) := by
      have hneg' := map_neg_of_mem_linealitySpan (f0_plus := f0_plus) hf0_plus hpos hne
      exact hneg' (x -ᵥ x0) (by simpa [L] using hx_L)
    have hle :
        f (x0 + (x -ᵥ x0)) ≤ f x0 + f0_plus (x -ᵥ x0) :=
      hmaj x0 (x -ᵥ x0)
    have hge :
        f x0 ≤ f (x0 + (x -ᵥ x0)) + f0_plus (-(x -ᵥ x0)) := by
      have h := hmaj (x0 + (x -ᵥ x0)) (-(x -ᵥ x0))
      have hsum :
          (x0 + (x -ᵥ x0)) + (-(x -ᵥ x0)) = x0 := by
        calc
          (x0 + (x -ᵥ x0)) + (-(x -ᵥ x0))
              = x0 + ((x -ᵥ x0) + (-(x -ᵥ x0))) := by
                    simp
          _ = x0 + 0 := by simp
          _ = x0 := by simp
      simpa [hsum] using h
    have hge' :
        f x0 ≤ f (x0 + (x -ᵥ x0)) - f0_plus (x -ᵥ x0) := by
      rw [sub_eq_add_neg, ← hneg]
      exact hge
    have hge'' :
        f x0 + f0_plus (x -ᵥ x0) ≤ f (x0 + (x -ᵥ x0)) := by
      have h := add_le_add_left hge' (f0_plus (x -ᵥ x0))
      have hcancel : (-f0_plus (x -ᵥ x0)) + f0_plus (x -ᵥ x0) = (0 : EReal) := by
        calc
          (-f0_plus (x -ᵥ x0)) + f0_plus (x -ᵥ x0)
              = (-(aL yL : EReal)) + (aL yL : EReal) := by
                    rw [hy_real]
          _ = ((-aL yL + aL yL : Real) : EReal) := by
                simpa using (EReal.coe_add (-aL yL) (aL yL)).symm
          _ = 0 := by simp
      rw [sub_eq_add_neg] at h
      rw [add_assoc] at h
      rw [hcancel] at h
      rw [add_zero] at h
      exact h
    have hEq :
        f (x0 + (x -ᵥ x0)) = f x0 + f0_plus (x -ᵥ x0) :=
      le_antisymm hle hge''
    have hx_repr : x0 + (x -ᵥ x0) = x := by
      simp
    have ha_apply : a (yL : Fin n → Real) = aL yL := by
      simpa using congrArg (fun f => f yL) ha
    have hgx : g x = aL yL + (f x0).toReal := by
      have hx_repr' : x = x0 + (x -ᵥ x0) := hx_repr.symm
      calc
        g x = a x + c := rfl
        _ = a (x0 + (x -ᵥ x0)) + c := by
              exact congrArg (fun z => a z + c) hx_repr'
        _ = (a x0 + a (x -ᵥ x0)) + c := by
              simp
        _ = a (x -ᵥ x0) + (f x0).toReal := by
              simp [c, sub_eq_add_neg, add_left_comm, add_comm]
        _ = a (yL : Fin n → Real) + (f x0).toReal := by
              rfl
        _ = aL yL + (f x0).toReal := by
              rw [ha_apply]
    have hx0_coe : ((f x0).toReal : EReal) = f x0 :=
      EReal.coe_toReal hx0_top hx0_bot
    have hfx : f x = f x0 + f0_plus (x -ᵥ x0) := by
      simpa [hx_repr] using hEq
    calc
      f x = f x0 + f0_plus (x -ᵥ x0) := hfx
      _ = f x0 + (aL yL : EReal) := by
            rw [hy_real]
      _ = ((f x0).toReal : EReal) + (aL yL : EReal) := by
            simp [hx0_coe]
      _ = ((aL yL + (f x0).toReal : Real) : EReal) := by
            simp [add_comm]
      _ = (g x : EReal) := by
            simp [hgx]
  · have hspan_bot : L = ⊥ := by
      have hzero : ∀ y ∈ Function.linealitySpace f0_plus, (y : Fin n → Real) = 0 := by
        intro y hy
        exfalso
        exact hne ⟨y, hy⟩
      simpa [L] using
        (Submodule.span_eq_bot (R := Real) (M := Fin n → Real)
            (s := Function.linealitySpace f0_plus)).2 hzero
    have hdir_bot :
        (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction = ⊥ := by
      simpa [hspan_eq'] using hspan_bot
    have hx0_top : f x0 ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → Real))) (f := f) hx0
    have hx0_bot : f x0 ≠ (⊥ : EReal) := hf.2.2 x0 (by simp)
    let g : (Fin n → Real) →ᵃ[Real] Real :=
      AffineMap.const Real (Fin n → Real) (f x0).toReal
    refine ⟨g, ?_⟩
    intro x hx
    have hx0_aff :
        x0 ∈ affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      subset_affineSpan (k := Real)
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f) hx0
    have hx_dir :
        x -ᵥ x0 ∈
          (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem hx0_aff x).2 hx
    have hx0' : x -ᵥ x0 = 0 := by
      have hx_dir' : x -ᵥ x0 ∈ (⊥ : Submodule Real (Fin n → Real)) := by
        simpa [hdir_bot] using hx_dir
      simpa using hx_dir'
    have hx_eq : x = x0 := by
      exact (vsub_eq_zero_iff_eq.mp hx0')
    have hx0_coe : ((f x0).toReal : EReal) = f x0 :=
      EReal.coe_toReal hx0_top hx0_bot
    simp [g, hx_eq, hx0_coe]

/-- Rank zero for a proper convex, positively homogeneous additive majorant makes a proper
convex function partial affine, with value top off an affine subspace. -/
theorem partialAffine_of_rank_eq_zero_of_majorant {n : Nat}
    {f : (Fin n → Real) → EReal} {f0_plus : (Fin n → Real) → EReal}
    {dim_f : Nat}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hf0_plus : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos : _root_.PositivelyHomogeneous f0_plus)
    (hmaj : ∀ x y : Fin n → Real, f (x + y) ≤ f x + f0_plus y)
    (hdim :
      dim_f =
        Module.finrank Real
          (affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).direction)
    (hrank : Function.rank f0_plus dim_f = 0) :
    ∃ (S : AffineSubspace Real (Fin n → Real)) (g : (Fin n → Real) →ᵃ[Real] Real),
      (∀ x ∈ (S : Set (Fin n → Real)), f x = (g x : EReal)) ∧
      (∀ x ∉ (S : Set (Fin n → Real)), f x = (⊤ : EReal)) := by
  classical
  let S : AffineSubspace Real (Fin n → Real) :=
    affineSpan Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f)
  have hAffine :
      ∃ g : (Fin n → Real) →ᵃ[Real] Real,
        ∀ x ∈ (S : Set (Fin n → Real)), f x = (g x : EReal) := by
    simpa [S] using
      (exists_affineMap_on_domainSpan_of_rank_eq_zero (f := f) (f0_plus := f0_plus)
        (dim_f := dim_f) hf hf0_plus hpos hmaj hdim hrank)
  rcases hAffine with ⟨g, hg⟩
  refine ⟨S, g, ?_, ?_⟩
  · exact hg
  · intro x hx
    have hx' :
        x ∉ effectiveDomain (Set.univ : Set (Fin n → Real)) f :=
      fun hxmem => hx (subset_affineSpan ℝ _ hxmem)
    exact not_mem_effectiveDomain_univ_imp_eq_top (f := f) hx'

/-- Rank equals dimension iff the lineality is zero, provided the lineality is bounded. -/
lemma rank_eq_dim_iff_lineality_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f0_plus : E → EReal} {dim_f : Nat}
    (hle : Function.lineality f0_plus ≤ dim_f) :
    Function.rank f0_plus dim_f = dim_f ↔ Function.lineality f0_plus = 0 := by
  constructor
  · intro h
    have hsub : dim_f - Function.lineality f0_plus = dim_f := by
      simpa [Function.rank] using h
    have h' :
        dim_f =
          dim_f + Function.lineality f0_plus :=
      (Nat.sub_eq_iff_eq_add (a := dim_f) (b := Function.lineality f0_plus) (c := dim_f)
          hle).1 hsub
    have h'' :
        dim_f + 0 =
          dim_f + Function.lineality f0_plus := by
      simpa using h'
    have hline : 0 = Function.lineality f0_plus :=
      Nat.add_left_cancel h''
    simpa using hline.symm
  · intro hline
    simp [Function.rank, hline]

/-- Lineality zero iff there is no nonzero affine direction. -/
lemma lineality_eq_zero_iff_no_nonzero_affineDirection {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {f0_plus : (E) → EReal} :
    Function.lineality f0_plus = 0 ↔
      ¬ ∃ y : E, y ≠ 0 ∧ Function.IsAffineDirection f0_plus y := by
  constructor
  · intro hfin
    have hspan_eq :
        Submodule.span Real (Function.linealitySpace f0_plus) = ⊥ :=
      (Submodule.finrank_eq_zero
          (S := Submodule.span Real (Function.linealitySpace f0_plus))).1
        (by simpa [Function.lineality] using hfin)
    intro hy
    rcases hy with ⟨y, hyne, hy⟩
    have hyspan :
        y ∈ Submodule.span Real (Function.linealitySpace f0_plus) :=
      Submodule.subset_span hy
    have hy0 : y = 0 := by
      have : y ∈ (⊥ : Submodule Real (E)) := by
        simpa [hspan_eq] using hyspan
      simpa using this
    exact hyne hy0
  · intro hno
    have hsubset :
        Function.linealitySpace f0_plus ⊆ ({0} : Set (E)) := by
      intro y hy
      by_contra hyne
      have hyne' : y ≠ 0 := by
        simpa using hyne
      exact hno ⟨y, hyne', hy⟩
    have hspan_eq :
        Submodule.span Real (Function.linealitySpace f0_plus) = ⊥ :=
      Submodule.span_eq_bot.mpr fun y hy => Set.mem_singleton_iff.mp (hsubset hy)
    have hfin :
        Module.finrank Real
            (Submodule.span Real (Function.linealitySpace f0_plus)) = 0 :=
      (Submodule.finrank_eq_zero
          (S := Submodule.span Real (Function.linealitySpace f0_plus))).2 hspan_eq
    simpa [Function.lineality] using hfin

/-- For a closed proper convex function and a supplied map whose lineality is bounded by the
given dimension, the supplied rank equals the dimension exactly when the map has no nonzero
affine direction. -/
theorem rank_eq_dim_iff_no_affineDirection_of_closedProper {n : Nat}
    {f : (Fin n → Real) → EReal} {f0_plus : (Fin n → Real) → EReal}
    {dim_f : Nat}
    (_hfclosed :
      ERealFunction.ClosedConvexFunction
        (fun x => f ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x)))
    (_hfproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hle : Function.lineality f0_plus ≤ dim_f) :
    Function.rank f0_plus dim_f = dim_f ↔
      ¬ ∃ y : Fin n → Real, y ≠ 0 ∧ Function.IsAffineDirection f0_plus y := by
  have hrank :
      Function.rank f0_plus dim_f = dim_f ↔ Function.lineality f0_plus = 0 :=
    rank_eq_dim_iff_lineality_eq_zero (f0_plus := f0_plus) (dim_f := dim_f) hle
  have hline :
      Function.lineality f0_plus = 0 ↔
        ¬ ∃ y : Fin n → Real, y ≠ 0 ∧ Function.IsAffineDirection f0_plus y :=
    lineality_eq_zero_iff_no_nonzero_affineDirection (f0_plus := f0_plus)
  exact hrank.trans hline

/-- The lineality space of an indicator function consists of points in the set and its negation. -/
lemma mem_linealitySpace_extendedIndicator_iff {E : Type*} [Neg E]
    {S : Set E} {y : E} :
    y ∈ Function.linealitySpace (extendedIndicator S) ↔ y ∈ S ∧ -y ∈ S := by
  rw [Function.mem_linealitySpace_iff]
  by_cases hy : y ∈ S <;> by_cases hn : -y ∈ S <;>
    simp [hy, hn, extendedIndicator_of_mem, extendedIndicator_of_not_mem]

/-- The lineality space of the indicator function of the image of `C` is the image of `C ∩ -C`. -/
private lemma linealitySpace_extendedIndicator_image_eq {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (C : Set V) :
    Function.linealitySpace (extendedIndicator (e '' C)) = e '' (C ∩ -C) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hneg : e (-x) = -e x := map_neg e x
  rw [mem_linealitySpace_extendedIndicator_iff, ← hneg]
  simp only [e.injective.mem_set_image, Set.mem_inter_iff, Set.mem_neg]

end Function

/-- For a convex set equal to its ray recession cone, set rank equals the rank computed from
the extended indicator of its coordinate image and the set’s affine dimension. -/
theorem Set.rank_eq_rank_extendedIndicator_of_recessionCone_eq {n : Nat}
    {C : Set (EuclideanSpace Real (Fin n))} (_hC : Convex Real C)
    (hcone : Set.rayRecessionCone ℝ C = C) :
    Set.rank C =
      Function.rank
        (fun x =>
          extendedIndicator
              (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) C)
              x)
        (Module.finrank Real (affineSpan Real C).direction) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  have hline_set :
      (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C = C ∩ -C := by
    simpa [Set.linealitySpace] using
      (Set.linealitySpace_eq_inter_of_recessionCone_eq (C := C) hcone)
  have hline_fun :
      Function.linealitySpace (extendedIndicator (Set.image e C)) =
        Set.image e (C ∩ -C) := by
    simpa using (Function.linealitySpace_extendedIndicator_image_eq e.toLinearEquiv C)
  have hlineality :
      Function.lineality (extendedIndicator (Set.image e C)) =
        Module.finrank Real
          (Submodule.span Real ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C)) := by
    calc
      Function.lineality (extendedIndicator (Set.image e C)) =
          Module.finrank Real
            (Submodule.span Real
              (Function.linealitySpace (extendedIndicator (Set.image e C)))) := by
        rfl
      _ = Module.finrank Real (Submodule.span Real (Set.image e (C ∩ -C))) := by
        exact
          congrArg (fun s => Module.finrank Real (Submodule.span Real s)) hline_fun
      _ = Module.finrank Real (Submodule.span Real (C ∩ -C)) := by
        change Module.finrank ℝ (Submodule.span ℝ (e.toLinearEquiv.toLinearMap '' (C ∩ -C))) = _
        rw [← LinearMap.map_span]
        exact e.toLinearEquiv.finrank_map_eq _
      _ =
          Module.finrank Real
            (Submodule.span Real ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C)) := by
        rw [hline_set]
  have hlineality' :
      Function.lineality
          (fun x =>
            extendedIndicator
                (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) C)
                x) =
        Module.finrank Real
          (Submodule.span Real ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C)) := by
    simpa [e] using hlineality
  simp [Set.rank, Function.rank, hlineality']

namespace Function

/-- The effective domain on the whole coordinate space consists of the points below top. -/
private lemma effectiveDomain_univ_eq {n : Nat} (f : (Fin n → ℝ) → EReal) :
    effectiveDomain Set.univ f = effective_domain f := by
  ext x
  simp [effectiveDomain_eq]

/-- An increment from an effective-domain point is bounded by the recession value. -/
private lemma increment_le_recession {E : Type*} [AddCommGroup E] {f : E → EReal}
    {x : E} (hx : x ∈ effective_domain f) (y : E) :
    f (x + y) - f x ≤ recessionFunctionEReal f y :=
  (recessionFunctionEReal_le_iff f y _).mp le_rfl x hx

/-- The recession function of a proper convex coordinate function is proper convex and
positively homogeneous, and bounds all additive increments. -/
private lemma recession_properties {n : Nat} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) :
    ProperConvexFunctionOn Set.univ (recessionFunctionEReal f) ∧
      _root_.PositivelyHomogeneous (recessionFunctionEReal f) ∧
      ∀ x y, f (x + y) ≤ f x + recessionFunctionEReal f y := by
  let F : (Fin n → ℝ) → Set.Ioi (⊥ : EReal) :=
    fun x => ⟨f x, properConvexFunctionOn_univ_imp_bot_lt hf x⟩
  have hne : (effective_domain f).Nonempty := by
    rw [← effectiveDomain_univ_eq]
    exact properConvexFunctionOn_effectiveDomain_nonempty hf
  have hc : Convex ℝ (realEpigraph f) :=
    (convexFunctionOn_univ_iff_is_convex_function f).mp hf.1
  have hconv : ERealFunction.IsConvexOn F (ERealFunction.effectiveDomain F) := by
    refine ⟨hne, Set.Subset.rfl, ?_⟩
    intro x hx y hy a ha ha'
    exact (ERealFunction.convex_epigraph_iff_jensen_on_dom f).mp hc hx hy ha ha'
  have heq : (fun y => (ERealFunction.recession F hconv.nonempty y : EReal)) =
      recessionFunctionEReal f := by
    funext y
    have hrecession := ERealFunction.recession_apply F
      (show (effective_domain (fun z ↦ (F z : EReal))).Nonempty from hconv.nonempty) y
    refine hrecession.trans ?_
    rw [recessionFunctionEReal]
    congr 1
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hsub := ERealFunction.recession_sublinear F hconv
  rw [heq] at hsub
  have hbot (y : Fin n → ℝ) : ⊥ < recessionFunctionEReal f y := by
    rw [← heq]
    exact (ERealFunction.recession F hconv.nonempty y).2
  have hzero : recessionFunctionEReal f 0 = 0 := by
    rw [← heq]
    exact ERealFunction.recession_zero F hconv.nonempty
  refine ⟨⟨?_, ?_, fun x _ => (hbot x).ne'⟩, hsub.1, ?_⟩
  · apply (convexFunctionOn_univ_iff_is_convex_function _).mpr
    exact (ERealFunction.sublinear_iff_convex_epigraph_of_positivelyHomogeneous _ hsub.1).mp hsub
  · exact ⟨(0, 0), (mem_epigraph_univ_iff (f := recessionFunctionEReal f)).mpr (by simp [hzero])⟩
  · intro x y
    by_cases hx : f x = ⊤
    · rw [hx, EReal.top_add_of_ne_bot (hbot y).ne']
      exact le_top
    · have h := (EReal.sub_le_iff_le_add (.inl (hf.2.2 x (Set.mem_univ x))) (.inl hx)).mp
        (increment_le_recession (mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hx)) y)
      simpa only [add_comm (recessionFunctionEReal f y) (f x)] using h

/-- A proper convex function has recession rank zero exactly when it agrees with a
real affine map on an affine subspace and is top everywhere else. -/
theorem recessionRank_eq_zero_iff_partialAffine {n : Nat}
    {f : (Fin n → ℝ) → EReal} (hf : ProperConvexFunctionOn Set.univ f) :
    Function.rank (recessionFunctionEReal f) (effectiveDomainAffineDim Set.univ f) = 0 ↔
      ∃ (S : AffineSubspace ℝ (Fin n → ℝ)) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ),
        (∀ x ∈ (S : Set (Fin n → ℝ)), f x = (g x : EReal)) ∧
        (∀ x ∉ (S : Set (Fin n → ℝ)), f x = ⊤) := by
  obtain ⟨hproper, hpos, hmaj⟩ := recession_properties hf
  constructor
  · exact partialAffine_of_rank_eq_zero_of_majorant hf hproper hpos hmaj rfl
  · rintro ⟨S, g, hg, htop⟩
    have hdom : effective_domain f = (S : Set (Fin n → ℝ)) := by
      ext x
      rw [mem_effective_domain]
      by_cases hx : x ∈ S
      · simp [hx, hg x hx]
      · simp [hx, htop x hx]
    have hne : (effective_domain f).Nonempty := by
      rw [← effectiveDomain_univ_eq]
      exact properConvexFunctionOn_effectiveDomain_nonempty hf
    have hrec {y : Fin n → ℝ} (hy : y ∈ S.direction) :
        recessionFunctionEReal f y = (g.linear y : EReal) := by
      have hinc (x : Fin n → ℝ) (hx : x ∈ effective_domain f) :
          f (x + y) - f x = (g.linear y : EReal) := by
        rw [hdom] at hx
        have hxy : x + y ∈ S := by
          simpa [vadd_eq_add, add_comm] using S.vadd_mem_of_mem_direction hy hx
        have hmap : g (x + y) = g.linear y + g x := by
          simpa [vadd_eq_add, add_comm] using g.map_vadd x y
        rw [hg _ hxy, hg _ hx, ← EReal.coe_sub, hmap, add_sub_cancel_right]
      refine le_antisymm ((recessionFunctionEReal_le_iff f y _).mpr fun x hx => (hinc x hx).le) ?_
      obtain ⟨x, hx⟩ := hne
      rw [← hinc x hx]
      exact increment_le_recession hx y
    have hspan : S.direction ≤ Submodule.span ℝ (linealitySpace (recessionFunctionEReal f)) := by
      intro y hy
      apply Submodule.subset_span
      apply mem_linealitySpace_iff.mpr
      rw [hrec hy, hrec (S.direction.neg_mem hy), map_neg, EReal.coe_neg]
    apply Nat.sub_eq_zero_iff_le.mpr
    rw [effectiveDomainAffineDim, effectiveDomain_univ_eq, hdom, AffineSubspace.affineSpan_coe]
    exact Submodule.finrank_mono hspan

/-- Signed recession values act by addition on function values under a two-sided
additive majorant. -/
private lemma translate_eq_of_signed_values {E : Type*} [AddCommGroup E]
    {f g : E → EReal} (hmaj : ∀ x y, f (x + y) ≤ f x + g y)
    {y : E} {a : ℝ} (hy : g y = (a : EReal))
    (hn : g (-y) = ((-a : ℝ) : EReal)) (x : E) :
    f (x + y) = f x + (a : EReal) := by
  refine le_antisymm (by simpa only [hy] using hmaj x y) ?_
  have h := hmaj (x + y) (-y)
  rw [add_neg_cancel_right, hn] at h
  have hadd := add_le_add_left h (a : EReal)
  simpa only [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] using hadd

/-- If a closed convex epigraph contains the graph of an affine line, its slope
bounds the recession increments in the direction of that line. -/
private lemma recession_le_of_affineLine {n : Nat} {f : (Fin n → ℝ) → EReal}
    (hfclosed : ERealFunction.ClosedConvexFunction f)
    (hf : ProperConvexFunctionOn Set.univ f) {x y : Fin n → ℝ} {a b : ℝ}
    (hline : ∀ t : ℝ, f (x + t • y) = ((a * t + b : ℝ) : EReal)) :
    recessionFunctionEReal f y ≤ (a : EReal) := by
  have hbase : (x, b) ∈ realEpigraph f := by
    apply mem_realEpigraph.mpr
    simpa using (hline 0).le
  have hconv : Convex ℝ (realEpigraph f) :=
    (convexFunctionOn_univ_iff_is_convex_function f).mp hf.1
  have hray : (y, a) ∈ Set.rayRecessionCone ℝ (realEpigraph f) := by
    apply halfline_mem_recessionCone ⟨(x, b), hbase⟩ hfclosed.2.isClosed_real_epigraph hconv
      (x0 := (x, b))
    intro t _
    apply mem_realEpigraph.mpr
    change f (x + t • y) ≤ ((b + t * a : ℝ) : EReal)
    simp [hline, add_comm, mul_comm]
  apply (recessionFunctionEReal_le_iff f y _).mpr
  intro z hz
  let c := (f z).toReal
  have hc : (c : EReal) = f z :=
    EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.2.2 z (Set.mem_univ z))
  have hzepi : (z, c) ∈ realEpigraph f := mem_realEpigraph.mpr hc.ge
  have hstep := (Set.mem_rayRecessionCone_iff.mp hray) hzepi 1 zero_le_one
  have hle : f (z + y) ≤ ((c + a : ℝ) : EReal) := by
    simpa only [one_smul] using mem_realEpigraph.mp hstep
  rw [← hc]
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
    (by simpa [EReal.coe_add, add_comm] using hle)

/-- A closed proper convex function has recession rank equal to its effective-domain
affine dimension exactly when its restriction to no nonconstant line is finite affine. -/
theorem recessionRank_eq_dim_iff_no_affineLine {n : Nat}
    {f : (Fin n → ℝ) → EReal} (hfclosed : ERealFunction.ClosedConvexFunction f)
    (hf : ProperConvexFunctionOn Set.univ f) :
    Function.rank (recessionFunctionEReal f) (effectiveDomainAffineDim Set.univ f) =
        effectiveDomainAffineDim Set.univ f ↔
      ¬ ∃ (x y : Fin n → ℝ) (a b : ℝ), y ≠ 0 ∧
        ∀ t : ℝ, f (x + t • y) = ((a * t + b : ℝ) : EReal) := by
  obtain ⟨hproper, hpos, hmaj⟩ := recession_properties hf
  obtain ⟨x, hx⟩ := properConvexFunctionOn_effectiveDomain_nonempty hf
  have hspan := linealitySpan_le_direction (f0_plus := recessionFunctionEReal f) hx
    (add_mem_effectiveDomain_of_mem_linealitySpace hproper hmaj hx)
  have hbound : lineality (recessionFunctionEReal f) ≤ effectiveDomainAffineDim Set.univ f :=
    Submodule.finrank_mono hspan
  rw [rank_eq_dim_iff_lineality_eq_zero hbound, lineality_eq_zero_iff_no_nonzero_affineDirection]
  apply not_congr
  constructor
  · rintro ⟨y, hy0, hy⟩
    obtain ⟨a, ha⟩ := exists_real_of_mem_linealitySpace hy
      (hproper.2.2 _ (Set.mem_univ _)) (hproper.2.2 _ (Set.mem_univ _))
    have hn : recessionFunctionEReal f (-y) = ((-a : ℝ) : EReal) := by
      simpa [ha] using mem_linealitySpace_iff.mp hy
    have hscalar (t : ℝ) : recessionFunctionEReal f (t • y) = ((t * a : ℝ) : EReal) := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have heq : t • y = (-t) • (-y) := by simp
        rw [heq, hpos (-y) (-t) (neg_pos.mpr ht), hn, EReal.real_smul_def, ← EReal.coe_mul]
        simp
      · have hz := map_zero_of_linealitySpace_nonempty hproper hpos ⟨y, hy⟩
        simpa using hz
      · rw [hpos y t ht, ha, EReal.real_smul_def, EReal.coe_mul]
    let b := (f x).toReal
    have hb : (b : EReal) = f x :=
      EReal.coe_toReal (mem_effectiveDomain_imp_ne_top hx) (hf.2.2 x (Set.mem_univ x))
    refine ⟨x, y, a, b, hy0, fun t => ?_⟩
    have hn' : recessionFunctionEReal f (-(t • y)) = ((-(t * a) : ℝ) : EReal) := by
      rw [← neg_smul, hscalar, neg_mul]
    rw [translate_eq_of_signed_values hmaj (hscalar t) hn' x, ← hb, ← EReal.coe_add]
    congr 1
    ring
  · rintro ⟨z, y, a, b, hy0, hline⟩
    have hreverse (t : ℝ) : f (z + t • (-y)) = (((-a) * t + b : ℝ) : EReal) := by
      simpa [smul_neg, neg_smul, mul_neg, neg_mul] using hline (-t)
    have hz : z ∈ effective_domain f := by
      rw [mem_effective_domain]
      have h0 : f z = (b : EReal) := by simpa using hline 0
      rw [h0]
      exact EReal.coe_lt_top b
    have hslope {v : Fin n → ℝ} {c : ℝ}
        (hv : ∀ t : ℝ, f (z + t • v) = ((c * t + b : ℝ) : EReal)) :
        recessionFunctionEReal f v = (c : EReal) := by
      refine le_antisymm (recession_le_of_affineLine hfclosed hf hv) ?_
      have h := increment_le_recession hz v
      have h0 : f z = (b : EReal) := by simpa using hv 0
      have h1 : f (z + v) = ((c + b : ℝ) : EReal) := by simpa using hv 1
      simpa only [h0, h1, ← EReal.coe_sub, add_sub_cancel_right] using h
    exact ⟨y, hy0, mem_linealitySpace_iff.mpr (by rw [hslope hreverse, hslope hline, EReal.coe_neg])⟩

/-- The recession function of the extended indicator of a nonempty convex set is the
extended indicator of its ray recession cone. -/
private lemma recession_extendedIndicator_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hc : Convex ℝ C) (hne : C.Nonempty) :
    recessionFunctionEReal (extendedIndicator C) = extendedIndicator (Set.rayRecessionCone ℝ C) := by
  funext y
  by_cases hy : y ∈ Set.rayRecessionCone ℝ C
  · rw [extendedIndicator_of_mem hy]
    have hstep := (Set.rayRecessionCone_eq_add_mem hc ▸ hy)
    have hinc (x : E) (hx : x ∈ C) :
        extendedIndicator C (x + y) - extendedIndicator C x = 0 := by
      rw [extendedIndicator_of_mem (hstep x hx), extendedIndicator_of_mem hx, sub_zero]
    refine le_antisymm ((recessionFunctionEReal_le_iff _ _ _).mpr fun x hx => ?_) ?_
    · rw [effective_domain_extendedIndicator] at hx
      exact (hinc x hx).le
    · obtain ⟨x, hx⟩ := hne
      rw [← hinc x hx]
      exact increment_le_recession (by rwa [effective_domain_extendedIndicator]) _
  · rw [extendedIndicator_of_not_mem hy]
    rw [Set.rayRecessionCone_eq_add_mem hc, Set.mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨x, hx, hxy⟩ := hy
    refine top_unique ?_
    have h := increment_le_recession (f := extendedIndicator C)
      (x := x) (by rwa [effective_domain_extendedIndicator]) y
    simpa [extendedIndicator_of_not_mem hxy, extendedIndicator_of_mem hx] using h

end Function

/-- The rank of a convex Euclidean set equals the recession rank of the extended
indicator of its coordinate image, using the affine dimension of its effective domain. -/
theorem Set.rank_eq_recessionRank_extendedIndicator {n : Nat}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C) :
    Set.rank C =
      let f := extendedIndicator (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) '' C)
      Function.rank (recessionFunctionEReal f) (effectiveDomainAffineDim Set.univ f) := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).toLinearEquiv
  change Set.rank C =
    Function.rank (recessionFunctionEReal (extendedIndicator (e '' C)))
      (effectiveDomainAffineDim Set.univ (extendedIndicator (e '' C)))
  have hdim : effectiveDomainAffineDim Set.univ (extendedIndicator (e '' C)) =
      Module.finrank ℝ (affineSpan ℝ C).direction := by
    rw [effectiveDomainAffineDim, Function.effectiveDomain_univ_eq, effective_domain_extendedIndicator]
    change Module.finrank ℝ (affineSpan ℝ (e.toLinearMap.toAffineMap '' C)).direction = _
    rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
    exact e.finrank_map_eq _
  rw [hdim]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · unfold Set.rank Function.rank
    rw [AffineSubspace.span_empty, AffineSubspace.direction_bot, finrank_bot]
    simp
  have hCimage : Convex ℝ (e '' C) := hC.linear_image e.toLinearMap
  have hcone : Set.rayRecessionCone ℝ (e '' C) = e '' Set.rayRecessionCone ℝ C := by
    rw [Set.rayRecessionCone_eq_add_mem hCimage,
      Set.rayRecessionCone_eq_add_mem hC]
    ext y
    obtain ⟨v, rfl⟩ := e.surjective y
    simp only [e.injective.mem_set_image, Set.mem_ofPred_eq]
    constructor
    · intro h x hx
      exact e.injective.mem_set_image.mp (by simpa only [map_add] using h (e x) ⟨x, hx, rfl⟩)
    · intro h z hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x + v, h x hx, map_add e x v⟩
  rw [Function.recession_extendedIndicator_eq hCimage (hne.image e), hcone]
  unfold Set.rank Function.rank Function.lineality
  rw [Function.linealitySpace_extendedIndicator_image_eq]
  change _ = _ - Module.finrank ℝ (Submodule.span ℝ
    (e.toLinearMap '' (Set.rayRecessionCone ℝ C ∩ -Set.rayRecessionCone ℝ C)))
  rw [← LinearMap.map_span]
  have hfin := e.finrank_map_eq (Submodule.span ℝ
    (Set.rayRecessionCone ℝ C ∩ -Set.rayRecessionCone ℝ C))
  rw [hfin, Set.inter_comm]
