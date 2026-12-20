/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
public import ReasLib.Geometry.Convex.Cone.PositiveSpan
import ReasLib.Geometry.Convex.Conic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.Analysis.AffineSpace.Hyperplane
import ReasLib.Analysis.Convex.Cone.Separation
import ReasLib.Analysis.Convex.Conjugate.Affine
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.SupportingHyperplane
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks.DotProduct
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.IntrinsicInterior.Coordinates
import ReasLib.Analysis.Convex.Polyhedral.Function

/-!
# Separation and Fenchel conjugate gaps

For proper convex functions in finite-dimensional coordinates, a real
lower bound `α` on `f - g`, together with the relative-interior qualification,
gives a dual vector at which `g* - f*` is at least `α`. The separation
construction lifts the epigraph of `f` and the shifted hypograph of `g`
using a balance coordinate. Separator coefficients yield an affine function
between `g + α` and `f`. The module also develops the infimum of the shifted
difference on slices of fixed displacement and shows how affine minorants
of this infimum give conjugate gap bounds.
-/

open scoped Pointwise

namespace ERealConvex

/-- The infimum identity `inf_x (f x - g x) = α` yields the
pointwise lower bound `α ≤ f x - g x` at every primal point. -/
public lemma le_sub_of_iInf_sub_eq {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) (α : ℝ)
    (hα : iInf (fun x => f x - g x) = (α : EReal))
    (x : Fin n → ℝ) :
    (α : EReal) ≤ f x - g x := by
  rw [← hα]
  exact iInf_le (fun y : Fin n → ℝ => f y - g y) x

/-- The Minkowski difference of the effective domains of two proper convex functions is convex. -/
private lemma convex_effectiveDomain_sub {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g) :
    Convex ℝ
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) := by
  let domF : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  let domG : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) g
  have hdomF_conv : Convex ℝ domF :=
    effectiveDomain_convex (S := Set.univ) (f := f) hf.1
  have hdomG_conv : Convex ℝ domG :=
    effectiveDomain_convex (S := Set.univ) (f := g) hg.1
  -- Minkowski subtraction preserves convexity because it is addition with the negated set.
  exact hdomF_conv.sub hdomG_conv

/-- A common relative-interior point of `dom f` and `dom g` gives the
origin in the relative interior of the Minkowski difference `dom f - dom g`. -/
public lemma zero_mem_relativeInterior_effectiveDomain_sub {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))) :
    (0 : Fin n → ℝ) ∈
      euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) := by
  let domF : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  let domG : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) g
  have hdomF_conv : Convex ℝ domF :=
    effectiveDomain_convex (S := Set.univ) (f := f) hf.1
  have hdomG_conv : Convex ℝ domG :=
    effectiveDomain_convex (S := Set.univ) (f := g) hg.1
  rcases hri with ⟨x, hxF_ri, hxG_ri⟩
  -- Move the two relative-interior hypotheses to intrinsic interior to apply
  -- the intrinsic-interior formula for Minkowski subtraction.
  have hxF_intr : x ∈ intrinsicInterior ℝ domF := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hxF_ri
    exact hxF_ri
  have hxG_intr : x ∈ intrinsicInterior ℝ domG := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hxG_ri
    exact hxG_ri
  have hzero_intr :
      (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ domF - intrinsicInterior ℝ domG := by
    -- The same relative-interior point witnesses `0 = x - x` in the difference.
    change (0 : Fin n → ℝ) ∈
      Set.image2 (fun a b : Fin n → ℝ => a - b) (intrinsicInterior ℝ domF)
        (intrinsicInterior ℝ domG)
    exact ⟨x, hxF_intr, x, hxG_intr, sub_self x⟩
  have hsub_intr :
      intrinsicInterior ℝ (domF - domG) =
        intrinsicInterior ℝ domF - intrinsicInterior ℝ domG :=
    intrinsicInterior_sub_eq (n := n) (C₁ := domF) (C₂ := domG) hdomF_conv hdomG_conv
  have hzero_intr_diff :
      (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ (domF - domG) := by
    rw [hsub_intr]
    exact hzero_intr
  -- Translate back to the `euclideanRelativeInterior_fin` presentation used in this file.
  rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
  exact hzero_intr_diff

/-- The convex cone generated by the vertically reflected hypograph of `g + α`. -/
private noncomputable def shiftedHypographCone {n : ℕ}
    (α : ℝ) (g : (Fin n → ℝ) → EReal) :
    Set ((Fin n → ℝ) × ℝ) :=
  (ConvexCone.hull ℝ
    {p : (Fin n → ℝ) × ℝ | ((-p.2 : ℝ) : EReal) ≤ (α : EReal) + g p.1} :
      Set ((Fin n → ℝ) × ℝ))

/-- Every point of the sign-flipped shifted hypograph already lies in
its convex-cone hull. -/
private lemma mem_shiftedHypographCone_of_le {n : ℕ}
    (α : ℝ) {g : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ}
    (hμ : (μ : EReal) ≤ (α : EReal) + g x) :
    (x, -μ) ∈ shiftedHypographCone α g := by
  -- Start from the actual shifted hypograph point and insert it into the cone hull.
  have hbase :
      (x, -μ) ∈ {p : (Fin n → ℝ) × ℝ | ((-p.2 : ℝ) : EReal) ≤ (α : EReal) + g p.1} := by
    simpa using hμ
  exact
    (ConvexCone.subset_hull
      (s := {p : (Fin n → ℝ) × ℝ | ((-p.2 : ℝ) : EReal) ≤ (α : EReal) + g p.1}) hbase)

/-- The cone generated by the vertically reflected shifted hypograph is convex. -/
private lemma convex_shiftedHypographCone {n : ℕ}
    (α : ℝ) (g : (Fin n → ℝ) → EReal) :
    Convex ℝ (shiftedHypographCone α g) := by
  -- The carrier of a convex cone is convex.
  simpa [shiftedHypographCone] using
    (ConvexCone.convex (C := ConvexCone.hull ℝ
      {p : (Fin n → ℝ) × ℝ | ((-p.2 : ℝ) : EReal) ≤ (α : EReal) + g p.1}))

/-- The cone generated by the vertically reflected shifted hypograph is closed under positive scaling. -/
private lemma smul_mem_shiftedHypographCone {n : ℕ}
    (α : ℝ) (g : (Fin n → ℝ) → EReal) {t : ℝ} (ht : 0 < t)
    {p : (Fin n → ℝ) × ℝ}
    (hp : p ∈ shiftedHypographCone α g) :
    t • p ∈ shiftedHypographCone α g := by
  -- Positive scaling is built into the convex-cone hull.
  simpa [shiftedHypographCone] using
    (ConvexCone.smul_mem
      (C := ConvexCone.hull ℝ
        {p : (Fin n → ℝ) × ℝ | ((-p.2 : ℝ) : EReal) ≤ (α : EReal) + g p.1})
      ht hp)

/-- The signed balance generators consist of points `(1, x, μ)` in the upper epigraph of `f`
and reflected points `(-1, -x, -(α + (g x).toReal))` from the shifted graph of `g`
on its effective domain. -/
@[expose] public noncomputable def balanceGenerators {n : ℕ}
    (α : ℝ) (f g : (Fin n → ℝ) → EReal) :
    Set (ℝ × (Fin n → ℝ) × ℝ) :=
  {z : ℝ × (Fin n → ℝ) × ℝ | ∃ x μ, z = (1, x, μ) ∧ f x ≤ (μ : EReal)} ∪
    {z : ℝ × (Fin n → ℝ) × ℝ |
      ∃ x, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g ∧
        z = (-1, -x, -(α + (g x).toReal))}

/-- Every admissible upper epigraph generator belongs to the lifted
balance generator set. -/
public lemma mem_balanceGenerators_upper {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ}
    (hμ : f x ≤ (μ : EReal)) :
    (1, x, μ) ∈ balanceGenerators α f g := by
  -- Insert the upper generator directly into the left summand of the defining union.
  exact Or.inl ⟨x, μ, rfl, hμ⟩

/-- Every admissible lower generator belongs to the lifted balance
generator set. -/
public lemma mem_balanceGenerators_lower {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal} {x : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    (-1, -x, -(α + (g x).toReal)) ∈ balanceGenerators α f g := by
  -- Insert the exact lower slice coming from the finite value of `g x`.
  exact Or.inr ⟨x, hx, rfl⟩

/-- The lifted balance generator set is nonempty because a proper convex
function has a finite epigraph point. -/
public lemma balanceGenerators_nonempty {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (balanceGenerators α f g).Nonempty := by
  -- Use a finite point of `f` to produce one upper generator.
  rcases properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf with ⟨x0, r0, hr0⟩
  refine ⟨(1, x0, r0), ?_⟩
  exact
    mem_balanceGenerators_upper
      (α := α) (f := f) (g := g) (x := x0) (μ := r0) (by simpa [hr0])

/-- On the effective domain of `g`, the primal lower bound
`α ≤ f - g` rewrites to the more geometric inequality `α + g ≤ f`. -/
public lemma shift_add_le_of_le_sub_on_effectiveDomain {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    {x : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    (α : EReal) + g x ≤ f x := by
  -- Finite-domain membership for `g` supplies the side conditions for undoing the subtraction.
  have hgx_ne_top : g x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hx
  have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
  exact
    (EReal.le_sub_iff_add_le (Or.inl hgx_ne_bot) (Or.inl hgx_ne_top)).1
      (hPointwise x)

/-- The relative-interior hypothesis on `dom f - dom g` yields one
common primal point where both `f` and `g` are finite. -/
private lemma exists_common_finite_point_of_zero_mem_ri_sub {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hZeroDomDiffRi :
      (0 : Fin n → ℝ) ∈
        euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ∃ x0 : Fin n → ℝ, ∃ rF rG : ℝ,
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g ∧
          f x0 = (rF : EReal) ∧
            g x0 = (rG : EReal) := by
  let domF : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  let domG : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) g
  have hzero_mem : (0 : Fin n → ℝ) ∈ domF - domG := by
    -- A relative-interior point of the domain difference already belongs to that difference.
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hZeroDomDiffRi
    exact intrinsicInterior_subset hZeroDomDiffRi
  rcases hzero_mem with ⟨xF, hxF, xG, hxG, hFG⟩
  have hxEq : xF = xG := sub_eq_zero.mp hFG
  have hxG' : xF ∈ domG := by
    simpa [hxEq] using hxG
  have hfx_ne_top : f xF ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxF
  have hfx_ne_bot : f xF ≠ (⊥ : EReal) := hf.2.2 xF (by simp)
  have hgx_ne_top : g xF ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxG'
  have hgx_ne_bot : g xF ≠ (⊥ : EReal) := hg.2.2 xF (by simp)
  refine ⟨xF, (f xF).toReal, (g xF).toReal, hxF, hxG', ?_, ?_⟩
  · -- Record the exact finite value of `f` at the anchor point.
    simpa using (EReal.coe_toReal (x := f xF) hfx_ne_top hfx_ne_bot).symm
  · -- Record the exact finite value of `g` at the same anchor point.
    simpa using (EReal.coe_toReal (x := g xF) hgx_ne_top hgx_ne_bot).symm

/-- At a common effective-domain point, the shifted primal bound
`α + g ≤ f` becomes the real-coordinate inequality `α + g(x).toReal ≤ f(x).toReal`. -/
private lemma shift_add_toReal_le_on_common_effectiveDomain {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    {x : Fin n → ℝ}
    (hxF : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hxG : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    α + (g x).toReal ≤ (f x).toReal := by
  -- First rewrite the extended-real lower bound into the geometric form `α + g x ≤ f x`.
  have hShifted :
      (α : EReal) + g x ≤ f x :=
    shift_add_le_of_le_sub_on_effectiveDomain
      (f := f) (g := g) α hg hPointwise hxG
  have hfx_ne_top : f x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxF
  have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  have hgx_ne_top : g x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxG
  have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
  have hShiftedReal :
      (((α + (g x).toReal : ℝ) : EReal)) ≤ (((f x).toReal : ℝ) : EReal) := by
    -- Replace both finite function values by their exact real representatives.
    simpa [EReal.coe_add, EReal.coe_toReal (x := f x) hfx_ne_top hfx_ne_bot,
      EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot] using hShifted
  exact (EReal.coe_le_coe_iff).1 hShiftedReal

/-- If the origin lies in the relative interior of the difference of the effective domains,
there is a common finite point whose real values satisfy the given shifted lower bound. -/
private lemma exists_common_finite_point_with_shift_bound {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    (hZeroDomDiffRi :
      (0 : Fin n → ℝ) ∈
        euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ∃ x0 : Fin n → ℝ, ∃ rF rG : ℝ,
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g ∧
          f x0 = (rF : EReal) ∧
            g x0 = (rG : EReal) ∧
              α + rG ≤ rF := by
  rcases
      exists_common_finite_point_of_zero_mem_ri_sub
        (f := f) (g := g) hf hg hZeroDomDiffRi with
    ⟨x0, rF, rG, hxF, hxG, hfx, hgx⟩
  have hReal :
      α + (g x0).toReal ≤ (f x0).toReal :=
    shift_add_toReal_le_on_common_effectiveDomain
      (f := f) (g := g) α hf hg hPointwise hxF hxG
  have hAnchorBound : α + rG ≤ rF := by
    -- Rewrite the real inequality using the recorded exact finite values at the anchor point.
    simpa [hfx, hgx] using hReal
  exact ⟨x0, rF, rG, hxF, hxG, hfx, hgx, hAnchorBound⟩

open Classical in
/-- The infimum of `f u - (α + g v)` over pairs with displacement `u - v = z`
in the two effective domains. Inadmissible pairs contribute `⊤`. -/
@[expose] public noncomputable def translatedDifferenceInfimum {n : ℕ}
    (α : ℝ) (f g : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fun z =>
    ⨅ uv : (Fin n → ℝ) × (Fin n → ℝ),
      if _hEq : uv.1 - uv.2 = z then
        if _hDom :
            uv.1 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
              uv.2 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g then
          f uv.1 - ((α : EReal) + g uv.2)
        else
          (⊤ : EReal)
      else
        (⊤ : EReal)

/-- On a common finite point, the pointwise primal bound `α ≤ f - g`
rewrites as nonnegativity of the translated gap `f - (α + g)`. -/
private lemma translatedDifference_nonneg_on_common_effectiveDomain {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    {x : Fin n → ℝ}
    (hxF : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hxG : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    (0 : EReal) ≤ f x - ((α : EReal) + g x) := by
  -- The geometric lower slice `α + g x ≤ f x` is exactly the inequality needed to make the
  -- translated gap nonnegative at a common effective-domain point.
  have hShifted :
      (α : EReal) + g x ≤ f x :=
    shift_add_le_of_le_sub_on_effectiveDomain
      (f := f) (g := g) α hg hPointwise hxG
  have hfx_ne_top : f x ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxF
  have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
  have hShifted_ne_bot : (α : EReal) + g x ≠ (⊥ : EReal) :=
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot α, hgx_ne_bot⟩
  exact
    (EReal.le_sub_iff_add_le
      (Or.inl hShifted_ne_bot)
      (Or.inr hfx_ne_top)).2
      (by simpa)

/-- The translated zero-balance slice function is already nonnegative at
the exact slice `z = 0`, because every admissible pair there lies on the diagonal `u = v`. -/
public lemma translatedDifferenceInfimum_zero_nonneg {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x) :
    (0 : EReal) ≤ translatedDifferenceInfimum α f g 0 := by
  classical
  -- Unfold the infimum: out-of-slice or out-of-domain pairs contribute `⊤`, and on the zero
  -- slice the previous diagonal-gap lemma gives the desired nonnegativity.
  rw [translatedDifferenceInfimum]
  refine le_iInf ?_
  intro uv
  by_cases hEq : uv.1 - uv.2 = (0 : Fin n → ℝ)
  · by_cases hDom :
        uv.1 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
          uv.2 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g
    · have huv : uv.1 = uv.2 := sub_eq_zero.mp hEq
      have hDomG : uv.1 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
        simpa [huv] using hDom.2
      have hNonneg :
          (0 : EReal) ≤ f uv.1 - ((α : EReal) + g uv.2) := by
        -- Along the zero slice, `u = v`, so the translated-gap estimate applies on the diagonal.
        simpa [huv] using
          translatedDifference_nonneg_on_common_effectiveDomain
            (f := f) (g := g) α hg hPointwise hDom.1 hDomG
      simpa [hEq, hDom] using hNonneg
    · simp [hEq, hDom]
  · simp [hEq]

/-- Any admissible pair on the defect-`z` slice gives an explicit
upper bound for the slice infimum. -/
public lemma translatedDifferenceInfimum_le_of_pair {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    {z u v : Fin n → ℝ}
    (hEq : u - v = z)
    (huF : u ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hvG : v ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    translatedDifferenceInfimum α f g z ≤
      f u - ((α : EReal) + g v) := by
  classical
  rw [translatedDifferenceInfimum]
  refine iInf_le_of_le (u, v) ?_
  simp [hEq, huF, hvG]

/-- The relative-interior anchor data gives a real upper bound for the
zero-balance slice at `z = 0`. -/
private lemma translatedDifferenceInfimum_zero_le_real {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    (hZeroDomDiffRi :
      (0 : Fin n → ℝ) ∈
        euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ∃ r : ℝ, translatedDifferenceInfimum α f g 0 ≤ (r : EReal) := by
  rcases
      exists_common_finite_point_with_shift_bound
        (f := f) (g := g) α hf hg hPointwise hZeroDomDiffRi with
    ⟨x0, rF, rG, hxF, hxG, hfx, hgx, _hAnchorBound⟩
  refine ⟨rF - (α + rG), ?_⟩
  -- Evaluate the zero-balance infimum at the diagonal anchor pair `(x₀, x₀)`.
  have hDiag :
      translatedDifferenceInfimum α f g 0 ≤
        f x0 - ((α : EReal) + g x0) :=
    translatedDifferenceInfimum_le_of_pair
      (α := α) (z := (0 : Fin n → ℝ)) (u := x0) (v := x0)
      (by simp) hxF hxG
  -- Rewrite the finite anchor values into real coordinates to get an explicit real upper bound.
  rw [show (((rF - (α + rG) : ℝ) : EReal)) =
      (rF : EReal) - ((α + rG : ℝ) : EReal) by simp]
  simpa [hfx, hgx, EReal.coe_add] using hDiag

/-- The zero-balance slice has an actual finite real value at the
origin once the diagonal nonnegativity is combined with the common finite anchor. -/
public lemma translatedDifferenceInfimum_zero_eq_real {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    (hZeroDomDiffRi :
      (0 : Fin n → ℝ) ∈
        euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ∃ r : ℝ, translatedDifferenceInfimum α f g 0 = (r : EReal) := by
  let ψ : EReal := translatedDifferenceInfimum α f g 0
  have hNonneg : (0 : EReal) ≤ ψ := by
    -- The diagonal slice is always nonnegative because `α + g ≤ f` on `dom g`.
    simpa [ψ] using
      translatedDifferenceInfimum_zero_nonneg
        (f := f) (g := g) α hg hPointwise
  rcases
      translatedDifferenceInfimum_zero_le_real
        (f := f) (g := g) α hf hg hPointwise hZeroDomDiffRi with
    ⟨r, hUpper⟩
  have hne_top : ψ ≠ (⊤ : EReal) := by
    intro hTop
    have hUpperTop := hUpper
    simp [ψ, hTop] at hUpperTop
  have hne_bot : ψ ≠ (⊥ : EReal) := by
    intro hBot
    have hNonnegBot := hNonneg
    simp [ψ, hBot] at hNonnegBot
  -- Finite upper and lower bounds identify the zero slice with a real number.
  refine ⟨ψ.toReal, ?_⟩
  simpa [ψ] using (EReal.coe_toReal (x := ψ) hne_top hne_bot).symm

/-- Pack the lifted balance generators into `Fin (n + 2)` coordinates,
placing the primal vector first, the vertical coordinate second-to-last, and the balance
coordinate last. -/
@[expose] public noncomputable def packedBalanceGenerators {n : ℕ}
    (α : ℝ) (f g : (Fin n → ℝ) → EReal) :
    Set (Fin (n + 2) → ℝ) :=
  (fun z : ℝ × (Fin n → ℝ) × ℝ =>
    prodLinearEquiv_append_coord (n := n + 1)
      (prodLinearEquiv_append_coord (n := n) (z.2.1, z.2.2), z.1)) ''
    balanceGenerators α f g

/-- The packed vector with base coordinates zero, height `-1`, and balance zero. -/
@[expose] public noncomputable def packedNegativeVertical {n : ℕ} :
    Fin (n + 2) → ℝ :=
  prodLinearEquiv_append_coord (n := n + 1)
    (prodLinearEquiv_append_coord (n := n) (0, (-1 : ℝ)), (0 : ℝ))

/-- Every admissible upper generator remains visible after packing the
lifted balance generators into `Fin (n + 2)` coordinates. -/
public lemma mem_packedBalanceGenerators_upper {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ}
    (hμ : f x ≤ (μ : EReal)) :
    prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)) ∈
      packedBalanceGenerators α f g := by
  -- Encode the already-available upper generator witness into the packed coordinates.
  refine ⟨(1, x, μ), ?_, rfl⟩
  exact
    mem_balanceGenerators_upper
      (α := α) (f := f) (g := g) (x := x) (μ := μ) hμ

/-- Every admissible lower generator remains visible after packing the
lifted balance generators into `Fin (n + 2)` coordinates. -/
public lemma mem_packedBalanceGenerators_lower {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal} {x : Fin n → ℝ}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    prodLinearEquiv_append_coord (n := n + 1)
        (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)) ∈
      packedBalanceGenerators α f g := by
  -- Encode the exact lower generator coming from the finite value of `g x`.
  refine ⟨(-1, -x, -(α + (g x).toReal)), ?_, rfl⟩
  exact
    mem_balanceGenerators_lower
      (α := α) (f := f) (g := g) (x := x) hx

/-- Inverting the two coordinate appends of a packed generator recovers a balance generator
in the original `(λ, x, μ)` coordinates. -/
public lemma decode_mem_balanceGenerators {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal} {y : Fin (n + 2) → ℝ}
    (hy : y ∈ packedBalanceGenerators α f g) :
    let q := (prodLinearEquiv_append_coord (n := n + 1)).symm y
    let p := (prodLinearEquiv_append_coord (n := n)).symm q.1
    (q.2, p.1, p.2) ∈ balanceGenerators α f g := by
  -- Unpack the image witness and then cancel the two coordinate-packing equivalences.
  rcases hy with ⟨z, hz, rfl⟩
  simp at hz ⊢
  simpa using hz

/-- The packed vector of height `-1` and zero base and balance coordinates is nonzero. -/
public lemma packedNegativeVertical_ne_zero {n : ℕ} :
    packedNegativeVertical (n := n) ≠ (0 : Fin (n + 2) → ℝ) := by
  intro hZero
  -- Decode the outer packing first, then decode the inner `(x, μ)` packing.
  have hOuter :
      prodLinearEquiv_append_coord (n := n) (0, (-1 : ℝ)) = (0 : Fin (n + 1) → ℝ) := by
    simpa [packedNegativeVertical] using
      congrArg ((prodLinearEquiv_append_coord (n := n + 1)).symm) hZero
  have hInner : ((0 : Fin n → ℝ), (-1 : ℝ)) = (0 : (Fin n → ℝ) × ℝ) := by
    simpa using congrArg ((prodLinearEquiv_append_coord (n := n)).symm) hOuter
  have hMinusOne : (-1 : ℝ) = 0 := by
    simpa using congrArg Prod.snd hInner
  norm_num at hMinusOne

/-- Every point of the raw convex cone hull of the packed balance generators is a
nonnegative combination of at most `n + 2` of those generators when `f` is proper convex. -/
public lemma exists_nonneg_sum_of_mem_packedBalanceHull {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {y : Fin (n + 2) → ℝ}
    (hy : y ∈
      (ConvexCone.hull ℝ
        (packedBalanceGenerators α f g) :
          Set (Fin (n + 2) → ℝ))) :
    ∃ k : ℕ, k ≤ n + 2 ∧
      ∃ v : Fin k → Fin (n + 2) → ℝ, ∃ c : Fin k → ℝ,
        (∀ i, v i ∈ packedBalanceGenerators α f g) ∧
          (∀ i, 0 ≤ c i) ∧
            y = ∑ i, c i • v i := by
  let T := packedBalanceGenerators α f g
  have hyPointed : y ∈ (PointedCone.hull ℝ T : Set (Fin (n + 2) → ℝ)) := by
    rw [← insert_zero_convexCone_hull_eq_pointedCone_hull]
    exact Set.mem_insert_of_mem 0 hy
  simpa only [Module.finrank_fin_fun] using Conic.exists_sum_smul_le_finrank_of_mem_hull hyPointed

open scoped Matrix in
section

/-- An affine minorant of the translated difference infimum that is nonnegative at
zero gives a common slope where the conjugate of `g` exceeds that of `f` by at least `α`,
provided `g` is proper convex. The minorant compares the two Fenchel integrands
on each displacement slice `u - v`. -/
public theorem exists_conjugateGap_of_sliceMinorant {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (ℓ : AffineMap ℝ (Fin n → ℝ) ℝ)
    (hMinorant :
      ∀ z : Fin n → ℝ, (ℓ z : EReal) ≤ translatedDifferenceInfimum α f g z)
    (hNonnegAtZero : 0 ≤ ℓ 0) :
    ∃ xStar : Fin n → ℝ,
      fenchelConjugate g xStar - fenchelConjugate f xStar ≥ (α : EReal) := by
  rcases affineMap_exists_dotProduct_sub (h := ℓ) with ⟨xStar, β, hrepr⟩
  have hβ_nonpos : β ≤ 0 := by
    -- Evaluate the affine representation at the origin to read off the intercept sign.
    have hZero : ℓ 0 = -β := by simpa using hrepr (0 : Fin n → ℝ)
    linarith
  rcases properConvexFunctionOn_exists_finite_point (n := n) (f := g) hg with ⟨v, gv, hgv⟩
  have hvG : v ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
    refine ⟨gv, ?_⟩
    rw [mem_epigraph_univ_iff]
    simpa [hgv]
  let μv : ℝ := v ⬝ᵥ xStar + β - α - gv
  have hFenchelF : fenchelConjugate f xStar ≤ (μv : EReal) := by
    -- Fix the lower slice at the finite point `v`; every admissible `u` then gives an affine
    -- upper bound on the Fenchel integrand of `f`.
    refine (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := xStar) (μ := μv)).2 ?_
    intro u
    by_cases huF : u ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
    · have hSliceUpper :
          translatedDifferenceInfimum α f g (u - v) ≤
            f u - ((α : EReal) + g v) := by
        simpa using
          translatedDifferenceInfimum_le_of_pair
            (α := α) (z := u - v) (u := u) (v := v) rfl huF hvG
      have hSliceMinor :
          (ℓ (u - v) : EReal) ≤ f u - ((α : EReal) + g v) :=
        le_trans (hMinorant (u - v)) hSliceUpper
      have hgv_ne_bot : g v ≠ (⊥ : EReal) := by
        simpa [hgv] using (EReal.coe_ne_bot gv)
      have hShifted_ne_bot : (α : EReal) + g v ≠ (⊥ : EReal) :=
        EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot α, hgv_ne_bot⟩
      have hfu_ne_top : f u ≠ (⊤ : EReal) :=
        mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) huF
      have hTranslate :
          (ℓ (u - v) : EReal) + ((α : EReal) + g v) ≤ f u :=
        (EReal.le_sub_iff_add_le
          (Or.inl hShifted_ne_bot)
          (Or.inr hfu_ne_top)).1 hSliceMinor
      have hRewrite :
          (((u ⬝ᵥ xStar - μv : ℝ) : EReal)) =
            (ℓ (u - v) : EReal) + ((α : EReal) + g v) := by
        calc
          (((u ⬝ᵥ xStar - μv : ℝ) : EReal))
              = ((u ⬝ᵥ xStar - v ⬝ᵥ xStar - β + α + gv : ℝ) : EReal) := by
                  congr 1
                  dsimp [μv]
                  ring
          _ = ((((u - v) ⬝ᵥ xStar - β + α + gv : ℝ) : EReal)) := by
                  congr 1
                  simp [dotProduct_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          _ = (ℓ (u - v) : EReal) + ((α : EReal) + g v) := by
                  rw [hrepr (u - v), hgv]
                  simp [EReal.coe_add, add_assoc]
      simpa [hRewrite] using hTranslate
    · have hfu_top : f u = (⊤ : EReal) := by
        by_contra hfu_ne_top
        apply huF
        rw [effectiveDomain_eq]
        exact ⟨by simp, lt_top_iff_ne_top.mpr hfu_ne_top⟩
      simp [hfu_top]
  have hGapAtV :
      ((α - β : ℝ) : EReal) ≤
        (((v ⬝ᵥ xStar : ℝ) : EReal) - g v) - fenchelConjugate f xStar := by
    have hAdd :
        ((α - β : ℝ) : EReal) + fenchelConjugate f xStar ≤
          (((v ⬝ᵥ xStar : ℝ) : EReal) - g v) := by
      calc
        ((α - β : ℝ) : EReal) + fenchelConjugate f xStar
            ≤ ((α - β : ℝ) : EReal) + (μv : EReal) := by
                simpa [add_assoc, add_left_comm, add_comm] using
                  add_le_add_right hFenchelF (((α - β : ℝ) : EReal))
        _ = (((v ⬝ᵥ xStar : ℝ) : EReal) - g v) := by
              calc
                ((α - β : ℝ) : EReal) + (μv : EReal)
                    = ((α - β + μv : ℝ) : EReal) := by simp [EReal.coe_add]
                _ = ((v ⬝ᵥ xStar - gv : ℝ) : EReal) := by
                      congr 1
                      dsimp [μv]
                      ring
                _ = (((v ⬝ᵥ xStar : ℝ) : EReal) - (gv : EReal)) := by simp
                _ = (((v ⬝ᵥ xStar : ℝ) : EReal) - g v) := by rw [hgv]
    have hGapTerm_eq :
        (((v ⬝ᵥ xStar : ℝ) : EReal) - g v) = ((v ⬝ᵥ xStar - gv : ℝ) : EReal) := by
      rw [hgv]
      simp
    have hAddReal :
        ((α - β : ℝ) : EReal) + fenchelConjugate f xStar ≤
          ((v ⬝ᵥ xStar - gv : ℝ) : EReal) := by
      simpa [hGapTerm_eq] using hAdd
    have hRealGap_ne_bot :
        (((v ⬝ᵥ xStar : ℝ) : EReal) - (gv : EReal)) ≠ (⊥ : EReal) := by
      simpa [EReal.coe_sub] using (EReal.coe_ne_bot (v ⬝ᵥ xStar - gv))
    have hRealGap_ne_top :
        (((v ⬝ᵥ xStar : ℝ) : EReal) - (gv : EReal)) ≠ (⊤ : EReal) := by
      simpa [EReal.coe_sub] using (EReal.coe_ne_top (v ⬝ᵥ xStar - gv))
    have hGapReal :
        ((α - β : ℝ) : EReal) ≤
          ((v ⬝ᵥ xStar - gv : ℝ) : EReal) - fenchelConjugate f xStar := by
      exact
        (EReal.le_sub_iff_add_le
          (Or.inr hRealGap_ne_bot)
          (Or.inr hRealGap_ne_top)).2 hAddReal
    simpa [hGapTerm_eq] using hGapReal
  have hFenchelG :
      (((v ⬝ᵥ xStar : ℝ) : EReal) - g v) ≤ fenchelConjugate g xStar := by
    -- The point `v` itself is one admissible term in the defining supremum of `g*`.
    unfold fenchelConjugate
    exact le_sSup ⟨v, rfl⟩
  have hGap :
      ((α - β : ℝ) : EReal) ≤
        fenchelConjugate g xStar - fenchelConjugate f xStar := by
    exact le_trans hGapAtV (EReal.sub_le_sub hFenchelG le_rfl)
  have hAlpha :
      (α : EReal) ≤ ((α - β : ℝ) : EReal) := by
    exact_mod_cast (by linarith)
  exact ⟨xStar, le_trans hAlpha hGap⟩

/-- The packed balance generators are nonempty when `f` is proper convex,
since a finite epigraph point of `f` supplies an upper generator. -/
public theorem packedBalanceGenerators_nonempty {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (packedBalanceGenerators α f g).Nonempty := by
  exact (balanceGenerators_nonempty (g := g) α hf).image _

/-- For proper convex functions whose effective domains have a common relative-interior
point, exclusion of the negative vertical vector from the raw packed balance cone hull
gives separating coefficients with strictly negative height coefficient. The coefficients
bound the upper epigraph and the reflected shifted graph on the lower effective domain. -/
public theorem exists_packedBalanceSeparator {n : ℕ}
    (α : ℝ) {f g : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)))
    (hNotMem :
      packedNegativeVertical (n := n) ∉
        (ConvexCone.hull ℝ
          (packedBalanceGenerators α f g) :
          Set (Fin (n + 2) → ℝ))) :
    ∃ a : ℝ, ∃ b : Fin n → ℝ, ∃ t : ℝ,
      t < 0 ∧
        (∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
          a + x ⬝ᵥ b + t * μ ≤ 0) ∧
        (∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
          -a - x ⬝ᵥ b + t * (-(α + (g x).toReal)) ≤ 0) := by
  let S : Set (Fin (n + 2) → ℝ) := packedBalanceGenerators α f g
  let K : Set (Fin (n + 2) → ℝ) := (ConvexCone.hull ℝ S : Set (Fin (n + 2) → ℝ))
  have hSne : S.Nonempty :=
    packedBalanceGenerators_nonempty
      (α := α) (f := f) (g := g) hf
  have hKne : K.Nonempty := by
    rcases hSne with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simpa [K] using (ConvexCone.subset_hull (R := ℝ) (s := S) hy)
  have hKconv : Convex ℝ K := by
    simpa [K] using (ConvexCone.hull ℝ S).convex
  have hKcone : IsConeSet (n + 2) K := by
    intro y hy s hs
    simpa [K] using (ConvexCone.hull ℝ S).smul_mem hs hy
  obtain ⟨H, hsep, hOrigin⟩ :=
    exists_properSeparation_through_origin_of_isConeSet (n + 2)
      {packedNegativeVertical (n := n)} K (Set.singleton_nonempty _) hKne (Or.inr hKcone)
      (cor11_5_2_exists_hyperplaneSeparatesProperly_point hKne hKconv hNotMem)
  rcases hyperplaneSeparatesProperly_oriented (n + 2) H
      {packedNegativeVertical (n := n)} K hsep with
    ⟨w, β, _hw0, hH, hForbidden_ge, hKleβ, hproper⟩
  have hβ0 : β = 0 := by
    have hzero : (0 : ℝ) = β := by simpa [hH] using hOrigin
    exact hzero.symm
  have hKle : ∀ y ∈ K, dotProduct y w ≤ 0 := by
    simpa only [hβ0] using hKleβ
  let q : (Fin (n + 1) → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n + 1)).symm w
  let p : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm q.1
  have hdotPacked :
      ∀ (lam : ℝ) (x : Fin n → ℝ) (μ : ℝ),
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            w =
          x ⬝ᵥ p.1 + μ * p.2 + lam * q.2 := by
    intro lam x μ
    calc
      dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
          w
          =
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            (prodLinearEquiv_append_coord (n := n + 1) q) := by
              simp [q]
      _ =
        dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 + lam * q.2 := by
          simpa [q] using
            dotProduct_prodLinearEquiv_append_coord
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam) q
      _ = x ⬝ᵥ p.1 + μ * p.2 + lam * q.2 := by
          have hInner :
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 =
                x ⬝ᵥ p.1 + μ * p.2 := by
            calc
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1
                  =
                dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ))
                  (prodLinearEquiv_append_coord (n := n) p) := by
                    simp [p]
              _ = x ⬝ᵥ p.1 + μ * p.2 := by
                  simpa [p] using
                    dotProduct_prodLinearEquiv_append_coord (x, μ) p
          rw [hInner]
  have hGeneratorLe :
      ∀ y ∈ S, dotProduct y w ≤ 0 := by
    intro y hy
    exact hKle y (by simpa [K] using (ConvexCone.subset_hull (R := ℝ) (s := S) hy))
  have hDotForbidden :
      dotProduct (packedNegativeVertical (n := n)) w = -p.2 := by
    simpa [packedNegativeVertical, hdotPacked, p, q]
      using hdotPacked (0 : ℝ) 0 (-1 : ℝ)
  have htle : p.2 ≤ 0 := by
    have hNonneg := hForbidden_ge (packedNegativeVertical (n := n)) (by simp)
    rw [hβ0, hDotForbidden] at hNonneg
    linarith
  have htneg : p.2 < 0 := by
    by_contra hNotNeg
    have ht0 : p.2 = 0 := le_antisymm htle (not_lt.mp hNotNeg)
    let domF : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
    let domG : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) g
    rcases hri with ⟨x0, hx0F_ri, hx0G_ri⟩
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hx0F_ri hx0G_ri
    have hx0F : x0 ∈ domF := intrinsicInterior_subset hx0F_ri
    have hx0G : x0 ∈ domG := intrinsicInterior_subset hx0G_ri
    have hdomF_conv : Convex ℝ domF :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hf.1
    have hdomG_conv : Convex ℝ domG :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hg.1
    have hUpperDomF : ∀ {x : Fin n → ℝ}, x ∈ domF → q.2 + x ⬝ᵥ p.1 ≤ 0 := by
      intro x hxF
      have hfx_ne_top : f x ≠ (⊤ : EReal) :=
        mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxF
      have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
      let μ : ℝ := (f x).toReal
      have hμ_eq : f x = (μ : EReal) := by
        simpa [μ] using (EReal.coe_toReal (x := f x) hfx_ne_top hfx_ne_bot).symm
      have hy :
          prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)) ∈ S :=
        mem_packedBalanceGenerators_upper
          (α := α) (f := f) (g := g) (x := x) (μ := μ) (by simpa [hμ_eq])
      have hyLe : dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)))
            w ≤ 0 :=
        hGeneratorLe _ hy
      rw [hdotPacked (1 : ℝ) x μ, ht0] at hyLe
      simpa [mul_comm, add_assoc, add_left_comm, add_comm] using hyLe
    have hLowerDomG : ∀ {x : Fin n → ℝ}, x ∈ domG → 0 ≤ q.2 + x ⬝ᵥ p.1 := by
      intro x hxG
      have hy :
          prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)) ∈ S :=
        mem_packedBalanceGenerators_lower
          (α := α) (f := f) (g := g) (x := x) hxG
      have hyLe : dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)))
            w ≤ 0 :=
        hGeneratorLe _ hy
      rw [hdotPacked (-1 : ℝ) (-x) (-(α + (g x).toReal)), ht0] at hyLe
      rw [neg_dotProduct, neg_one_mul] at hyLe
      linarith
    have hx0Eq : x0 ⬝ᵥ p.1 = -q.2 := by
      have hx0Upper : q.2 + x0 ⬝ᵥ p.1 ≤ 0 := hUpperDomF hx0F
      have hx0Lower : 0 ≤ q.2 + x0 ⬝ᵥ p.1 := hLowerDomG hx0G
      linarith
    let Hdom : Set (Fin n → ℝ) := {x : Fin n → ℝ | x ⬝ᵥ p.1 = -q.2}
    have hx0Hdom : x0 ∈ Hdom := by
      simp [Hdom, hx0Eq]
    have hDomF_subset_Hdom : domF ⊆ Hdom := by
      by_cases hb : p.1 = 0
      · intro x hxF
        have hEq0 : q.2 = 0 := by
          simpa [hb] using hx0Eq
        simp [Hdom, hb, hEq0]
      · by_contra hNotSubset
        have hSupport :
            Rockafellar.IsSupportingHyperplane n domF Hdom := by
          refine ⟨p.1, -q.2, hb, rfl, ?_, ?_⟩
          · intro x hxF
            have hxLe : q.2 + x ⬝ᵥ p.1 ≤ 0 := hUpperDomF hxF
            linarith
          · exact ⟨x0, hx0F, by simpa [Hdom] using hx0Hdom⟩
        have hExists :
            ∃ H0, IsNontrivialSupportingHyperplane n domF H0 ∧ ({x0} : Set (Fin n → ℝ)) ⊆ H0 := by
          refine ⟨Hdom, ⟨hSupport, hNotSubset⟩, ?_⟩
          intro x hx
          simpa using (Set.mem_singleton_iff.mp hx ▸ hx0Hdom)
        have hiff :=
          IsNontrivialSupportingHyperplane.exists_containing_iff_disjoint_intrinsicInterior
            (n := n) domF ({x0} : Set (Fin n → ℝ)) hdomF_conv (Set.singleton_nonempty x0)
            (convex_singleton x0) (by simp [hx0F])
        have hdisj : Disjoint ({x0} : Set (Fin n → ℝ)) (intrinsicInterior ℝ domF) :=
          hiff.1 hExists
        have hdisj_raw :
            Disjoint ({x0} : Set (Fin n → ℝ))
              (intrinsicInterior ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) := by
          exact (by
            dsimp [domF] at hdisj
            exact hdisj)
        exact (Set.disjoint_singleton_left.mp hdisj_raw) hx0F_ri
    have hDomG_subset_Hdom : domG ⊆ Hdom := by
      by_cases hb : p.1 = 0
      · intro x hxG
        have hEq0 : q.2 = 0 := by
          simpa [hb] using hx0Eq
        simp [Hdom, hb, hEq0]
      · by_contra hNotSubset
        have hSupport :
            Rockafellar.IsSupportingHyperplane n domG Hdom := by
          refine ⟨-p.1, q.2, by simpa using neg_ne_zero.mpr hb, ?_, ?_, ?_⟩
          · ext x
            constructor <;> intro hx <;> simp [Hdom] at hx ⊢ <;> linarith
          · intro x hxG
            have hxLe : 0 ≤ q.2 + x ⬝ᵥ p.1 := hLowerDomG hxG
            have : x ⬝ᵥ (-p.1) ≤ q.2 := by
              simpa [neg_dotProduct] using (show -(x ⬝ᵥ p.1) ≤ q.2 by linarith)
            exact this
          · refine ⟨x0, hx0G, ?_⟩
            have : -(x0 ⬝ᵥ p.1) = q.2 := by
              linarith [hx0Eq]
            simpa [neg_dotProduct] using this
        have hExists :
            ∃ H0, IsNontrivialSupportingHyperplane n domG H0 ∧ ({x0} : Set (Fin n → ℝ)) ⊆ H0 := by
          refine ⟨Hdom, ⟨hSupport, hNotSubset⟩, ?_⟩
          intro x hx
          simpa using (Set.mem_singleton_iff.mp hx ▸ hx0Hdom)
        have hiff :=
          IsNontrivialSupportingHyperplane.exists_containing_iff_disjoint_intrinsicInterior
            (n := n) domG ({x0} : Set (Fin n → ℝ)) hdomG_conv (Set.singleton_nonempty x0)
            (convex_singleton x0) (by simp [hx0G])
        have hdisj : Disjoint ({x0} : Set (Fin n → ℝ)) (intrinsicInterior ℝ domG) :=
          hiff.1 hExists
        have hdisj_raw :
            Disjoint ({x0} : Set (Fin n → ℝ))
              (intrinsicInterior ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) := by
          exact (by
            dsimp [domG] at hdisj
            exact hdisj)
        exact (Set.disjoint_singleton_left.mp hdisj_raw) hx0G_ri
    have hDotEqZeroOnGenerators : ∀ y ∈ S, dotProduct y w = 0 := by
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      rcases hz with ⟨x, μ, rfl, hμ⟩ | ⟨x, hxG, rfl⟩
      · have hxF : x ∈ domF := by
          refine ⟨μ, ?_⟩
          rw [mem_epigraph_univ_iff]
          exact hμ
        have hxHdom : x ∈ Hdom := hDomF_subset_Hdom hxF
        rw [hdotPacked (1 : ℝ) x μ, ht0]
        have hxEq' : x ⬝ᵥ p.1 = -q.2 := by
          simpa [Hdom] using hxHdom
        linarith
      · have hxHdom : x ∈ Hdom := hDomG_subset_Hdom hxG
        rw [hdotPacked (-1 : ℝ) (-x) (-(α + (g x).toReal)), ht0]
        rw [neg_dotProduct, neg_one_mul]
        have hxEq' : x ⬝ᵥ p.1 = -q.2 := by
          simpa [Hdom] using hxHdom
        linarith
    have hDotEqZeroOnK : ∀ y ∈ K, dotProduct y w = 0 := by
      intro y hyK
      rcases exists_nonneg_sum_of_mem_packedBalanceHull α hf hyK with
        ⟨k, _hk, v, c, hv, _hc, hyEq⟩
      have hsum :
          dotProduct (∑ j, c j • v j) w = ∑ j, c j * dotProduct (v j) w := by
        calc
          dotProduct (∑ j, c j • v j) w = ∑ j, dotProduct (c j • v j) w := by
            simpa using
              (sum_dotProduct (s := (Finset.univ : Finset (Fin k)))
                (u := fun j => c j • v j) (v := w))
          _ = ∑ j, c j * dotProduct (v j) w := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [dotProduct_smul, smul_eq_mul]
      calc
        dotProduct y w = dotProduct (∑ j, c j • v j) w := by simpa [hyEq]
        _ = ∑ j, c j * dotProduct (v j) w := hsum
        _ = 0 := by
              refine Finset.sum_eq_zero ?_
              intro j hj
              simp [hDotEqZeroOnGenerators (v j) (hv j)]
    have hForbidden_subset_H : ({packedNegativeVertical (n := n)} :
        Set (Fin (n + 2) → ℝ)) ⊆ H := by
      intro y hy
      have hyEq :
          y = packedNegativeVertical (n := n) := by
        simpa using hy
      simp [hyEq, hH, hβ0, hDotForbidden, ht0]
    have hK_subset_H : K ⊆ H := by
      intro y hyK
      rw [hH, hβ0]
      exact hDotEqZeroOnK y hyK
    exact hproper ⟨hForbidden_subset_H, hK_subset_H⟩
  refine ⟨q.2, p.1, p.2, htneg, ?_, ?_⟩
  · intro x μ hμ
    -- Evaluate the containing half-space on the encoded upper generator.
    have hy :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)) ∈ S :=
      mem_packedBalanceGenerators_upper
        (α := α) (f := f) (g := g) (x := x) (μ := μ) hμ
    have hyLe : dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), (1 : ℝ)))
          w ≤ 0 :=
      hGeneratorLe _ hy
    rw [hdotPacked (1 : ℝ) x μ] at hyLe
    rw [one_mul, mul_comm μ p.2] at hyLe
    linarith
  · intro x hx
    -- Evaluate the containing half-space on the reflected shifted graph.
    have hy :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)) ∈ S :=
      mem_packedBalanceGenerators_lower
        (α := α) (f := f) (g := g) (x := x) hx
    have hyLe : dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-x, -(α + (g x).toReal)), (-1 : ℝ)))
          w ≤ 0 :=
      hGeneratorLe _ hy
    rw [hdotPacked (-1 : ℝ) (-x) (-(α + (g x).toReal))] at hyLe
    rw [neg_dotProduct, neg_one_mul, mul_comm (-(α + (g x).toReal)) p.2] at hyLe
    linarith

/-- The two generator inequalities with `t < 0` give the affine map
`x ↦ -(a + x ⬝ᵥ b) / t`, which majorizes `α + g` on the effective domain of `g`
and minorizes `f` everywhere. -/
public theorem exists_affineSandwich_of_separatorCoeffs {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {a : ℝ} {b : Fin n → ℝ} {t : ℝ} (ht : t < 0)
    (hUpper : ∀ {x : Fin n → ℝ} {μ : ℝ}, f x ≤ (μ : EReal) →
      a + x ⬝ᵥ b + t * μ ≤ 0)
    (hLower : ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
      -a - x ⬝ᵥ b + t * (-(α + (g x).toReal)) ≤ 0) :
    ∃ h : AffineMap ℝ (Fin n → ℝ) ℝ,
      (∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
        (α : EReal) + g x ≤ (h x : EReal)) ∧
        (∀ x : Fin n → ℝ, (h x : EReal) ≤ f x) := by
  let hAff : AffineMap ℝ (Fin n → ℝ) ℝ :=
    (((-1 / t : ℝ) • dotProductLinear n b).toAffineMap) -
      AffineMap.const ℝ (Fin n → ℝ) (a / t)
  have hAff_repr :
      ∀ x : Fin n → ℝ, hAff x = -(a + x ⬝ᵥ b) / t := by
    intro x
    simp [hAff, dotProductLinear, div_eq_mul_inv, sub_eq_add_neg]
    ring
  refine ⟨hAff, ?_, ?_⟩
  · intro x hx
    -- On `dom g`, choose the exact real lower slice and divide the separator inequality by `t < 0`.
    have hgx_ne_top : g x ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hx
    have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
    let gx : ℝ := (g x).toReal
    have hgx_eq : g x = (gx : EReal) := by
      simpa [gx] using (EReal.coe_toReal (x := g x) hgx_ne_top hgx_ne_bot).symm
    let s : ℝ := α + gx
    have hs_eq : (α : EReal) + g x = (s : EReal) := by
      simp [s, hgx_eq, EReal.coe_add]
    have hSlice : -a - x ⬝ᵥ b + t * (-s) ≤ 0 := by
      -- The repaired lower generator already uses the exact finite slice on `dom g`.
      simpa [s, gx] using hLower (x := x) hx
    have hNumerator : -(a + x ⬝ᵥ b) ≤ s * t := by
      have hSlice' : -a - x ⬝ᵥ b - t * s ≤ 0 := by
        simpa [mul_comm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hSlice
      linarith
    have hReal : s ≤ hAff x := by
      rw [hAff_repr x]
      exact (le_div_iff_of_neg ht).2 (by simpa [mul_comm] using hNumerator)
    have hCoe : ((s : ℝ) : EReal) ≤ (hAff x : EReal) := by
      exact_mod_cast hReal
    calc
      (α : EReal) + g x = (s : EReal) := hs_eq
      _ ≤ (hAff x : EReal) := hCoe
  · intro x
    -- For `f x < ⊤`, choose the exact real upper slice; if `f x = ⊤`, the upper sandwich is trivial.
    by_cases hfx_top : f x = (⊤ : EReal)
    · simpa [hfx_top]
    · have hfx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
      let μ : ℝ := (f x).toReal
      have hμ_eq : f x = (μ : EReal) := by
        simpa [μ] using (EReal.coe_toReal (x := f x) hfx_top hfx_ne_bot).symm
      have hSlice : a + x ⬝ᵥ b + t * μ ≤ 0 := by
        exact hUpper (x := x) (μ := μ) (by simpa [hμ_eq])
      have hNumerator : μ * t ≤ -(a + x ⬝ᵥ b) := by
        have hSlice' : a + x ⬝ᵥ b + μ * t ≤ 0 := by
          simpa [mul_comm, add_assoc, add_left_comm, add_comm] using hSlice
        linarith
      have hReal : hAff x ≤ μ := by
        rw [hAff_repr x]
        exact (div_le_iff_of_neg ht).2 hNumerator
      have hCoe : (hAff x : EReal) ≤ (μ : EReal) := by
        exact_mod_cast hReal
      calc
        (hAff x : EReal) ≤ (μ : EReal) := hCoe
        _ = f x := hμ_eq.symm

/-- If `x ↦ x ⬝ᵥ xStar - β` majorizes `α + g` on the effective domain of a proper
convex function `g`, its conjugate at `xStar` is bounded below by `α + β`. -/
public theorem le_conjugate_of_shift_le_affine {n : ℕ}
    {g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (α : ℝ) (h : AffineMap ℝ (Fin n → ℝ) ℝ)
    {xStar : Fin n → ℝ} {β : ℝ}
    (hrepr : ∀ x : Fin n → ℝ, h x = x ⬝ᵥ xStar - β)
    (hLower : ∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
      (α : EReal) + g x ≤ (h x : EReal)) :
    ((α + β : ℝ) : EReal) ≤ fenchelConjugate g xStar := by
  -- Choose a point where `g` is finite so the domain-restricted lower bound applies.
  obtain ⟨x0, r0, hx0Val⟩ :=
    properConvexFunctionOn_exists_finite_point (n := n) (f := g) hg
  have hx0Dom : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
    refine ⟨r0, ?_⟩
    rw [mem_epigraph_univ_iff]
    simpa [hx0Val]
  have hgx0_ne_bot : g x0 ≠ (⊥ : EReal) := hg.2.2 x0 (by simp)
  have hgx0_ne_top : g x0 ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hx0Dom
  -- Rewrite the affine lower bound at `x₀` into the dot-product form that feeds the conjugate.
  have hLowerAtX0 :
      (α : EReal) + g x0 ≤ (((x0 ⬝ᵥ xStar : ℝ) : EReal) - (β : EReal)) := by
    simpa [hrepr x0, sub_eq_add_neg, EReal.coe_add, add_assoc, add_left_comm, add_comm] using
      hLower x0 hx0Dom
  -- Move `β` to the left-hand side so the target becomes a single-point conjugate estimate.
  have hShifted :
      (((α + β : ℝ) : EReal) + g x0) ≤ ((x0 ⬝ᵥ xStar : ℝ) : EReal) := by
    have hβ :
        ((α : EReal) + g x0) + (β : EReal) ≤ ((x0 ⬝ᵥ xStar : ℝ) : EReal) :=
      (EReal.le_sub_iff_add_le
        (Or.inl (by simp))
        (Or.inl (by simp))).1 hLowerAtX0
    simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hβ
  -- Convert the pointwise inequality into the corresponding lower bound on `g* xStar`.
  have hPoint :
      ((α + β : ℝ) : EReal) ≤ ((x0 ⬝ᵥ xStar : ℝ) : EReal) - g x0 := by
    exact
      (EReal.le_sub_iff_add_le
        (Or.inl hgx0_ne_bot)
        (Or.inl hgx0_ne_top)).2 hShifted
  have hTermLe :
      (((x0 ⬝ᵥ xStar : ℝ) : EReal) - g x0) ≤ fenchelConjugate g xStar := by
    unfold fenchelConjugate
    exact le_sSup ⟨x0, rfl⟩
  exact le_trans hPoint hTermLe

/-- An affine majorant of `α + g` on the effective domain of proper convex `g`
that minorizes `f` everywhere gives a common slope where the conjugate of `g` exceeds
that of `f` by at least `α`. -/
public theorem exists_conjugateGap_of_affineSandwich {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (α : ℝ) (h : AffineMap ℝ (Fin n → ℝ) ℝ)
    (hLower : ∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g,
      (α : EReal) + g x ≤ (h x : EReal))
    (hUpper : ∀ x : Fin n → ℝ, (h x : EReal) ≤ f x) :
    ∃ xStar : Fin n → ℝ, fenchelConjugate g xStar - fenchelConjugate f xStar ≥ (α : EReal) := by
  rcases affineMap_exists_dotProduct_sub (h := h) with ⟨xStar, β, hrepr⟩
  refine ⟨xStar, ?_⟩
  -- Convert the upper sandwich inequality into the usual conjugate upper bound for `f*`.
  have hF :
      fenchelConjugate f xStar ≤ (β : EReal) :=
    (fenchelConjugate_le_coe_iff_affine_le n f xStar β).2 (fun x => by
      simpa [hrepr x] using hUpper x)
  -- Convert the lower sandwich inequality into the corresponding conjugate lower bound for `g*`.
  have hG :
      ((α + β : ℝ) : EReal) ≤ fenchelConjugate g xStar :=
    le_conjugate_of_shift_le_affine
      (n := n) (g := g) hg α h hrepr hLower
  -- Rearranging the two conjugate estimates leaves the desired dual gap `α`.
  have hGapToBeta :
      (α : EReal) ≤ fenchelConjugate g xStar - (β : EReal) := by
    have hb1 :
        ((β : ℝ) : EReal) ≠ ⊥ ∨ fenchelConjugate g xStar ≠ ⊥ :=
      Or.inl (by simp)
    have hb2 :
        ((β : ℝ) : EReal) ≠ ⊤ ∨ fenchelConjugate g xStar ≠ ⊤ :=
      Or.inl (by simp)
    exact
      (EReal.le_sub_iff_add_le hb1 hb2).2
        (by simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hG)
  have hBetaToF :
      fenchelConjugate g xStar - (β : EReal) ≤
        fenchelConjugate g xStar - fenchelConjugate f xStar := by
    -- Making the subtrahend smaller can only increase the extended-real difference.
    exact EReal.sub_le_sub le_rfl hF
  exact le_trans hGapToBeta hBetaToF

/-- For proper convex functions `f` and `g`, a real pointwise lower bound `α ≤ f - g`
yields a dual vector where `α ≤ g* - f*`. The statement includes the relative-interior
qualification on the difference of the effective domains. -/
public theorem exists_conjugateGap_of_le_sub {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwise : ∀ x : Fin n → ℝ, (α : EReal) ≤ f x - g x)
    (_hZeroDomDiffRi :
      (0 : Fin n → ℝ) ∈
        euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f -
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    ∃ xStar : Fin n → ℝ,
      fenchelConjugate g xStar - fenchelConjugate f xStar ≥ (α : EReal) := by
  -- First rewrite the primal lower bound into the global shifted inequality `g + α ≤ f`.
  have hShiftedAll : ∀ x : Fin n → ℝ, (α : EReal) + g x ≤ f x := by
    intro x
    by_cases hgx_top : g x = (⊤ : EReal)
    · exfalso
      have : (α : EReal) ≤ (⊥ : EReal) := by
        simpa [hgx_top, EReal.sub_top] using hPointwise x
      simpa using this
    · have hxDom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
        rw [effectiveDomain_eq]
        exact ⟨by simp, (lt_top_iff_ne_top).2 hgx_top⟩
      exact
        shift_add_le_of_le_sub_on_effectiveDomain
          (f := f) (g := g) α hg hPointwise hxDom
  let gShift : (Fin n → ℝ) → EReal := fun x => g x + (α : EReal)
  have hShiftedOrder : gShift ≤ f := by
    intro x
    simpa [gShift, add_comm] using hShiftedAll x
  -- Antitonicity of Fenchel conjugation turns the pointwise primal order into a dual upper bound.
  have hConjugateUpper :
      ∀ xStar : Fin n → ℝ,
        fenchelConjugate f xStar ≤ fenchelConjugate g xStar - (α : EReal) := by
    intro xStar
    calc
      fenchelConjugate f xStar ≤ fenchelConjugate gShift xStar :=
        (fenchelConjugate_antitone n) hShiftedOrder xStar
      _ = fenchelConjugate g xStar - (α : EReal) := by
        simpa [gShift] using
          congrFun (fenchelConjugate_add_const g α) xStar
  -- Properness of `g*` supplies one dual point where `g*` has a finite real value.
  have hgStar :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate g) :=
    proper_fenchelConjugate_of_proper (n := n) (f := g) hg
  obtain ⟨xStar, r, hxStarFin⟩ :=
    properConvexFunctionOn_exists_finite_point (n := n) (f := fenchelConjugate g) hgStar
  refine ⟨xStar, ?_⟩
  -- Specialize the dual upper bound at that finite dual point.
  have hAtWitness :
      fenchelConjugate f xStar ≤ fenchelConjugate g xStar - (α : EReal) :=
    hConjugateUpper xStar
  have hfStar :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f) :=
    proper_fenchelConjugate_of_proper (n := n) (f := f) hf
  have hfStar_ne_bot : fenchelConjugate f xStar ≠ (⊥ : EReal) := hfStar.2.2 xStar (by simp)
  have hfStar_ne_top : fenchelConjugate f xStar ≠ (⊤ : EReal) := by
    have hUpperFinite :
        fenchelConjugate f xStar ≤ ((r - α : ℝ) : EReal) := by
      simpa [hxStarFin] using hAtWitness
    intro htop
    have hleTop : (⊤ : EReal) ≤ ((r - α : ℝ) : EReal) := by
      simpa [htop] using hUpperFinite
    have hEq : (((r - α : ℝ) : EReal)) = (⊤ : EReal) := by
      simpa using hleTop
    exact (EReal.coe_ne_top (r - α)) hEq
  have hAdd :
      (α : EReal) + fenchelConjugate f xStar ≤ fenchelConjugate g xStar := by
    have :
        fenchelConjugate f xStar + (α : EReal) ≤ fenchelConjugate g xStar :=
      (EReal.le_sub_iff_add_le (Or.inl (by simp)) (Or.inl (by simp))).1 hAtWitness
    simpa [add_comm] using this
  -- Move `f* xStar` back to the right to obtain the required dual gap.
  exact
    (EReal.le_sub_iff_add_le (Or.inl hfStar_ne_bot) (Or.inl hfStar_ne_top)).2 hAdd

end

/-- For proper convex functions with intersecting relative interiors of their effective domains,
the conjugate gap `g* - f*` at some dual vector is at least the finite infimum of the raw
difference `f - g`. -/
public lemma exists_conjugateGap_of_iInf_sub_eq {n : ℕ}
    (f g : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)))
    (α : ℝ)
    (hα : iInf (fun x => f x - g x) = (α : EReal)) :
    ∃ xStar : Fin n → ℝ, fenchelConjugate g xStar - fenchelConjugate f xStar ≥ (α : EReal) := by
  exact exists_conjugateGap_of_le_sub α hf hg (le_sub_of_iInf_sub_eq f g α hα)
    (zero_mem_relativeInterior_effectiveDomain_sub hf hg hri)

open scoped Classical in
/-- The primal difference `f - g` on the common effective domain, extended by `⊤` elsewhere
so that the global infimum restricts to the common domain. -/
@[expose, reducible] public noncomputable def commonDomainDifference {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fun x =>
    if x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) g then
      f x - g x
    else
      (⊤ : EReal)

/-- A finite infimum of the guarded primal difference bounds `f - g` from below at each
point of the common effective domain. -/
public lemma le_sub_of_iInf_commonDomainDifference_eq {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) (α : ℝ)
    (hα : iInf (commonDomainDifference f g) = (α : EReal))
    {x : Fin n → ℝ}
    (hx :
      x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) :
    (α : EReal) ≤ f x - g x := by
  rw [← hα]
  simpa [commonDomainDifference, hx] using iInf_le (commonDomainDifference f g) x

/-- A point in `ri (dom f) ∩ dom g` in standard coordinates gives a point in
`dom g ∩ ri (dom f)` after transport to Euclidean space. -/
public lemma nonempty_preimage_dom_inter_ri_of_qualification {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    Set.Nonempty
      ((((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
        ∩
        euclideanRelativeInterior n
          (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))) := by
  obtain ⟨x, hxF, hxG⟩ := hri
  apply (EuclideanSpace.nonempty_inter_relativeInterior_iff
    (effectiveDomain Set.univ g) (effectiveDomain Set.univ f)).2
  exact ⟨x, hxG, mem_euclideanRelativeInterior_fin_iff.mp hxF⟩

/-- If `g` is proper convex and its Euclidean effective domain meets the relative interior
of the Euclidean effective domain of `f`, the Euclidean effective domain of `g` has nonempty
relative interior. -/
public lemma nonempty_ri_preimage_dom_of_mixed_qualification {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hMixedWitness :
      Set.Nonempty
        ((((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
          ∩
          euclideanRelativeInterior n
            (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)))) :
    Set.Nonempty
      (euclideanRelativeInterior n
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))) := by
  have hc := (effectiveDomain_convex (S := Set.univ) (f := g) hg.1).linear_preimage
    (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).toLinearMap
  apply euclideanRelativeInterior_nonempty_of_convex_of_nonempty hc
  obtain ⟨x, hx, _⟩ := hMixedWitness
  exact ⟨x, hx⟩

/-- A mixed Euclidean domain witness supplies a point in the relative interior of the right
effective domain. -/
private lemma nonempty_ri_preimage_dom_right {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (_hg_poly : IsPolyhedralConvexFunction n g)
    (_hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (_hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hMixedWitness :
      Set.Nonempty
        ((((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
          ∩
          euclideanRelativeInterior n
            (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)))) :
    Set.Nonempty
      (euclideanRelativeInterior n
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))) := by
  obtain ⟨x, _, hx⟩ := hMixedWitness
  exact ⟨x, hx⟩

/-- A Euclidean relative-interior point of an effective domain gives a relative-interior
point in standard coordinates. -/
private lemma nonempty_riFin_of_nonempty_riPreimage {n : ℕ}
    {h : (Fin n → ℝ) → EReal}
    (hriPreimage :
      Set.Nonempty
        (euclideanRelativeInterior n
          (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) h)))) :
    Set.Nonempty
      (euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h)) := by
  rcases hriPreimage with ⟨xE, hxE⟩
  let x : Fin n → ℝ := xE
  have hpreimage :
      (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) h)) =
        ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm ''
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) := by
    ext y
    constructor
    · intro hy
      exact ⟨y.ofLp, hy, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [Set.mem_preimage]
  have hxImage :
      (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x ∈
        euclideanRelativeInterior n
          ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm ''
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) := by
    simpa [x, hpreimage] using hxE
  refine ⟨x, ?_⟩
  exact
    (mem_euclideanRelativeInterior_fin_iff
      (n := n)
      (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) h)
      (x := x)).2
      (by simpa [x] using hxImage)

/-- If the relative interior of the effective domain of `f` meets the effective domain of `g`,
then the effective domain of `g` is nonempty. -/
public lemma nonempty_dom_of_mixed_qualification {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)) :
    Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) g) := by
  -- Read the `dom g` component directly from the textbook witness `ri (dom f) ∩ dom g ≠ ∅`.
  rcases hri with ⟨x, _hxriF, hxdomG⟩
  exact ⟨x, hxdomG⟩

/-- A point in the mixed Euclidean domain intersection gives a coordinate point in both
effective domains. -/
private lemma exists_commonDomainPoint_of_mixed_preimage {n : ℕ}
    {f g : (Fin n → ℝ) → EReal}
    (hMixedWitness :
      Set.Nonempty
        ((((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g))
          ∩
          euclideanRelativeInterior n
            (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)))) :
    ∃ x0 : Fin n → ℝ,
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g := by
  obtain ⟨x, hxG, hxF⟩ := hMixedWitness
  have hxF' : x ∈ (fun y : EuclideanSpace ℝ (Fin n) => (y : Fin n → ℝ)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
    rw [euclideanRelativeInterior_eq_intrinsicInterior] at hxF
    exact intrinsicInterior_subset hxF
  exact ⟨(x : Fin n → ℝ), hxF', hxG⟩

/-- A lower bound `α ≤ f - g` on the common effective domain gives
`α + g ≤ f` throughout the effective domain of a proper convex `g`. -/
public lemma shift_add_le_of_le_sub_on_commonDomain {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hPointwiseOnCommon :
      ∀ x : Fin n → ℝ,
        x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
          (α : EReal) ≤ f x - g x) :
    ∀ {x : Fin n → ℝ}, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
      (α : EReal) + g x ≤ f x := by
  intro x hxG
  by_cases hxF : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  · -- On the common effective domain, undo the subtraction in the textbook inequality.
    have hLower : (α : EReal) ≤ f x - g x :=
      hPointwiseOnCommon x ⟨hxF, hxG⟩
    have hgx_ne_top : g x ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxG
    have hgx_ne_bot : g x ≠ (⊥ : EReal) := hg.2.2 x (by simp)
    exact
      (EReal.le_sub_iff_add_le (Or.inl hgx_ne_bot) (Or.inl hgx_ne_top)).1 hLower
  · -- Outside `dom f`, the upper side is `+∞`, so the shifted inequality is automatic.
    have hfx_top : f x = (⊤ : EReal) := by
      by_contra hfx_ne_top
      apply hxF
      rw [effectiveDomain_eq]
      exact ⟨by simp, lt_top_iff_ne_top.mpr hfx_ne_top⟩
    simp [hfx_top]

/-- An affine minorant of `f` touching `α + g` at one effective-domain point of proper
convex `g` gives a dual vector where the conjugate of `g` exceeds that of `f` by at least `α`. -/
public lemma exists_conjugateGap_of_affineContact {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (h : AffineMap ℝ (Fin n → ℝ) ℝ)
    {xContact : Fin n → ℝ}
    (hxContact : xContact ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g)
    (hUpper : ∀ x : Fin n → ℝ, (h x : EReal) ≤ f x)
    (hTouch : (h xContact : EReal) = (α : EReal) + g xContact) :
    ∃ xStar : Fin n → ℝ,
      fenchelConjugate g xStar - fenchelConjugate f xStar ≥ (α : EReal) := by
  rcases affineMap_exists_dotProduct_sub (h := h) with ⟨xStar, δ, hrepr⟩
  refine ⟨xStar, ?_⟩
  -- First turn the affine upper bound into the standard conjugate upper estimate for `f*`.
  have hF :
      fenchelConjugate f xStar ≤ (δ : EReal) :=
    (fenchelConjugate_le_coe_iff_affine_le n f xStar δ).2 (fun x => by
      simpa only [hrepr x] using hUpper x)
  have hgx_ne_top : g xContact ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → ℝ))) (f := g) hxContact
  have hgx_ne_bot : g xContact ≠ (⊥ : EReal) := hg.2.2 xContact (by simp)
  -- Then rewrite the touched equality at `xContact` into a single Fenchel term for `g*`.
  have hTouchAtContact :
      (α : EReal) + g xContact ≤
        (((xContact ⬝ᵥ xStar : ℝ) : EReal) - (δ : EReal)) := by
    simpa [hrepr xContact, sub_eq_add_neg, EReal.coe_add, add_assoc, add_left_comm, add_comm]
      using hTouch.symm.le
  have hShifted :
      (((α + δ : ℝ) : EReal) + g xContact) ≤ ((xContact ⬝ᵥ xStar : ℝ) : EReal) := by
    have hδ :
        ((α : EReal) + g xContact) + (δ : EReal) ≤ ((xContact ⬝ᵥ xStar : ℝ) : EReal) :=
      (EReal.le_sub_iff_add_le
        (Or.inl (by simp))
        (Or.inl (by simp))).1 hTouchAtContact
    simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hδ
  have hG :
      ((α + δ : ℝ) : EReal) ≤ fenchelConjugate g xStar := by
    have hPoint :
        ((α + δ : ℝ) : EReal) ≤
          ((xContact ⬝ᵥ xStar : ℝ) : EReal) - g xContact := by
      exact
        (EReal.le_sub_iff_add_le
          (Or.inl hgx_ne_bot)
          (Or.inl hgx_ne_top)).2 hShifted
    have hTerm :
        (((xContact ⬝ᵥ xStar : ℝ) : EReal) - g xContact) ≤ fenchelConjugate g xStar := by
      rw [fenchelConjugate_apply]
      exact le_sSup ⟨xContact, rfl⟩
    exact le_trans hPoint hTerm
  -- Finally subtract the two conjugate estimates to recover the target dual gap `α`.
  have hGapToδ :
      (α : EReal) ≤ fenchelConjugate g xStar - (δ : EReal) := by
    exact
      (EReal.le_sub_iff_add_le
        (Or.inl (by simp))
        (Or.inl (by simp))).2
        (by simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hG)
  have hδToF :
      fenchelConjugate g xStar - (δ : EReal) ≤
        fenchelConjugate g xStar - fenchelConjugate f xStar := by
    exact EReal.sub_le_sub le_rfl hF
  exact le_trans hGapToδ hδToF

/-- An affine lower bound for all admissible gaps `f u - (α + g v)` at displacement
`u - v` is an affine minorant of the translated difference infimum. -/
public lemma affine_le_translatedDifferenceInfimum {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} (α : ℝ)
    (ℓ : AffineMap ℝ (Fin n → ℝ) ℝ)
    (hPairBound :
      ∀ {u v : Fin n → ℝ},
        u ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f →
          v ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g →
            (ℓ (u - v) : EReal) ≤ f u - ((α : EReal) + g v)) :
    ∀ z : Fin n → ℝ, (ℓ z : EReal) ≤ translatedDifferenceInfimum α f g z := by
  classical
  intro z
  -- Unfold the slice infimum and bound every admissible pair `(u, v)` individually.
  rw [translatedDifferenceInfimum]
  refine le_iInf ?_
  intro uv
  rcases uv with ⟨u, v⟩
  by_cases hEq : u - v = z
  · by_cases hDom :
        u ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∧
          v ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) g
    · have hGap : (ℓ z : EReal) ≤ f u - ((α : EReal) + g v) := by
        simpa [hEq] using hPairBound hDom.1 hDom.2
      simpa [hEq, hDom] using hGap
    · simp [hEq, hDom]
  · simp [hEq]

end ERealConvex
