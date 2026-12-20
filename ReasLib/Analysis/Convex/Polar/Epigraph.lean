/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar.Prod
public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.Polar.Function
public import ReasLib.Analysis.Convex.FunctionClosure
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

/-!
# Polarity of epigraphs and convex functions

For a nonnegative extended-real function vanishing at the origin, the
real-height epigraph of its polar is obtained by taking the product
polar of the original epigraph and negating the height coordinate.

When the original function is convex, its bipolar has the closure of the
original epigraph as its epigraph and agrees with its convex closure.
Polarity is therefore an involutive equivalence on nonnegative closed
convex functions vanishing at the origin.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Matrix

namespace Set

/-- If `f 0 = 0` and the height reflection of `(xStar, μ)` lies in the product polar
of the full real-height epigraph of `f`, then `μ` is nonnegative. -/
theorem nonneg_of_reflectHeight_mem_polarProd_epigraph {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf0 : f 0 = 0) {xStar : Fin n → ℝ} {μ : ℝ}
    (hmem : Prod.reflectHeight (xStar, μ) ∈ polarProd (epigraph Set.univ f)) :
    0 ≤ μ := by
  by_contra hμ
  have hnegpos : 0 < -μ := neg_pos.mpr (lt_of_not_ge hμ)
  let t : ℝ := 2 / (-μ)
  have ht_nonneg : 0 ≤ t := div_nonneg (by norm_num) hnegpos.le
  have hmem_epi : ((0 : Fin n → ℝ), t) ∈ epigraph Set.univ f := by
    apply mem_epigraph_univ_iff.mpr
    rw [hf0]
    exact EReal.coe_nonneg.mpr ht_nonneg
  have hineq : t * (-μ) ≤ 1 := by
    simpa only [Prod.reflectHeight, zero_dotProduct, zero_add] using
      (mem_polarProd_iff.mp hmem) (0, t) hmem_epi
  have hmul : t * (-μ) = 2 := div_mul_cancel₀ 2 hnegpos.ne'
  rw [hmul] at hineq
  norm_num at hineq

end Set

namespace polarConvex

/-- For a nonnegative function, height reflection maps the real-height epigraph of its
polar into the product polar of its epigraph. -/
theorem epigraph_subset_reflectHeight_preimage_polarProd {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) :
    epigraph Set.univ (polarConvex f) ⊆
      Prod.reflectHeight ⁻¹' Set.polarProd (epigraph Set.univ f) := by
  rintro ⟨xStar, μ⟩ hp
  have hμ : polarConvex f xStar ≤ (μ : EReal) := mem_epigraph_univ_iff.mp hp
  change Prod.reflectHeight (xStar, μ) ∈ Set.polarProd (epigraph Set.univ f)
  apply Set.mem_polarProd_iff.mpr
  rintro ⟨x, r⟩ hx
  have hr : f x ≤ (r : EReal) := mem_epigraph_univ_iff.mp hx
  have hx_top : f x ≠ ⊤ := (hr.trans_lt (EReal.coe_lt_top r)).ne
  have hpolar_top : polarConvex f xStar ≠ ⊤ := (hμ.trans_lt (EReal.coe_lt_top μ)).ne
  have hμ_nonneg : (0 : EReal) ≤ (μ : EReal) := (polarConvex.nonneg f xStar).trans hμ
  have hmul : f x * polarConvex f xStar ≤ (r : EReal) * (μ : EReal) :=
    (mul_le_mul_of_nonneg_left hμ (hf_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hr hμ_nonneg)
  have hbound : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ 1 + (r : EReal) * (μ : EReal) :=
    (inner_le_one_add_mul_polarConvex f x xStar hx_top hpolar_top).trans (add_le_add_right hmul 1)
  have hreal : (x ⬝ᵥ xStar : ℝ) ≤ 1 + r * μ := by
    apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_add, EReal.coe_one, EReal.coe_mul] using hbound
  change (x ⬝ᵥ xStar : ℝ) + r * (-μ) ≤ 1
  rw [mul_neg]
  linarith only [hreal]

/-- If a nonnegative function vanishes at the origin, each point whose height reflection
lies in the product polar of its epigraph belongs to the real-height epigraph of its polar. -/
theorem reflectHeight_preimage_polarProd_subset_epigraph {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) :
    Prod.reflectHeight ⁻¹' Set.polarProd (epigraph Set.univ f) ⊆
      epigraph Set.univ (polarConvex f) := by
  rintro ⟨xStar, μ⟩ hp
  change Prod.reflectHeight (xStar, μ) ∈ Set.polarProd (epigraph Set.univ f) at hp
  have hμ : 0 ≤ μ := Set.nonneg_of_reflectHeight_mem_polarProd_epigraph hf0 hp
  have hnoBot := Function.forall_ne_bot_of_nonneg hf_nonneg
  have hperturb (ε : ℝ) (hε : 0 < ε) : polarConvex f xStar ≤ ((μ + ε : ℝ) : EReal) := by
    have hpos : 0 < μ + ε := by linarith only [hμ, hε]
    apply sInf_le
    refine ⟨EReal.coe_nonneg.mpr hpos.le, ?_⟩
    intro x
    by_cases htop : f x = ⊤
    · rw [htop, EReal.coe_mul_top_of_pos hpos, ← EReal.coe_one, EReal.coe_add_top]
      exact le_top
    · let r := (f x).toReal
      have hr : (r : EReal) = f x := EReal.coe_toReal htop (hnoBot x)
      have hr_nonneg : 0 ≤ r := by
        apply EReal.coe_nonneg.mp
        rw [hr]
        exact hf_nonneg x
      have hx : (x, r) ∈ epigraph Set.univ f := mem_epigraph_univ_iff.mpr hr.ge
      have hpair := Set.mem_polarProd_iff.mp hp (x, r) hx
      change (x ⬝ᵥ xStar : ℝ) + r * (-μ) ≤ 1 at hpair
      rw [mul_neg] at hpair
      have hreal : (x ⬝ᵥ xStar : ℝ) ≤ 1 + (μ + ε) * r := by
        have hmul : μ * r ≤ (μ + ε) * r :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hr_nonneg
        rw [mul_comm r μ] at hpair
        linarith only [hpair, hmul]
      rw [← hr, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr hreal
  have hpolar_top : polarConvex f xStar ≠ ⊤ :=
    ((hperturb 1 zero_lt_one).trans_lt (EReal.coe_lt_top (μ + 1))).ne
  have hpolar_bot : polarConvex f xStar ≠ ⊥ :=
    Function.forall_ne_bot_of_nonneg (polarConvex.nonneg f) xStar
  have hpolar_coe := EReal.coe_toReal hpolar_top hpolar_bot
  apply mem_epigraph_univ_iff.mpr
  rw [← hpolar_coe]
  apply EReal.coe_le_coe_iff.mpr
  refine le_of_forall_pos_le_add fun ε hε => EReal.coe_le_coe_iff.mp ?_
  rw [hpolar_coe]
  exact hperturb ε hε

/-- For a nonnegative function vanishing at the origin, epigraph membership for its
polar is equivalent to product-polar membership after height reflection. -/
theorem mem_epigraph_iff_reflectHeight_mem_polarProd {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0)
    (p : (Fin n → ℝ) × ℝ) :
    p ∈ epigraph Set.univ (polarConvex f) ↔
      Prod.reflectHeight p ∈ Set.polarProd (epigraph Set.univ f) :=
  ⟨fun hp => epigraph_subset_reflectHeight_preimage_polarProd hf_nonneg hp,
    fun hp => reflectHeight_preimage_polarProd_subset_epigraph hf_nonneg hf0 hp⟩

/-- For a nonnegative convex function vanishing at the origin, the bipolar epigraph
is the closure of the original real-height epigraph. -/
theorem epigraph_bipolar_eq_closure {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_conv : ConvexFunctionOn Set.univ f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) :
    epigraph Set.univ (polarConvex (polarConvex f)) = closure (epigraph Set.univ f) := by
  have h0 : (0 : (Fin n → ℝ) × ℝ) ∈ epigraph Set.univ f := by
    change ((0 : Fin n → ℝ), (0 : ℝ)) ∈ epigraph Set.univ f
    exact mem_epigraph_univ_iff.mpr (by rw [hf0, EReal.coe_zero])
  have hpolar {g : (Fin n → ℝ) → EReal} (hg : ∀ x, 0 ≤ g x) (hg0 : g 0 = 0) :
      epigraph Set.univ (polarConvex g) =
        Prod.reflectHeight ⁻¹' Set.polarProd (epigraph Set.univ g) :=
    Set.ext (mem_epigraph_iff_reflectHeight_mem_polarProd hg hg0)
  rw [hpolar (polarConvex.nonneg f) (polarConvex.zero f), hpolar hf_nonneg hf0,
    Set.polarProd_preimage_reflectHeight]
  have hcancel :
      Prod.reflectHeight ⁻¹' (Prod.reflectHeight ⁻¹' Set.polarProd
        (Set.polarProd (epigraph Set.univ f))) = Set.polarProd (Set.polarProd (epigraph Set.univ f)) := by
    ext p
    rw [Set.mem_preimage, Set.mem_preimage, Prod.reflectHeight_involutive]
  rw [hcancel]
  exact Set.polarProd_polarProd_eq_closure _ hf_conv h0

/-- The polar of a nonnegative convex function vanishing at the origin is nonnegative,
closed convex, and zero at the origin. Its bipolar is the convex closure of the function. -/
theorem closedConvex_and_bipolar_eq_closure {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_conv : ConvexFunctionOn Set.univ f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) :
    let fPolar : (Fin n → ℝ) → EReal := polarConvex f
    (∀ xStar, 0 ≤ fPolar xStar) ∧
      ERealFunction.ClosedConvexFunction fPolar ∧
        fPolar 0 = 0 ∧
          polarConvex fPolar = convexFunctionClosure f := by
  dsimp only
  refine ⟨polarConvex.nonneg f, ?_, polarConvex.zero f, ?_⟩
  · have hepi : epigraph Set.univ (polarConvex f) =
        Prod.reflectHeight ⁻¹' Set.polarProd (epigraph Set.univ f) :=
      Set.ext (mem_epigraph_iff_reflectHeight_mem_polarProd hf_nonneg hf0)
    have hpolar := Set.isClosed_and_convex_polarProd (epigraph Set.univ f)
    have hcont : Continuous (Prod.reflectHeight (α := Fin n → ℝ)) :=
      continuous_fst.prodMk continuous_snd.neg
    have hlin : IsLinearMap ℝ (Prod.reflectHeight (α := Fin n → ℝ)) := by
      constructor
      · rintro ⟨x, r⟩ ⟨y, s⟩
        simp [Prod.reflectHeight, add_comm]
      · rintro a ⟨x, r⟩
        simp [Prod.reflectHeight, smul_eq_mul]
    have hclosed : IsClosed (epigraph Set.univ (polarConvex f)) :=
      hepi.symm ▸ hpolar.1.preimage hcont
    have hconv : Convex ℝ (epigraph Set.univ (polarConvex f)) :=
      hepi.symm ▸ hpolar.2.is_linear_preimage hlin
    have hiff := lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph (polarConvex f)
    exact ⟨hconv, hiff.1.mpr (hiff.2.mpr hclosed)⟩
  · have hclose := (epigraph_convexFunctionClosure_eq_closure_epigraph f
      (Function.forall_ne_bot_of_nonneg hf_nonneg)).1
    have hepi : epigraph Set.univ (polarConvex (polarConvex f)) =
        epigraph Set.univ (convexFunctionClosure f) :=
      (epigraph_bipolar_eq_closure hf_conv hf_nonneg hf0).trans hclose.symm
    simp only [epigraph_univ_eq_realEpigraph] at hepi
    exact le_antisymm (realEpigraph_subset_realEpigraph_iff.mp hepi.ge)
      (realEpigraph_subset_realEpigraph_iff.mp hepi.le)

/-- On the subtype of nonnegative closed convex functions vanishing at the origin,
the polar preserves nonnegativity, closed convexity, and vanishing at the origin. -/
theorem preserves_nonneg_closedConvex_zero {n : ℕ}
    (f : {g : (Fin n → ℝ) → EReal //
        (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0}) :
    (∀ x, 0 ≤ polarConvex f.1 x) ∧
      ERealFunction.ClosedConvexFunction (polarConvex f.1) ∧ polarConvex f.1 0 = 0 := by
  obtain ⟨hnonneg, hclosed, hzero, _⟩ :=
    closedConvex_and_bipolar_eq_closure f.property.2.1.convexFunctionOn_univ
      f.property.1 f.property.2.2
  exact ⟨hnonneg, hclosed, hzero⟩

/-- Taking the polar twice recovers the underlying function on the subtype of
nonnegative closed convex functions vanishing at the origin. -/
theorem bipolar_eq_self_on_subtype {n : ℕ}
    (f : {g : (Fin n → ℝ) → EReal //
        (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0}) :
    polarConvex (polarConvex f.1) = f.1 := by
  have h := closedConvex_and_bipolar_eq_closure f.property.2.1.convexFunctionOn_univ
    f.property.1 f.property.2.2
  exact h.2.2.2.trans (convexFunctionClosure_eq_of_closedConvexFunction
    f.property.2.1 (Function.forall_ne_bot_of_nonneg f.property.1))

/-- Polarity is a self-equivalence of nonnegative closed convex extended-real functions
on a finite real coordinate space that vanish at the origin. Both maps take the polar. -/
@[expose] noncomputable def equiv {n : ℕ} :
    {f : (Fin n → ℝ) → EReal //
        (∀ x, 0 ≤ f x) ∧ ERealFunction.ClosedConvexFunction f ∧ f 0 = 0} ≃
      {f : (Fin n → ℝ) → EReal //
        (∀ x, 0 ≤ f x) ∧ ERealFunction.ClosedConvexFunction f ∧ f 0 = 0} where
  toFun f := ⟨polarConvex f.val, preserves_nonneg_closedConvex_zero f⟩
  invFun f := ⟨polarConvex f.val, preserves_nonneg_closedConvex_zero f⟩
  left_inv f := Subtype.ext (bipolar_eq_self_on_subtype f)
  right_inv f := Subtype.ext (bipolar_eq_self_on_subtype f)

/-- The forward map of the polarity equivalence has underlying function `polarConvex f.val`. -/
theorem equiv_apply_val {n : ℕ}
    (f : {g : (Fin n → ℝ) → EReal //
      (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0}) :
    (equiv f).val = polarConvex f.val := rfl

/-- The inverse map of the polarity equivalence also takes the underlying polar. -/
theorem equiv_symm_apply_val {n : ℕ}
    (f : {g : (Fin n → ℝ) → EReal //
      (∀ x, 0 ≤ g x) ∧ ERealFunction.ClosedConvexFunction g ∧ g 0 = 0}) :
    (equiv.symm f).val = polarConvex f.val := rfl

end polarConvex
