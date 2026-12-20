/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport
public import ReasLib.Analysis.Convex.SupportFunction.Separation
import ReasLib.Analysis.Convex.Conjugate.Affine
import ReasLib.Analysis.Convex.SupportFunction.Affine
import ReasLib.Analysis.Convex.Translation
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.FunctionOnOperations

/-!
# Geometry of the effective domain of a conjugate

For a closed proper convex function, subtract the linear functional represented
by a given covector. The recession function of this tilt characterizes whether
the covector belongs to the closure, relative interior, interior, or affine span
of the effective domain of the original Fenchel conjugate. Nonnegativity in all
directions characterizes closure membership, and positivity in all nonzero
directions characterizes interior membership.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 13.
-/

public section

open scoped Pointwise

namespace ERealConvex

/-- Let `f` be a closed proper convex function. Let `xStar` be a fixed vector and
let `g x = f x - ⟪x, xStar⟫`. Then:

(a) `xStar ∈ cl (dom f^*)` if and only if `(g₀⁺) y ≥ 0` for every `y`;
(b) `xStar ∈ ri (dom f^*)` if and only if `(g₀⁺) y > 0` for all `y` except those satisfying
  `-(g₀⁺ (-y)) = (g₀⁺) y = 0`;
(c) `xStar ∈ int (dom f^*)` if and only if `(g₀⁺) y > 0` for every `y ≠ 0`;
(d) `xStar ∈ aff (dom f^*)` if and only if `(g₀⁺) y = 0` for every `y` such that
  `-(g₀⁺ (-y)) = (g₀⁺) y`.

Here `f^*` is the Fenchel conjugate, `dom f^*` is its effective domain,
and `g₀⁺` is the recession function of `g`. -/
theorem mem_conjugateDomain_iff_recession_sub_dotProduct
    {n : Nat} (f : (Fin n → Real) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) (xStar : Fin n → Real) :
    (let domFstar :
        Set (Fin n → Real) :=
        effective_domain (ERealConvex.fenchelConjugate f)
      let g : (Fin n → Real) → EReal := fun x => f x - ((dotProduct x xStar : Real) : EReal)
      (xStar ∈ closure domFstar ↔ ∀ y : Fin n → Real, 0 ≤ recessionFunctionEReal g y) ∧
        (xStar ∈ intrinsicInterior ℝ domFstar ↔
            ∀ y : Fin n → Real,
              (¬
                  (-(recessionFunctionEReal g (-y)) = recessionFunctionEReal g y ∧
                    recessionFunctionEReal g y = 0)) →
                recessionFunctionEReal g y > 0) ∧
          (xStar ∈ interior domFstar ↔
              ∀ y : Fin n → Real, y ≠ 0 → recessionFunctionEReal g y > 0) ∧
            (xStar ∈ (affineSpan ℝ domFstar : Set (Fin n → Real)) ↔
                ∀ y : Fin n → Real,
                  (-(recessionFunctionEReal g (-y)) = recessionFunctionEReal g y) →
                    recessionFunctionEReal g y = 0)) := by
  classical
  dsimp only
  let domFstar := effective_domain (fenchelConjugate f)
  let g : (Fin n → ℝ) → EReal := fun x => f x - ((dotProduct x xStar : ℝ) : EReal)
  let lin : (Fin n → Real) → EReal := fun x => ((dotProduct x (-xStar) : Real) : EReal)
  have hlin_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) lin := by
    simpa only [lin, add_zero] using properConvexFunctionOn_affine_dotProduct (-xStar) 0
  have hg_eq : g = fun x => f x + lin x := by
    funext x
    simp [g, lin, sub_eq_add_neg, dotProduct_neg]
  have hg_conv : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) g := by
    simpa [hg_eq] using
      (convexFunctionOn_add_of_proper (n := n) (f1 := f) (f2 := lin) hproper hlin_proper)
  have hg_epi : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) g) := by
    have hdom_ne : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      properConvexFunctionOn_effectiveDomain_nonempty hproper
    rcases hdom_ne with ⟨x0, hx0⟩
    have hx0lt : f x0 < (⊤ : EReal) := by
      have : x0 ∈ {u : Fin n → Real | u ∈ (Set.univ : Set (Fin n → Real)) ∧ f u < (⊤ : EReal)} := by
        simpa [effectiveDomain_eq] using hx0
      exact this.2
    have hx0_ne_top : f x0 ≠ (⊤ : EReal) := ne_of_lt hx0lt
    have hlin_ne_top : lin x0 ≠ (⊤ : EReal) := EReal.coe_ne_top _
    have hx0g_lt : g x0 < (⊤ : EReal) := by
      have : f x0 + lin x0 < (⊤ : EReal) := EReal.add_lt_top hx0_ne_top hlin_ne_top
      simpa [hg_eq] using this
    have hx0g : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) g := by
      have : x0 ∈ {u : Fin n → Real | u ∈ (Set.univ : Set (Fin n → Real)) ∧ g u < (⊤ : EReal)} :=
        ⟨by simp, hx0g_lt⟩
      simpa [effectiveDomain_eq] using this
    have : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → Real)) g) := ⟨x0, hx0g⟩
    exact
      (nonempty_epigraph_iff_nonempty_effectiveDomain (S := (Set.univ : Set (Fin n → Real))) (f := g)).2
        this
  have hg_notbot : ∀ x ∈ (Set.univ : Set (Fin n → Real)), g x ≠ (⊥ : EReal) := by
    intro x _hx
    have hxbot : f x ≠ (⊥ : EReal) := hproper.2.2 x (by simp)
    have hxlinbot : lin x ≠ (⊥ : EReal) := EReal.coe_ne_bot _
    have : f x + lin x ≠ (⊥ : EReal) := EReal.add_ne_bot_iff.2 ⟨hxbot, hxlinbot⟩
    simpa [hg_eq] using this
  have hg_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) g :=
    ⟨hg_conv, hg_epi, hg_notbot⟩
  have hg_closed : ERealFunction.ClosedConvexFunction g := by
    have hcont_dot : Continuous fun x : Fin n → Real => (dotProduct x (-xStar) : Real) := by
      simpa using
        (continuous_id.dotProduct
          (continuous_const : Continuous fun _ : Fin n → Real => (-xStar)))
    have hcont_lin : Continuous fun x : Fin n → Real => lin x :=
      (_root_.continuous_coe_real_ereal.comp hcont_dot)
    have hlin_lsc : LowerSemicontinuous lin := hcont_lin.lowerSemicontinuous
    have hcont_add :
        ∀ x,
          ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (f x, lin x) := by
      intro x
      have hnotbot_f : f x ≠ (⊥ : EReal) := hproper.2.2 x (by simp)
      have hnotbot_lin : lin x ≠ (⊥ : EReal) := EReal.coe_ne_bot _
      exact EReal.continuousAt_add (h := Or.inr hnotbot_lin) (h' := Or.inl hnotbot_f)
    have hg_lsc : LowerSemicontinuous g := by
      have : LowerSemicontinuous (fun x => f x + lin x) :=
        LowerSemicontinuous.add' hclosed.2 hlin_lsc hcont_add
      simpa [hg_eq] using this
    refine ⟨?_, hg_lsc⟩
    exact hg_conv

  let C := effective_domain (fenchelConjugate g)
  have hCeq : C = domFstar - ({xStar} : Set (Fin n → ℝ)) :=
    conjugateDomain_sub_dotProduct f xStar
  have hCne : C.Nonempty := by
    simpa only [effectiveDomain_univ_eq_effective_domain] using
      properConvexFunctionOn_effectiveDomain_nonempty (proper_fenchelConjugate_of_proper n hg_proper)
  have hCconv : Convex ℝ C := by
    simpa only [effectiveDomain_univ_eq_effective_domain] using
      effectiveDomain_convex (fenchelConjugate_closedConvex n g).2
  have hsupp : SupportFunction.coordinate C = recessionFunctionEReal g :=
    support_domain_conjugate_eq_recession g hg_proper hg_closed
  have hcl : xStar ∈ closure domFstar ↔ (0 : Fin n → ℝ) ∈ closure C := by
    rw [hCeq]
    exact Set.mem_closure_sub_singleton_iff_zero domFstar xStar
  have hri : xStar ∈ intrinsicInterior ℝ domFstar ↔ (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ C := by
    rw [hCeq]
    exact Set.mem_intrinsicInterior_sub_singleton_iff_zero domFstar xStar
  have hint : xStar ∈ interior domFstar ↔ (0 : Fin n → ℝ) ∈ interior C := by
    rw [hCeq]
    exact Set.mem_interior_sub_singleton_iff_zero domFstar xStar
  have haff : xStar ∈ (affineSpan ℝ domFstar : Set (Fin n → ℝ)) ↔
      (0 : Fin n → ℝ) ∈ (affineSpan ℝ C : Set (Fin n → ℝ)) := by
    rw [hCeq]
    exact Set.mem_affineSpan_sub_singleton_iff_zero domFstar xStar
  have hcl0 : (0 : Fin n → ℝ) ∈ closure C ↔ ∀ y, (0 : EReal) ≤ SupportFunction.coordinate C y := by
    simpa only [zero_dotProduct, EReal.coe_zero] using
      SupportFunction.mem_closure_iff_coordinate C 0 hCconv
  simpa only [hsupp] using
    And.intro (hcl.trans hcl0)
      (And.intro (hri.trans (SupportFunction.zero_mem_intrinsicInterior_iff_coordinate_pos C hCconv hCne))
        (And.intro (hint.trans (SupportFunction.zero_mem_interior_iff_coordinate_pos C hCconv hCne))
          (haff.trans (SupportFunction.zero_mem_affineSpan_iff_coordinate_symmetry C hCne))))

end ERealConvex
