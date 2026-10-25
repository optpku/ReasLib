import Mathlib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.PartialInfimum
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6

-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Helper for Theorem 2.8: a real-valued convex function stays convex after coercion to `EReal`.
-/
lemma toERealIsConvexFunction {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω) :
    is_convex_function (Real.toEReal ∘ ω) := by
  exact Function.toEReal_isConvexFunction hω

/-- Helper for Theorem 2.8: a strict upper bound on the second-coordinate infimum produces an
actual second-coordinate witness below that bound. -/
lemma existsFiberLtOfSInfRangeLt {f : E × E → EReal} [Nonempty E] {x : E} {a : EReal}
    (h : sInf (Set.range (fun y : E ↦ f (x, y))) < a) :
    ∃ y : E, f (x, y) < a := by
  exact iInf_lt_iff.mp h

/-- Helper for Theorem 2.8: if `z ≤ r + ε` for every `ε > 0`, then `z ≤ r`. -/
lemma erealLeCoeOfForallPosAdd {z : EReal} {r : ℝ}
    (h : ∀ ε > 0, z ≤ ((r + ε : ℝ) : EReal)) : z ≤ (r : EReal) := by
  apply EReal.le_of_forall_lt_iff_le.mp
  intro s hs
  have hrs : r < s := EReal.coe_lt_coe_iff.mp hs
  have hsEq : r + (s - r) = s := by ring
  simpa [hsEq] using h (s - r) (sub_pos.mpr hrs)

/- Helper for Theorem 2.8: `ε`-approximate minimizers in the second coordinate give an
`ε`-approximate convexity bound for the partial infimum. -/
#check (_root_.partialInf_combo_le_addEps_of_epigraph : ∀ {f : E × E → EReal} [Nonempty E]
    (hf : is_convex_function f) {x₁ x₂ : E} {r₁ r₂ a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hε : 0 < ε)
    (hx₁ : sInf (Set.range (fun y : E ↦ f (x₁, y))) ≤ (r₁ : EReal))
    (hx₂ : sInf (Set.range (fun y : E ↦ f (x₂, y))) ≤ (r₂ : EReal)),
    sInf (Set.range (fun y : E ↦ f (a • x₁ + b • x₂, y)))
      ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal))

/- Helper for Theorem 2.8: partial minimization in the second coordinate preserves convexity. -/
#check (_root_.partial_infimum_is_convex_function : ∀ {f : E × E → EReal} (hf : is_convex_function f),
    is_convex_function (fun x ↦ sInf (Set.range (fun y : E ↦ f (x, y)))))

/-- Helper for Theorem 2.8: the `iInf` form of partial minimization in the second coordinate is
convex. -/
lemma partialIInfOnSecondIsConvex {f : E × E → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ ⨅ y : E, f (x, y)) := by
  exact partial_iInf_is_convex_function hf

/- Helper for Theorem 2.8: the joint kernel `(x, y) ↦ h₁ y + h₂.toEReal (x - y)` is convex once
the `h₁` and `h₂` factors are convex and `h₁` never attains `⊥`. -/
#check (_root_.infimalConvolutionKernelConvex : ∀ (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂)
    (h₁_ne_bot : ∀ x, h₁ x ≠ ⊥),
    is_convex_function (fun p : E × E ↦ h₁ p.2 + (Real.toEReal ∘ h₂) (p.1 - p.2)))

/- Helper for Theorem 2.8: if `h₁` takes the value `⊥` somewhere, then the infimal convolution is
everywhere `⊥`. -/
#check (_root_.infimalConvolution_eq_bot_of_exists_eq_bot : ∀ (h₁ : E → EReal) (h₂ : E → ℝ)
    (u : E) (hu : h₁ u = ⊥) (x : E),
    (h₁ □ (Real.toEReal ∘ h₂)) x = ⊥)

/- Helper for Theorem 2.8: if the effective domain is empty, then the function is constantly
`⊤`. -/
#check (_root_.forall_eq_top_of_not_effectiveDomain_nonempty : ∀ (h₁ : E → EReal)
    (h_empty : ¬ (effective_domain h₁).Nonempty),
    ∀ x, h₁ x = ⊤)

-- Proof sketch: consider the jointly convex function `(x, y) ↦ h₁ y + h₂ (x - y)`, obtained by
-- combining the convexity of `h₁` with the convexity of `h₂` under the affine map `(x, y) ↦ x - y`;
-- then apply the partial-minimization theorem to the infimum over the second variable.
/- Theorem 2.8: if `h₁` is a proper convex extended-real-valued function and `h₂` is a
real-valued convex function, then the infimal convolution
`h₁ □ h₂.toEReal` of `h₁` with the canonical extended-real lift of `h₂`
is convex. -/
#check (_root_.infimal_convolution_is_convex_of_proper : ∀ (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂),
    is_convex_function (h₁ □ (Real.toEReal ∘ h₂)))

/- Companion form: the convexity conclusion for `h₁ □ h₂.toEReal`
does not use the properness assumption on `h₁`. -/
#check (_root_.infimal_convolution_is_convex : ∀ (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂),
    is_convex_function (h₁ □ (Real.toEReal ∘ h₂)))

end

end
