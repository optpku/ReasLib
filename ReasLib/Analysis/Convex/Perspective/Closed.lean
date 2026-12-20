/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.GammaZero
public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.InnerProductSpace.Affine
public import ReasLib.Topology.Semicontinuity.Envelope
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import ReasLib.Analysis.Convex.RecessionCone.Closure
import ReasLib.Analysis.Convex.RecessionFunction.Epigraph
import ReasLib.Analysis.Convex.RecessionFunction.Sublinear
import ReasLib.Data.EReal.PositiveScaling
import ReasLib.Topology.Semicontinuity.EReal
import ReasLib.Topology.Semicontinuity.EnvelopeEpigraph

/-!
# The closed perspective of a convex function

The closed perspective of `f` takes the value `t * f (x / t)` at positive
scale `t`, the recession value in direction `x` at zero scale, and `⊤` at
negative scales. For a proper lower semicontinuous convex function on a real
Hilbert space it is the lower semicontinuous envelope of the ordinary
perspective and is again proper, lower semicontinuous, and convex. An affine
composition retains these properties when the range meets the effective domain.

In finite real coordinates, taking the scale-one slice of the closed
perspective epigraph recovers the original epigraph. The height-one slice
records the perspective unit sublevel set in vector and scale coordinates.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Pointwise

universe u v

namespace ERealFunction

variable {H : Type u}

section RealVectorSpace

variable [AddCommGroup H] [Module ℝ H]

/-- The closed perspective of `φ` as an extended-real-valued function: it agrees with the
perspective away from the zero-height slice and takes the recession-function value at height
`0`. This construction only needs the effective domain of `φ` to be nonempty. -/
noncomputable def closedPerspectiveEReal
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty) :
    ℝ × H → EReal :=
  fun p ↦
    if p.1 = 0 then
      (recession φ hdom p.2 : EReal)
    else
      perspective (fun x : H ↦ (φ x : EReal)) p

-- Proof sketch: unfold `closedPerspectiveEReal` and evaluate the zero-height branch of the
-- defining `if`.
/-- On the zero-height slice, the closed perspective equals the recession function. -/
@[simp] theorem closedPerspectiveEReal_apply_zero
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty) (x : H) :
    closedPerspectiveEReal φ hdom (0, x) = (recession φ hdom x : EReal) := by
  -- Unfold the definition and select the zero-height branch of the conditional.
  simp [closedPerspectiveEReal]

-- Proof sketch: unfold `closedPerspectiveEReal` and evaluate the nonzero branch of the defining
-- `if`.
/-- Away from the zero-height slice, the closed perspective agrees with the ordinary perspective. -/
theorem closedPerspectiveEReal_apply_of_ne_zero
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty)
    {ξ : ℝ} {x : H} (hξ : ξ ≠ 0) :
    closedPerspectiveEReal φ hdom (ξ, x) =
      perspective (fun y : H ↦ (φ y : EReal)) (ξ, x) := by
  -- The nonzero branch of `closedPerspectiveEReal` is exactly the original perspective.
  simp [closedPerspectiveEReal, hξ]

-- Proof sketch: split according to whether the first coordinate is `0`. On the zero slice, the
-- recession function is `]-∞,+∞]`-valued by construction; away from zero, the perspective is
-- either a positive scalar multiple of a `]-∞,+∞]`-valued value or `+∞`.
/-- The closed perspective never takes the value `-∞`. -/
theorem closedPerspectiveEReal_ne_bot
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty)
    (p : ℝ × H) :
    ⊥ < closedPerspectiveEReal φ hdom p := by
  rcases p with ⟨ξ, x⟩
  by_cases hξ : ξ = 0
  · -- On the zero slice, the subtype-valued recession function is already `]-∞,+∞]`-valued.
    subst ξ
    rw [closedPerspectiveEReal_apply_zero]
    exact (recession φ hdom x).2
  · rw [closedPerspectiveEReal_apply_of_ne_zero (φ := φ) (hdom := hdom) hξ]
    by_cases hpos : 0 < ξ
    · -- Positive-height values are positive scalar multiples of a `]-∞,+∞]`-valued value.
      rw [perspective_apply_of_pos _ hpos]
      apply bot_lt_iff_ne_bot.mpr
      rw [EReal.mul_ne_bot]
      constructor
      · exact Or.inl (EReal.coe_ne_bot ξ)
      constructor
      · exact Or.inr (ne_of_gt (show (⊥ : EReal) < (φ (ξ⁻¹ • x) : EReal) from
          (φ (ξ⁻¹ • x)).2))
      constructor
      · exact Or.inl (EReal.coe_ne_top ξ)
      · exact Or.inl (by exact_mod_cast hpos.le)
    · -- Nonpositive nonzero heights fall on the `+∞` branch of the perspective.
      rw [perspective_apply_of_nonpos _ (le_of_not_gt hpos)]
      simp

/-- The subtype-valued closed perspective associated with `closedPerspectiveEReal`. -/
noncomputable def closedPerspective
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty) :
    ℝ × H → Set.Ioi (⊥ : EReal) :=
  fun p ↦ ⟨closedPerspectiveEReal φ hdom p, closedPerspectiveEReal_ne_bot φ hdom p⟩

-- Proof sketch: unfold `closedPerspective`; coercing the subtype forgets only the proof that the
-- value is strictly above `-∞`.
/-- Coercing the closed perspective to `EReal` recovers the explicit closed-perspective formula. -/
@[simp] theorem closedPerspective_coe
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty)
    (p : ℝ × H) :
    (closedPerspective φ hdom p : EReal) = closedPerspectiveEReal φ hdom p := by
  -- Coercing the subtype simply forgets the stored proof of `⊥ < ...`.
  rfl

/-- At a nonnegative height `ξ`, the closed perspective is finite at `(ξ, y)`
whenever `y` belongs to `ξ • effectiveDomain φ`. -/
theorem mem_closedPerspective_domain_of_mem_smul
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty)
    {ξ : ℝ} {y : H} (hξ : 0 ≤ ξ) (hy : y ∈ ξ • effectiveDomain φ) :
    (ξ, y) ∈ effectiveDomain (closedPerspective φ hdom) := by
  rcases Set.mem_smul_set.mp hy with ⟨x, hx, rfl⟩
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · -- At height zero the scaled point is the origin, where the recession value is zero.
    rw [zero_smul, mem_effectiveDomain_iff, closedPerspective_coe,
      closedPerspectiveEReal_apply_zero, recession_zero]
    simp
  · -- At positive height the ordinary perspective is a finite multiple of a finite value.
    rw [mem_effectiveDomain_iff, closedPerspective_coe,
      closedPerspectiveEReal_apply_of_ne_zero _ _ hξ_pos.ne',
      perspective_apply_of_pos _ hξ_pos, inv_smul_smul₀ hξ_pos.ne',
      lt_top_iff_ne_top, EReal.mul_ne_top]
    exact ⟨Or.inl (EReal.coe_ne_bot ξ), Or.inl (EReal.coe_nonneg.mpr hξ_pos.le),
      Or.inl (EReal.coe_ne_top ξ), Or.inr (ne_of_lt (mem_effectiveDomain_iff.mp hx))⟩

/-- The closed perspective of an extended-real-valued function uses the ordinary perspective
at positive scale, the recession function at zero, and positive infinity at negative scale. -/
noncomputable def closedPerspectiveOfEReal (f : H → EReal) : ℝ × H → EReal :=
  fun p ↦
    if 0 < p.1 then (p.1 : EReal) * f (p.1⁻¹ • p.2)
    else if p.1 = 0 then recessionFunctionEReal f p.2
    else ⊤

/-- At positive scale, the closed perspective evaluates the ordinary perspective formula. -/
theorem closedPerspectiveOfEReal_apply_of_pos (f : H → EReal) {lam : ℝ} {x : H}
    (hlam : 0 < lam) :
    closedPerspectiveOfEReal f (lam, x) = (lam : EReal) * f (lam⁻¹ • x) := by
  simp [closedPerspectiveOfEReal, hlam]

/-- At zero scale, the closed perspective evaluates the recession function. -/
@[simp] theorem closedPerspectiveOfEReal_apply_zero (f : H → EReal) (x : H) :
    closedPerspectiveOfEReal f (0, x) = recessionFunctionEReal f x := by
  simp [closedPerspectiveOfEReal]

/-- At negative scale, the closed perspective is positive infinity. -/
theorem closedPerspectiveOfEReal_apply_of_neg (f : H → EReal) {lam : ℝ} {x : H}
    (hlam : lam < 0) : closedPerspectiveOfEReal f (lam, x) = ⊤ := by
  simp [closedPerspectiveOfEReal, hlam.not_gt, hlam.ne]

/-- Coercing an input with nonempty effective domain from `]-∞,+∞]` to `EReal` preserves
the values of its closed perspective. -/
theorem closedPerspectiveOfEReal_eq_closedPerspectiveEReal
    (f : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain f).Nonempty) (p : ℝ × H) :
    closedPerspectiveOfEReal (fun x ↦ (f x : EReal)) p = closedPerspectiveEReal f hdom p := by
  rcases p with ⟨lam, x⟩
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · rw [closedPerspectiveOfEReal_apply_of_neg _ hneg,
      closedPerspectiveEReal_apply_of_ne_zero _ _ hneg.ne,
      perspective_apply_of_nonpos _ hneg.le]
  · rw [closedPerspectiveOfEReal_apply_zero, closedPerspectiveEReal_apply_zero]
    have hrecession := recession_apply f
      (show (effective_domain (fun z ↦ (f z : EReal))).Nonempty from hdom) x
    rw [hrecession, recessionFunctionEReal]
    congr 1
    ext r
    change (∃ y ∈ effective_domain (fun z ↦ (f z : EReal)),
      r = (f (y + x) : EReal) - f y) ↔
      r ∈ (fun y : H ↦ (f (y + x) : EReal) - (f y : EReal)) ''
        effective_domain (fun z ↦ (f z : EReal))
    simp only [Set.mem_image, eq_comm]
  · rw [closedPerspectiveOfEReal_apply_of_pos _ hpos,
      closedPerspectiveEReal_apply_of_ne_zero _ _ hpos.ne',
      perspective_apply_of_pos _ hpos]

/-- At scale one, the closed perspective recovers the original function. -/
@[simp] theorem closedPerspectiveOfEReal_apply_one (f : H → EReal) (x : H) :
    closedPerspectiveOfEReal f (1, x) = f x := by
  rw [closedPerspectiveOfEReal_apply_of_pos _ zero_lt_one]
  simp

/-- Projecting the scale-one slice of the closed perspective epigraph onto vector and
height coordinates gives the real-height epigraph of `f`. -/
theorem image_closedPerspective_scale_one (f : H → EReal) :
    (fun q : (ℝ × H) × ℝ ↦ (q.1.2, q.2)) ''
        (realEpigraph (closedPerspectiveOfEReal f) ∩ {q | q.1.1 = (1 : ℝ)}) =
      realEpigraph f := by
  ext p
  constructor
  · rintro ⟨⟨⟨lam, y⟩, r⟩, ⟨hq, hlam⟩, rfl⟩
    change lam = 1 at hlam
    subst lam
    simpa only [mem_realEpigraph, closedPerspectiveOfEReal_apply_one] using hq
  · rintro hp
    rcases p with ⟨x, μ⟩
    refine ⟨((1, x), μ), ⟨?_, rfl⟩, rfl⟩
    simpa only [mem_realEpigraph, closedPerspectiveOfEReal_apply_one] using hp

/-- Projecting the height-one slice of the closed perspective epigraph onto vector and
scale coordinates gives its unit sublevel set in that coordinate order. -/
theorem image_closedPerspective_height_one (f : H → EReal) :
    (fun q : (ℝ × H) × ℝ ↦ (q.1.2, q.1.1)) ''
        (realEpigraph (closedPerspectiveOfEReal f) ∩ {q | q.2 = (1 : ℝ)}) =
      realSublevelSet (fun p : H × ℝ ↦ closedPerspectiveOfEReal f (p.2, p.1)) 1 := by
  ext p
  constructor
  · rintro ⟨⟨⟨t, y⟩, μ⟩, ⟨hq, hμ⟩, rfl⟩
    change μ = 1 at hμ
    subst μ
    exact hq
  · intro hp
    exact ⟨((p.2, p.1), 1), ⟨hp, rfl⟩, rfl⟩

/-- Every real-height epigraph point of the closed perspective has nonnegative scale. -/
theorem scale_nonneg_of_mem_closedPerspective_epigraph {f : H → EReal}
    {q : (ℝ × H) × ℝ} (hq : q ∈ realEpigraph (closedPerspectiveOfEReal f)) :
    0 ≤ q.1.1 := by
  rcases q with ⟨⟨lam, x⟩, μ⟩
  by_contra! hneg
  exact (not_top_le_coe μ) (by
    simpa only [mem_realEpigraph, closedPerspectiveOfEReal_apply_of_neg _ hneg] using hq)

/-- For nonnegative `f` with `f 0 = 0`, the closed perspective is nonnegative at every
nonnegative scale. -/
theorem closedPerspective_nonneg {f : H → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) {lam : ℝ} {x : H} (hlam : 0 ≤ lam) :
    0 ≤ closedPerspectiveOfEReal f (lam, x) := by
  rcases hlam.eq_or_lt with hl | hl
  · rw [← hl, closedPerspectiveOfEReal_apply_zero]
    exact recessionFunctionEReal_nonneg_of_nonneg_zero hf_nonneg hf0 x
  · rw [closedPerspectiveOfEReal_apply_of_pos _ hl]
    exact EReal.mul_nonneg (EReal.coe_nonneg.mpr hl.le) (hf_nonneg _)

end RealVectorSpace

/-- Dividing the scale and vector by a positive epigraph height of the closed perspective
puts the resulting point in the unit sublevel set, for nonnegative closed convex `f` with
`f 0 = 0`. -/
theorem closedPerspective_div_le_one {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0)
    {lam μ : ℝ} {x : Fin n → ℝ} (hμ : 0 < μ)
    (hle : closedPerspectiveOfEReal f (lam, x) ≤ (μ : EReal)) :
    closedPerspectiveOfEReal f (lam / μ, μ⁻¹ • x) ≤ (1 : EReal) := by
  have hscaled := (EReal.mulPosOrderIso μ⁻¹ (inv_pos.mpr hμ)).monotone hle
  have hright : (↑(μ⁻¹) : EReal) * (μ : EReal) = 1 := by
    rw [← EReal.coe_mul, inv_mul_cancel₀ hμ.ne', EReal.coe_one]
  rw [EReal.mulPosOrderIso_apply, EReal.mulPosOrderIso_apply, hright] at hscaled
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · rw [closedPerspectiveOfEReal_apply_of_neg _ hneg] at hle
    exact (not_top_le_coe μ hle).elim
  · rw [zero_div, closedPerspectiveOfEReal_apply_zero,
      PositivelyHomogeneous.map_smul_of_pos
        (recessionFunctionEReal_posHom_of_nonneg_closedConvex_zero hf_nonneg hf_closed hf0)
        (inv_pos.mpr hμ), EReal.real_smul_def]
    simpa only [closedPerspectiveOfEReal_apply_zero] using hscaled
  · rw [closedPerspectiveOfEReal_apply_of_pos _ (div_pos hpos hμ)]
    have harg : (lam / μ)⁻¹ • (μ⁻¹ • x) = lam⁻¹ • x := by
      rw [smul_smul]
      congr 1
      rw [inv_div]
      field_simp
    rw [harg, div_eq_mul_inv, EReal.coe_mul, mul_comm (lam : EReal), mul_assoc]
    simpa only [closedPerspectiveOfEReal_apply_of_pos _ hpos] using hscaled


/-- Every effective-domain point gives a point of the real-height epigraph with ordinate
equal to the finite function value. -/
private lemma mem_epigraph_toReal_of_mem_effectiveDomain
    {φ : H → Set.Ioi (⊥ : EReal)} {x : H} (hx : x ∈ effectiveDomain φ) :
    (x, (φ x : EReal).toReal) ∈ realEpigraph (fun y : H ↦ (φ y : EReal)) := by
  exact mem_realEpigraph.mpr (EReal.le_coe_toReal (ne_of_lt (mem_effectiveDomain_iff.mp hx)))

/-- The unit epigraph slice is closed if the underlying real-height epigraph is closed. -/
private lemma isClosed_perspectiveEpigraphSlice_of_isClosed_epigraph
    [TopologicalSpace H] {F : H → EReal} (hF_closed : IsClosed (realEpigraph F)) :
    IsClosed (perspectiveEpigraphSlice F) := by
  let e : ((ℝ × H) × ℝ) → ℝ × (H × ℝ) := fun p ↦ (p.1.1, (p.1.2, p.2))
  have he : Continuous e :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  change IsClosed (e ⁻¹' (({1} : Set ℝ) ×ˢ realEpigraph F))
  exact (isClosed_singleton.prod hF_closed).preimage he

/-- The translation recession cone of a nonempty unit epigraph slice consists of the
zero-height directions whose remaining coordinates belong to the translation recession cone
of the underlying real-height epigraph. -/
private lemma recessionCone_perspectiveEpigraphSlice_eq_zero_slice
    [AddCommGroup H]
    (F : H → EReal) (hF_nonempty : (realEpigraph F).Nonempty) :
    translationRecessionCone (perspectiveEpigraphSlice F) =
      {p : ((ℝ × H) × ℝ) | p.1.1 = 0 ∧ (p.1.2, p.2) ∈ translationRecessionCone (realEpigraph F)} := by
  ext ⟨⟨ξ, x⟩, η⟩
  rw [mem_translationRecessionCone_iff]
  change {((ξ, x), η)} + perspectiveEpigraphSlice F ⊆ perspectiveEpigraphSlice F ↔
    ξ = 0 ∧ (x, η) ∈ translationRecessionCone (realEpigraph F)
  constructor
  · intro hp
    have htranslate (q : H × ℝ) (hq : q ∈ realEpigraph F) :
        ((ξ, x), η) + ((1, q.1), q.2) ∈ perspectiveEpigraphSlice F :=
      hp (mem_add.2 ⟨_, rfl, _, ⟨rfl, hq⟩, rfl⟩)
    obtain ⟨q, hq⟩ := hF_nonempty
    have hξ : ξ + 1 = 1 := (htranslate q hq).1
    refine ⟨add_right_cancel (hξ.trans (zero_add (1 : ℝ)).symm), ?_⟩
    rw [mem_translationRecessionCone_iff]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain rfl : u = (x, η) := mem_singleton_iff.mp hu
    exact (htranslate v hv).2
  · rintro ⟨hξ, hp⟩ _ ⟨u, hu, v, hv, rfl⟩
    obtain rfl : u = ((ξ, x), η) := mem_singleton_iff.mp hu
    obtain ⟨hvξ, hv⟩ := hv
    refine ⟨?_, (mem_translationRecessionCone_iff.mp hp) (mem_add.2 ⟨_, rfl, _, hv, rfl⟩)⟩
    change ξ + v.1.1 = 1
    rw [hξ, zero_add, hvξ]

/-- The real-height epigraph of the closed perspective is the union of the
ordinary perspective epigraph with the zero-height recession slice. -/
private lemma epigraph_closedPerspectiveEReal_eq_perspective_union_zero_slice
    [AddCommGroup H] [Module ℝ H]
    (φ : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty) :
    _root_.realEpigraph (closedPerspectiveEReal φ hdom) =
      _root_.realEpigraph (perspective (fun x : H ↦ (φ x : EReal))) ∪
        {p : ((ℝ × H) × ℝ) | p.1.1 = 0 ∧
          (p.1.2, p.2) ∈ _root_.realEpigraph (fun y : H ↦ (recession φ hdom y : EReal))} := by
  ext p
  rcases p with ⟨⟨ξ, x⟩, η⟩
  by_cases hξ : ξ = 0
  · constructor
    · intro hp
      right
      constructor
      · exact hξ
      · -- On the zero slice, the defining branch is exactly the recession function.
        simpa [_root_.mem_realEpigraph, hξ, closedPerspectiveEReal_apply_zero] using hp
    · rintro (hp | hp)
      · have hpersp : perspective (fun y : H ↦ (φ y : EReal)) (ξ, x) ≤ (η : EReal) := by
          simpa [_root_.mem_realEpigraph] using hp
        -- The ordinary perspective has no real-height epigraph points when `ξ = 0`.
        rw [perspective_apply_of_nonpos _ hξ.le] at hpersp
        simp at hpersp
      · simpa [_root_.mem_realEpigraph, hξ, closedPerspectiveEReal_apply_zero] using hp.2
  · constructor
    · intro hp
      left
      -- Away from zero, the closed perspective is just the ordinary perspective.
      simpa [_root_.mem_realEpigraph,
        closedPerspectiveEReal_apply_of_ne_zero (φ := φ) (hdom := hdom) hξ] using hp
    · rintro (hp | hp)
      · simpa [_root_.mem_realEpigraph,
          closedPerspectiveEReal_apply_of_ne_zero (φ := φ) (hdom := hdom) hξ] using hp
      · exact (hξ hp.1).elim

/-- Two extended-real-valued functions with the same real-height epigraph agree,
in particular when one function takes values strictly above bottom. -/
private lemma eq_of_epigraph_eq_of_forall_gt_bot {X : Type u} {f g : X → EReal}
    (hepigraph : realEpigraph f = realEpigraph g) (_hf : ∀ x, ⊥ < f x) :
    f = g :=
  le_antisymm (realEpigraph_subset_realEpigraph_iff.mp hepigraph.ge)
    (realEpigraph_subset_realEpigraph_iff.mp hepigraph.le)

/-- The closure of the cone generated by a nonempty closed convex set in the product
is the union of the cone and the translation recession cone when the set excludes zero. -/
private lemma cone_union_translationRecessionCone_eq_closure_prod
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set ((ℝ × H) × ℝ)) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (hzero : 0 ∉ C) :
    Set.cone C ∪ translationRecessionCone C = closure (Set.cone C) := by
  let V := WithLp 2 (WithLp 2 (ℝ × H) × ℝ)
  let e : V ≃L[ℝ] ((ℝ × H) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × H)) ℝ).trans
      (ContinuousLinearEquiv.prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H)
        (ContinuousLinearEquiv.refl ℝ ℝ))
  let D : Set V := e ⁻¹' C
  have hDne : D.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨e.symm z, by simpa [D] using hz⟩
  have hDconv : Convex ℝ D := hconv.linear_preimage e.toLinearEquiv.toLinearMap
  have hDclosed : IsClosed D := hclosed.preimage e.continuous
  have hDzero : 0 ∉ D := by simpa [D] using hzero
  have hcone : e ⁻¹' Set.cone C = Set.cone D := by
    ext z
    change e z ∈ Set.cone C ↔ z ∈ Set.cone D
    simp only [mem_cone_iff_exists_pos_smul_mem hconv, mem_cone_iff_exists_pos_smul_mem hDconv,
      mem_smul_set]
    constructor
    · rintro ⟨a, ha, y, hy, heq⟩
      refine ⟨a, ha, e.symm y, by simpa [D] using hy, e.injective ?_⟩
      simpa only [map_smul, e.apply_symm_apply] using heq
    · rintro ⟨a, ha, y, hy, rfl⟩
      exact ⟨a, ha, e y, hy, (e.map_smul a y).symm⟩
  have hrec : e ⁻¹' translationRecessionCone C = translationRecessionCone D := by
    ext z
    change e z ∈ translationRecessionCone C ↔ z ∈ translationRecessionCone D
    simp only [mem_translationRecessionCone_iff]
    constructor
    · intro hz
      rintro _ ⟨w, hw, y, hy, rfl⟩
      have hw' : w = z := mem_singleton_iff.mp hw
      subst w
      change e (z + y) ∈ C
      rw [map_add]
      exact hz (mem_add.2 ⟨_, rfl, _, hy, rfl⟩)
    · intro hz
      rintro _ ⟨w, hw, y, hy, rfl⟩
      have hw' : w = e z := mem_singleton_iff.mp hw
      subst w
      have hy' : e.symm y ∈ D := by simpa [D] using hy
      have hsum : e (z + e.symm y) ∈ C := hz (mem_add.2 ⟨_, rfl, _, hy', rfl⟩)
      simpa only [map_add, e.apply_symm_apply] using hsum
  apply Set.preimage_injective.mpr e.surjective
  rw [Set.preimage_union, hcone, hrec]
  change Set.cone D ∪ translationRecessionCone D =
    e.toHomeomorph ⁻¹' closure (Set.cone C)
  rw [e.toHomeomorph.preimage_closure]
  change Set.cone D ∪ translationRecessionCone D = closure (e ⁻¹' Set.cone C)
  rw [hcone]
  exact Set.cone_union_translationRecessionCone_eq_closure D hDne hDclosed hDconv hDzero

/-- For a function in `Γ₀(H)` on a real Hilbert space, the lower semicontinuous envelope
of its perspective is the closed perspective, with the recession function on the zero-height
slice. -/
theorem lowerSemicontinuousEnvelope_perspective_eq_closedPerspectiveEReal
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) :
    lowerSemicontinuousEnvelope (perspective (fun x : H ↦ (φ x : EReal))) =
      closedPerspectiveEReal φ hφ.2.nonempty := by
  let F : H → EReal := fun x ↦ (φ x : EReal)
  let C := perspectiveEpigraphSlice F
  have hF_conv : Convex ℝ (realEpigraph F) := hφ.2.convex_realEpigraph
  have hF_closed : IsClosed (realEpigraph F) :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph F).mp hφ.1
  have hF_nonempty : (realEpigraph F).Nonempty := by
    obtain ⟨x, hx⟩ := hφ.2.nonempty
    exact ⟨(x, (φ x : EReal).toReal), mem_epigraph_toReal_of_mem_effectiveDomain hx⟩
  have hC_nonempty : C.Nonempty := by
    obtain ⟨p, hp⟩ := hF_nonempty
    exact ⟨((1, p.1), p.2), ⟨rfl, hp⟩⟩
  have hC_zero : (0 : ((ℝ × H) × ℝ)) ∉ C := by
    intro hzero
    exact zero_ne_one hzero.1
  refine (eq_of_epigraph_eq_of_forall_gt_bot ?_
    (closedPerspectiveEReal_ne_bot φ hφ.2.nonempty)).symm
  -- Closing the cone over the unit slice adds the zero-height recession directions.
  rw [epigraph_closedPerspectiveEReal_eq_perspective_union_zero_slice,
    realEpigraph_recession_eq_translationRecessionCone, epigraph_perspective_eq_cone F hF_conv,
    ← recessionCone_perspectiveEpigraphSlice_eq_zero_slice F hF_nonempty,
    epi_lowerSemicontinuousHull_eq_closure_epi, epigraph_perspective_eq_cone F hF_conv]
  exact cone_union_translationRecessionCone_eq_closure_prod C hC_nonempty
    (isClosed_perspectiveEpigraphSlice_of_isClosed_epigraph hF_closed)
    (convex_perspectiveEpigraphSlice F hF_conv) hC_zero

/-- The closed perspective of a function in `Γ₀(H)` on a real Hilbert space belongs
to `Γ₀(ℝ × H)`. -/
theorem closedPerspective_mem_gammaZero
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) :
    closedPerspective φ hφ.2.nonempty ∈ Γ₀(ℝ × H) := by
  rw [mem_gammaZero_iff]
  let F : H → EReal := fun x ↦ (φ x : EReal)
  let G : ℝ × H → EReal := fun p ↦ (closedPerspective φ hφ.2.nonempty p : EReal)
  have hclosed_eq : G = lowerSemicontinuousEnvelope (perspective F) :=
    (lowerSemicontinuousEnvelope_perspective_eq_closedPerspectiveEReal φ hφ).symm
  constructor
  · change LowerSemicontinuous G
    rw [hclosed_eq]
    exact (lowerSemicontinuousHull_isGreatest (perspective F)).1.1
  · have hG_conv : Convex ℝ (realEpigraph G) := by
      -- The real-height epigraph is the closure of the convex perspective epigraph.
      rw [hclosed_eq, epi_lowerSemicontinuousHull_eq_closure_epi]
      exact (convex_epigraph_perspective F hφ.2.convex_realEpigraph).closure
    refine ⟨?_, subset_rfl, ?_⟩
    · refine Exists.elim (show ∃ x, x ∈ effectiveDomain φ from hφ.2.nonempty) ?_
      intro x hx
      refine ⟨(1, x), ?_⟩
      rw [mem_effectiveDomain_iff, closedPerspective_coe,
        closedPerspectiveEReal_apply_of_ne_zero _ _ one_ne_zero,
        perspective_apply_of_pos _ zero_lt_one]
      simpa using mem_effectiveDomain_iff.mp hx
    · intro x hx y hy α hα hα_lt_one
      exact (convex_epigraph_iff_jensen_on_dom G).mp hG_conv hx hy hα hα_lt_one


/-- If some `z` has nonnegative height `⟪z, u⟫_ℝ - ρ` and `L z - r` belongs to
the effective domain of `φ` scaled by that height, then precomposing the closed perspective
of `φ ∈ Γ₀(K)` with `x ↦ (⟪x, u⟫_ℝ - ρ, L x - r)` gives a member of `Γ₀(H)`. -/
theorem closedPerspective_comp_innerAffine_mem_gammaZero
    {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (φ : K → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(K))
    (L : H →L[ℝ] K) (r : K) (u : H) (ρ : ℝ)
    (hz : ∃ z : H, ρ ≤ ⟪z, u⟫_ℝ ∧
      L z - r ∈ (⟪z, u⟫_ℝ - ρ) • effectiveDomain φ) :
    closedPerspective φ hφ.2.nonempty ∘
      (fun x : H ↦ (⟪x, u⟫_ℝ - ρ, L x - r)) ∈ Γ₀(H) := by
  let A := InnerProductSpace.innerProdAffine L r u ρ
  have hA : ∀ x : H, A x = (⟪x, u⟫_ℝ - ρ, L x - r) :=
    InnerProductSpace.innerProdAffine_apply L r u ρ
  have hdom : (Set.range A ∩ effectiveDomain (closedPerspective φ hφ.2.nonempty)).Nonempty := by
    rcases hz with ⟨z, hz_height, hz_dom⟩
    refine ⟨A z, ⟨z, rfl⟩, ?_⟩
    rw [hA]
    exact mem_closedPerspective_domain_of_mem_smul φ hφ.2.nonempty
      (sub_nonneg.mpr hz_height) hz_dom
  have hcomp := comp_continuousAffineMap_mem_gammaZero _ (closedPerspective_mem_gammaZero φ hφ)
    A hdom
  rwa [show (A : H → ℝ × K) = _ from funext hA] at hcomp

end ERealFunction
