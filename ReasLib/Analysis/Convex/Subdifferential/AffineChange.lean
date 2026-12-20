/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Differentiability
import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.Conjugate.Affine
public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.AffinePrecomp
import ReasLib.Analysis.Convex.FunctionClosure.LinearPreimage
import ReasLib.Analysis.Convex.IntrinsicInterior.Translate
import ReasLib.Analysis.Convex.ProperFunctionOn.LinearPrecomp
import ReasLib.Analysis.Convex.Subdifferential.LinearPrecomp
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Data.EReal.PositiveScaling
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Subgradients under affine changes of convex functions

Adding a real constant preserves subgradients. Translating a function by a finite
anchor and subtracting its value there shifts the subgradient sets by the same
change of coordinates. This normalization preserves proper convexity and closedness,
and sends a relative-interior anchor of the effective domain to zero.

Pointwise inclusion of subgradient sets passes to normalized functions, to scalar
linear restrictions under a relative-interior hypothesis, and to fixed positive-step
secant quotients at finite anchors and endpoints. Equality of the normalized values at
a target then transfers the additive difference at the anchor to that target.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 24.
-/

public section

namespace ERealConvex

/-- At a point where two proper convex potentials share a supporting slope, their values differ
by a real constant. -/
lemma exists_addReal_of_commonSubgradient
    {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    {x xStar : Fin n → ℝ}
    (hxStarF : xStar ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x))
    (hxStarG : xStar ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) :
    ∃ α : ℝ, g x = f x + ((α : ℝ) : EReal) := by
  have hf := finiteAt_of_subdiff_nonempty f hproperF x
    ⟨dotProductEquiv ℝ (Fin n) xStar, hxStarF⟩
  have hg := finiteAt_of_subdiff_nonempty g hproperG x
    ⟨dotProductEquiv ℝ (Fin n) xStar, hxStarG⟩
  refine ⟨(g x).toReal - (f x).toReal, ?_⟩
  calc
    g x = ((g x).toReal : EReal) := (EReal.coe_toReal hg.1 hg.2).symm
    _ = (((f x).toReal + ((g x).toReal - (f x).toReal) : ℝ) : EReal) := by
      rw [add_comm (f x).toReal, sub_add_cancel]
    _ = f x + (((g x).toReal - (f x).toReal : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_toReal hf.1 hf.2]

/-- Adding a finite real constant preserves every subgradient inequality fiber. -/
lemma subgradients_eq_of_addReal
    {n : ℕ} {f g : (Fin n → ℝ) → EReal} {α : ℝ}
    (hEq : ∀ x : Fin n → ℝ, g x = f x + ((α : ℝ) : EReal)) :
    ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) =
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x) := by
  intro x
  ext v
  change (dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet f x) ↔
    (dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet g x)
  simp only [mem_subgradientInequalitySet, SatisfiesSubgradientInequality, hEq]
  exact forall_congr' fun z => by
    let q : EReal := (dotProductEquiv ℝ (Fin n) v (z - x) : ℝ)
    change (f x + q ≤ f z) ↔ (f x + (α : EReal) + q ≤ f z + (α : EReal))
    rw [show f x + (α : EReal) + q = f x + q + (α : EReal) by ac_rfl,
      (EReal.addLECancellable_coe α).add_le_add_iff_right]


/-- Subtracting the finite value at an anchor from the translated potential identifies its
subgradient fibers with those of the original potential at the shifted points. -/
lemma translatedDifference_subgradients
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x z : Fin n → ℝ)
    (hxFinite : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (translatedDifferenceFunctionAt f x) z) =
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f (x + z)) := by
  let β : ℝ := (f x).toReal
  have hβ : (β : EReal) = f x := EReal.coe_toReal hxFinite.1 hxFinite.2
  have hshift : ∀ w : Fin n → ℝ,
      translatedDifferenceFunctionAt f x w = f (x + w) + ((-β : ℝ) : EReal) := by
    intro w
    rw [translatedDifferenceFunctionAt, EReal.coe_neg, hβ, sub_eq_add_neg]
  rw [← subgradients_eq_of_addReal hshift z]
  ext v
  let L := dotProductEquiv ℝ (Fin n) v
  change (∀ w : Fin n → ℝ, f (x + z) + (L (w - z) : EReal) ≤ f (x + w)) ↔
    (∀ w : Fin n → ℝ, f (x + z) + (L (w - (x + z)) : EReal) ≤ f w)
  constructor
  · intro hv w
    have hw : x + (w - x) = w := by abel
    have hz : w - x - z = w - (x + z) := by abel
    simpa only [hw, hz] using hv (w - x)
  · intro hv w
    have hz : (x + w) - (x + z) = w - z := by abel
    simpa only [hz] using hv (x + w)


/-- Pointwise inclusion of subgradient fibers persists after translating both potentials by
the same anchor and subtracting their respective finite anchor values. -/
lemma translatedDifference_subgradients_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) (x0 : Fin n → ℝ)
    (hx0FiniteF : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal))
    (hx0FiniteG : g x0 ≠ (⊤ : EReal) ∧ g x0 ≠ (⊥ : EReal))
    (hsubset : ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) :
    ∀ z : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (translatedDifferenceFunctionAt f x0) z) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (translatedDifferenceFunctionAt g x0) z) := by
  intro z
  rw [translatedDifference_subgradients f x0 z hx0FiniteF,
      translatedDifference_subgradients g x0 z hx0FiniteG]
  exact hsubset (x0 + z)

/-- The translated difference vanishes at zero when the anchor value is finite. -/
lemma translatedDifference_zero
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    translatedDifferenceFunctionAt f x 0 = 0 := by
  -- Evaluate the translated difference at the zero direction and cancel the finite base value.
  simp [translatedDifferenceFunctionAt, EReal.sub_self hx.1 hx.2]

/-- Normalizing a proper convex potential at a finite anchor preserves proper convexity. -/
lemma translatedDifference_properConvex
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x : Fin n → ℝ) (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (translatedDifferenceFunctionAt f x) := by
  let β : ℝ := (f x).toReal
  have hβ : ((β : ℝ) : EReal) = f x := by
    -- Finiteness at the anchor lets us rewrite the subtracted value as a real constant.
    simp [β, EReal.coe_toReal, hx.1, hx.2]
  have htranslate :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun z => f (z - (-x))) :=
    properConvexFunctionOn_translate (n := n) (a := -x) hproper
  have hconst :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun _ : Fin n → ℝ => (((-β : ℝ)) : EReal)) :=
    properConvexFunctionOn_const (n := n) (-β)
  have hrepr :
      translatedDifferenceFunctionAt f x =
        fun z => f (z - (-x)) + (((-β : ℝ)) : EReal) := by
    -- Rewrite the translated difference as a translate plus a finite constant shift.
    funext z
    simp [translatedDifferenceFunctionAt, hβ, sub_eq_add_neg, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · -- Convexity is stable under adding a finite constant after translation.
    rw [hrepr]
    exact convexFunctionOn_add_of_proper (n := n) htranslate hconst
  · -- The origin remains a finite epigraph point after the normalization.
    refine ⟨(0, 0), ?_⟩
    constructor
    · exact Set.mem_univ 0
    · simp [translatedDifference_zero (f := f) x hx]
  · -- Properness still excludes `⊥` everywhere after subtracting the finite anchor value.
    intro z _
    have hxz : f (x + z) ≠ (⊥ : EReal) := hproper.2.2 (x + z) (by simp)
    simp [translatedDifferenceFunctionAt, sub_eq_add_neg, hxz, hx.1]

/-- Normalizing a closed proper convex potential at a finite anchor preserves closedness. -/
lemma translatedDifference_closed
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x : Fin n → ℝ) (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    ERealFunction.ClosedConvexFunction (translatedDifferenceFunctionAt f x) := by
  let g : (Fin n → ℝ) → EReal := translatedDifferenceFunctionAt f x
  let β : ℝ := (f x).toReal
  have hβ : ((β : ℝ) : EReal) = f x := by
    -- The translated-difference normalization subtracts a genuine finite real constant.
    simp [β, EReal.coe_toReal, hx.1, hx.2]
  have hg_proper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g :=
    translatedDifference_properConvex (f := f) hproper x hx
  have hg_lsc : LowerSemicontinuous g := by
    -- Closed sublevel sets are preserved under translation and subtraction of the finite anchor
    -- value.
    apply (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph g).1.mpr
    intro α
    have hsub :
        {z : Fin n → ℝ | g z ≤ (α : EReal)} =
          (fun z : Fin n → ℝ => z + x) ⁻¹'
            {z : Fin n → ℝ | f z ≤ (((α + β : ℝ)) : EReal)} := by
      ext z
      constructor
      · intro hz
        have hz' :
            f (z + x) - ((β : ℝ) : EReal) ≤ (α : EReal) := by
          simpa [g, translatedDifferenceFunctionAt, hβ, add_comm, add_left_comm, add_assoc] using hz
        have hz'' :
            f (z + x) ≤ (α : EReal) + ((β : ℝ) : EReal) :=
          (EReal.sub_le_iff_le_add (Or.inl (by simp)) (Or.inl (by simp))).1 hz'
        simpa [Set.mem_preimage, add_comm, add_left_comm, add_assoc] using hz''
      · intro hz
        have hz' :
            f (z + x) ≤ (α : EReal) + ((β : ℝ) : EReal) := by
          simpa [Set.mem_preimage, add_comm, add_left_comm, add_assoc] using hz
        have hz'' :
            f (z + x) - ((β : ℝ) : EReal) ≤ (α : EReal) :=
          (EReal.sub_le_iff_le_add (Or.inl (by simp)) (Or.inl (by simp))).2 hz'
        simpa [g, translatedDifferenceFunctionAt, hβ, add_comm, add_left_comm, add_assoc] using hz''
    rw [hsub]
    exact
      IsClosed.preimage (show Continuous fun z : Fin n → ℝ => z + x by fun_prop)
        ((lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph f).1.mp hclosed.2 (α + β))
  exact ⟨hg_proper.1, hg_lsc⟩

/-- Translating a proper convex function by a relative-interior anchor and subtracting
its anchor value places zero in the relative interior of the new effective domain. -/
lemma zero_mem_ri_translatedDifference
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {x0 : Fin n → ℝ}
    (hx0ri : x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) :
    (0 : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (translatedDifferenceFunctionAt f x0)) := by
  rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hx0ri ⊢
  have hx0Finite : f x0 ≠ ⊤ ∧ f x0 ≠ ⊥ :=
    ⟨mem_effectiveDomain_imp_ne_top (intrinsicInterior_subset hx0ri),
      hproper.2.2 x0 (Set.mem_univ x0)⟩
  have hdom :
      effectiveDomain Set.univ (translatedDifferenceFunctionAt f x0) =
        ((-x0) +ᵥ ·) '' effectiveDomain Set.univ f := by
    ext z
    simp only [effectiveDomain_eq, Set.mem_setOf_eq, Set.mem_univ, true_and]
    have htop : translatedDifferenceFunctionAt f x0 z < ⊤ ↔ f (x0 + z) < ⊤ := by
      simp only [lt_top_iff_ne_top, translatedDifferenceFunctionAt]
      constructor
      · intro hz h
        apply hz
        rw [h, EReal.top_sub hx0Finite.1]
      · intro hz
        rw [sub_eq_add_neg]
        exact EReal.add_ne_top hz (by simpa using hx0Finite.2)
    rw [htop]
    constructor
    · intro hz
      exact ⟨x0 + z, by simpa [effectiveDomain_eq] using hz, by simp [vadd_eq_add]⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [effectiveDomain_eq, vadd_eq_add] using hw
  rw [hdom]
  simpa [vadd_eq_add] using
    (vadd_mem_intrinsicInterior_image_iff ℝ (-x0) x0 (effectiveDomain Set.univ f)).2 hx0ri

/-- Pointwise inclusion of the supporting slopes of two normalized potentials descends to
their scalar linear restrictions when the common anchor is in the relative interior of the first
proper convex potential's effective domain. -/
lemma translatedLine_subgradients_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) (x0 : Fin n → ℝ)
    (A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hx0FiniteF : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal))
    (hx0FiniteG : g x0 ≠ (⊤ : EReal) ∧ g x0 ≠ (⊥ : EReal))
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hx0ri : x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))
    (hTranslatedSubset : ∀ z : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹'
          subgradientInequalitySet (translatedDifferenceFunctionAt f x0) z) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹'
          subgradientInequalitySet (translatedDifferenceFunctionAt g x0) z)) :
    ∀ t : ℝ,
      {ξ : ℝ |
        dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈
          subgradientInequalitySet
            (fun s => translatedDifferenceFunctionAt f x0 (A s)) (fun _ : Fin 1 => t)} ⊆
        {ξ : ℝ |
          dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈
            subgradientInequalitySet
              (fun s => translatedDifferenceFunctionAt g x0 (A s)) (fun _ : Fin 1 => t)} := by
  intro t ξ hξ
  let F := translatedDifferenceFunctionAt f x0
  let G := translatedDifferenceFunctionAt g x0
  let z : Fin 1 → ℝ := fun _ => t
  let s := dotProductEquiv ℝ (Fin 1) (fun _ => ξ)
  change s ∈ subgradientInequalitySet (fun w => F (A w)) z at hξ
  change s ∈ subgradientInequalitySet (fun w => G (A w)) z
  have hFproper := translatedDifference_properConvex f hproperF x0 hx0FiniteF
  have hRange : ∃ w, A w ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ F) :=
    ⟨0, by simpa only [map_zero] using zero_mem_ri_translatedDifference hproperF hx0ri⟩
  rw [subgradientInequalitySet_precomp_eq_dualMap_image F A hFproper hRange] at hξ
  obtain ⟨q, hq, heq⟩ := hξ
  rw [← heq]
  have hqF : (dotProductEquiv ℝ (Fin n)).symm q ∈
      (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet F (A z) := by
    simpa using hq
  have hqG : q ∈ subgradientInequalitySet G (A z) := by
    have h := hTranslatedSubset (A z) hqF
    simpa using h
  rw [mem_subgradientInequalitySet] at hqG ⊢
  intro w
  change G (A z) + (q (A (w - z)) : EReal) ≤ G (A w)
  simpa only [map_sub] using hqG (A w)

/-- A scalar linear restriction of a closed proper convex potential normalized at a finite
anchor remains closed proper convex and vanishes at zero. -/
lemma translatedLine_closedProper_zero
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x0 : Fin n → ℝ)
    (A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hx0Finite : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal)) :
    ERealFunction.ClosedConvexFunction (fun s => translatedDifferenceFunctionAt f x0 (A s)) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ))
        (fun s => translatedDifferenceFunctionAt f x0 (A s)) ∧
      (fun s => translatedDifferenceFunctionAt f x0 (A s)) (fun _ : Fin 1 => 0) = 0 := by
  have hzero := translatedDifference_zero f x0 hx0Finite
  have hdom : A 0 ∈ effectiveDomain Set.univ (translatedDifferenceFunctionAt f x0) := by
    simp [effectiveDomain_eq, hzero]
  refine ⟨closedConvexFunction_precomp_linearMap A
    (translatedDifference_closed f hclosed hproper x0 hx0Finite),
    properConvexFunctionOn_precomp_linearMap_of_mem_effectiveDomain A
      (translatedDifference_properConvex f hproper x0 hx0Finite) hdom, ?_⟩
  change translatedDifferenceFunctionAt f x0 (A 0) = 0
  rw [map_zero, hzero]

private theorem secantSubgradients_eq {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x u : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (hu : f (x + t • u) ≠ ⊤ ∧ f (x + t • u) ≠ ⊥) :
    (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet
        (fun v => directionalDifferenceQuotientAt f x v t) u =
      (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f (x + t • u) := by
  rw [← translatedDifference_subgradients f x (t • u) hx]
  ext v
  let L := dotProductEquiv ℝ (Fin n) v
  let d := translatedDifferenceFunctionAt f x
  let c : ℝ := (f (x + t • u)).toReal - (f x).toReal
  have hc : d (t • u) = (c : EReal) := by
    simp only [d, c, translatedDifferenceFunctionAt, EReal.coe_sub,
      EReal.coe_toReal hu.1 hu.2, EReal.coe_toReal hx.1 hx.2]
  have hscale (w : Fin n → ℝ) :
      directionalDifferenceQuotientAt f x u t + (L (w - u) : EReal) ≤
          directionalDifferenceQuotientAt f x w t ↔
      d (t • u) + (L (t • w - t • u) : EReal) ≤ d (t • w) := by
    change d (t • u) / (t : EReal) + (L (w - u) : EReal) ≤
        d (t • w) / (t : EReal) ↔ _
    rw [hc, ← EReal.coe_div, ← EReal.coe_add,
      ← (EReal.mulPosOrderIso t ht).le_iff_le (x := (↑(c / t + L (w - u)) : EReal))
        (y := d (t • w) / (t : EReal))]
    simp only [EReal.mulPosOrderIso_apply, div_eq_mul_inv, ← EReal.coe_inv,
      mul_comm (d (t • w)) ((t⁻¹ : ℝ) : EReal),
      EReal.coe_mul_coe_inv_mul_cancel_of_pos ht, ← EReal.coe_mul,
      ← EReal.coe_add, ← smul_sub, map_smul, smul_eq_mul]
    have hreal : t * (c * t⁻¹ + L (w - u)) = c + t * L (w - u) := by
      calc
        _ = c * (t * t⁻¹) + t * L (w - u) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ht.ne', mul_one]
    rw [hreal]
  change (∀ w : Fin n → ℝ,
    directionalDifferenceQuotientAt f x u t + (L (w - u) : EReal) ≤
      directionalDifferenceQuotientAt f x w t) ↔
    (∀ w : Fin n → ℝ, d (t • u) + (L (w - t • u) : EReal) ≤ d w)
  constructor
  · intro hv w
    have hw : t • (t⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    simpa only [hw] using (hscale (t⁻¹ • w)).mp (hv (t⁻¹ • w))
  · intro hv w
    exact (hscale w).mpr (hv (t • w))

/-- Subgradient fiber inclusion persists for fixed positive-step secant quotients at a common
anchor, when both potentials are finite at the anchor and the evaluated endpoint. -/
lemma secantSubgradients_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (_hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (_hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hsubset : ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x))
    {x u : Fin n → ℝ} {t : ℝ}
    (hxFiniteF : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (hxFiniteG : g x ≠ (⊤ : EReal) ∧ g x ≠ (⊥ : EReal))
    (huFiniteF : f (x + t • u) ≠ (⊤ : EReal) ∧ f (x + t • u) ≠ (⊥ : EReal))
    (huFiniteG : g (x + t • u) ≠ (⊤ : EReal) ∧ g (x + t • u) ≠ (⊥ : EReal))
    (ht : 0 < t) :
    ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet
        (fun v => directionalDifferenceQuotientAt f x v t) u) ⊆
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet
        (fun v => directionalDifferenceQuotientAt g x v t) u) := by
  rw [secantSubgradients_eq f x u ht hxFiniteF huFiniteF,
      secantSubgradients_eq g x u ht hxFiniteG huFiniteG]
  exact hsubset (x + t • u)

/-- If two normalized differences agree at a target and the values at the finite anchor differ
by a real shift, the target values differ by the same shift. -/
lemma eq_addReal_at_target_of_translatedDifference_eq
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) (x0 y : Fin n → ℝ) (α : ℝ)
    (hx0FiniteF : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal))
    (hEndpoint :
      translatedDifferenceFunctionAt f x0 (y - x0) =
        translatedDifferenceFunctionAt g x0 (y - x0))
    (hα0 : g x0 = f x0 + ((α : ℝ) : EReal)) :
    g y = f y + ((α : ℝ) : EReal) := by
  let β : ℝ := (f x0).toReal
  have hβ : f x0 = ((β : ℝ) : EReal) := by
    -- Finiteness at the anchor lets us rewrite the base value of `f` as a real constant.
    simp [β, EReal.coe_toReal, hx0FiniteF.1, hx0FiniteF.2]
  have hγ : g x0 = (((β + α : ℝ)) : EReal) := by
    -- The anchor equality therefore rewrites the base value of `g` as the shifted real constant.
    calc
      g x0 = f x0 + ((α : ℝ) : EReal) := hα0
      _ = (((β : ℝ) : EReal) + ((α : ℝ) : EReal)) := by rw [hβ]
      _ = (((β + α : ℝ)) : EReal) := by rw [EReal.coe_add]
  have hEndpoint' :
      f y - ((β : ℝ) : EReal) = g y - (((β + α : ℝ)) : EReal) := by
    -- Unfold the translated differences only at the endpoint vector `y - x0`.
    simpa [translatedDifferenceFunctionAt, hβ, hγ, sub_eq_add_neg, add_assoc, add_left_comm,
      add_comm, sub_eq_add_neg]
      using hEndpoint
  calc
    g y = (g y - (((β + α : ℝ)) : EReal)) + (((β + α : ℝ)) : EReal) := by
      rw [EReal.sub_add_cancel]
    _ = (f y - ((β : ℝ) : EReal)) + (((β + α : ℝ)) : EReal) := by rw [← hEndpoint']
    _ = ((f y - ((β : ℝ) : EReal)) + ((β : ℝ) : EReal)) + ((α : ℝ) : EReal) := by
      rw [EReal.coe_add]
      simp [add_assoc]
    _ = f y + ((α : ℝ) : EReal) := by
      rw [EReal.sub_add_cancel]

private theorem convex_secantQuotient
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) {x : Fin n → ℝ}
    (hxFinite : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    {t : ℝ} (ht : 0 < t) :
    ConvexFunction (fun u ↦ directionalDifferenceQuotientAt f x u t) := by
  have hconvEpigraph :
      Convex ℝ
        (epigraph (Set.univ : Set (Fin n → ℝ)) (fun u ↦ directionalDifferenceQuotientAt f x u t)) := by
    intro p hp q hq a b ha hb hab
    have haeq : a = 1 - b := by
      linarith
    have hb_le_one : b ≤ 1 := by
      linarith
    have hp' : directionalDifferenceQuotientAt f x p.1 t ≤ (p.2 : EReal) := by
      simpa [epigraph] using hp.2
    have hq' : directionalDifferenceQuotientAt f x q.1 t ≤ (q.2 : EReal) := by
      simpa [epigraph] using hq.2
    have hmix :
        directionalDifferenceQuotientAt f x ((1 - b) • p.1 + b • q.1) t ≤
          ((((1 - b) * p.2 + b * q.2 : ℝ)) : EReal) := by
      -- The fixed-step quotient inherits the convex-combination bound from Chapter 23.1.
      exact
        directionalDifferenceQuotient_convexCombination_le
          f hf x p.1 q.1 hxFinite hb hb_le_one ht hp' hq'
    have hmem :
        (((1 - b) • p.1 + b • q.1), ((1 - b) * p.2 + b * q.2)) ∈
          epigraph (Set.univ : Set (Fin n → ℝ)) (fun u ↦ directionalDifferenceQuotientAt f x u t) := by
      exact
        epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ)))
          (x := (1 - b) • p.1 + b • q.1) (μ := (1 - b) * p.2 + b * q.2) (by simp) hmix
    convert hmem using 1
    ext <;> simp [haeq, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  exact hconvEpigraph

/-- A positive-step secant quotient has the same coordinate gradient as the potential at the translated point. -/
lemma coordinateGradient_secantQuotient_eq
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x w : Fin n → Real} {t : Real}
    (hxFinite : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (ht : 0 < t)
    (hw : ERealFunction.CoordinateDifferentiableAt (fun v ↦ directionalDifferenceQuotientAt f x v t) w)
    (htrans : ERealFunction.CoordinateDifferentiableAt f (x + t • w)) :
    ERealFunction.coordinateGradientAt hw = ERealFunction.coordinateGradientAt htrans := by
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using (ReasLib.properConvexFunctionOn_univ_of_jensen f hf).1
  apply ERealFunction.eq_coordinateGradient_of_mem_subgradientPreimage hfConv htrans
  have hgrad := htrans.hasCoordinateGradientAt
  rw [← secantSubgradients_eq f x w ht hxFinite ⟨hgrad.1, hgrad.2.1⟩]
  exact ERealFunction.coordinateGradient_mem_subgradientPreimage
    (convex_secantQuotient hfConv hxFinite ht) hw

end ERealConvex
