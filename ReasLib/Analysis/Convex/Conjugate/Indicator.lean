/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.Conjugate.Bilinear
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Fenchel conjugates of indicators and support functions

The conjugate of an extended indicator is the support function of its set. On
real coordinate space, the extended-real support function of a convex set
conjugates to the indicator of its closure. With a bilinear pairing, the
indicator of a cone conjugates to the indicator of its polar under the
nonpositive pairing convention. For a subspace with the dot product, this
becomes the indicator of its orthogonal complement.

Consequently, the extended-real support function determines a closed convex
coordinate set, and more generally it determines the closure of a convex set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 12–14.
-/

@[expose] public section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The Fenchel conjugate of the extended indicator of a set is its support function
on the algebraic dual. -/
theorem conjugate_function_extendedIndicator_eq_support_function (C : Set E) :
    conjugate_function (δ_ C) = SupportFunction.support_function C := by
  funext y
  rw [conjugate_function_apply, SupportFunction.support_function_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro r ⟨x, rfl⟩
    by_cases hx : x ∈ C
    · simpa [extendedIndicator, hx] using
        (le_sSup ⟨x, hx, rfl⟩ :
          (y x : EReal) ≤ sSup ((fun x : E ↦ (y x : EReal)) '' C))
    · simp [extendedIndicator, hx]
  · refine sSup_le ?_
    rintro r ⟨x, hx, rfl⟩
    exact le_sSup (Set.mem_range.mpr ⟨x, by simp [extendedIndicator, hx]⟩)

/-- At every algebraic dual vector, the Fenchel conjugate of the extended indicator
of a set equals the value of its support function. -/
theorem conjugate_function_extendedIndicator_apply_eq_support_function (C : Set E)
    (y : Module.Dual ℝ E) :
    conjugate_function (δ_ C) y = SupportFunction.support_function C y := by
  simpa using congrFun (conjugate_function_extendedIndicator_eq_support_function C) y

/-- The Fenchel conjugate of an extended indicator is the supremum of the pairing values
on its set, with the empty supremum taken to be `⊥`. -/
theorem fenchelConjugateBilin_indicator_apply {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : Set E) (y : F) :
    fenchelConjugateBilin p (extendedIndicator K) y = sSup ((fun x => (p x y : EReal)) '' K) := by
  rw [fenchelConjugateBilin_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · simpa [extendedIndicator_of_mem hx] using
        (le_sSup (s := (fun z => (p z y : EReal)) '' K) ⟨x, hx, rfl⟩)
    · simp [extendedIndicator_of_not_mem hx, EReal.sub_top]
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    apply le_sSup
    exact ⟨x, by simp [extendedIndicator_of_mem hx]⟩

private theorem fenchelConjugateBilin_indicator_eq_zero_of_nonpos {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ E) (y : F)
    (hy : ∀ x ∈ K, p x y ≤ 0) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) y = 0 := by
  rw [fenchelConjugateBilin_indicator_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_nonpos.mpr (hy x hx)
  · exact le_sSup ⟨0, K.zero_mem, by simp⟩

private theorem fenchelConjugateBilin_indicator_eq_top_of_exists_pos {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ E) (y : F)
    (hy : ∃ x ∈ K, 0 < p x y) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) y = ⊤ := by
  obtain ⟨x, hx, hpos⟩ := hy
  rw [fenchelConjugateBilin_indicator_apply]
  refine sSup_eq_top.mpr ?_
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨0, ⟨0, K.zero_mem, by simp⟩, by simp⟩
  | coe r =>
    obtain ⟨t, ht, hrt⟩ := exists_pos_lt_mul hpos r
    refine ⟨(p (t • x) y : EReal), ⟨t • x, K.smul_mem ht.le hx, rfl⟩, ?_⟩
    simpa [smul_eq_mul] using EReal.coe_lt_coe hrt
  | top => exact (lt_irrefl _ hb).elim


/-- The Fenchel conjugate of the extended indicator of a pointed cone is the indicator
of its signed dual under the negative pairing. -/
theorem fenchelConjugateBilin_indicator_pointedCone {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (K : PointedCone ℝ E) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) =
      extendedIndicator (PointedCone.dual (-p) (K : Set E) : Set F) := by
  funext y
  by_cases hy : y ∈ PointedCone.dual (-p) (K : Set E)
  · rw [extendedIndicator_of_mem hy]
    refine fenchelConjugateBilin_indicator_eq_zero_of_nonpos p K y (fun x hx => ?_)
    simpa using (PointedCone.mem_dual.mp hy hx)
  · rw [extendedIndicator_of_not_mem hy]
    apply fenchelConjugateBilin_indicator_eq_top_of_exists_pos p K y
    by_contra! hn
    apply hy
    exact PointedCone.mem_dual.mpr fun x hx => by simpa using hn x hx
section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]


/-- Membership in the dual cone `ProperCone.dual (-p) K` is exactly the inequality
`p x y ≤ 0` for all `x ∈ K`. -/
lemma ProperCone.mem_dual_neg_iff {F : Type*}
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [(-p).IsContPerfPair] (K : ProperCone ℝ E) {y : F} :
    y ∈ ProperCone.dual (-p) (K : Set E) ↔ ∀ x ∈ (K : Set E), p x y ≤ 0 := by
  constructor
  · intro hy x hx
    have hneg : 0 ≤ (-p) x y := hy hx
    have hneg' : 0 ≤ -(p x y) := by simpa using hneg
    exact (neg_nonneg).1 hneg'
  · intro hy x hx
    have h : p x y ≤ 0 := hy x hx
    have hneg : 0 ≤ -(p x y) := (neg_nonneg).2 h
    simpa using hneg


/-- The Fenchel conjugate of the extended indicator of a proper cone is the indicator
of its dual under the negative of the pairing. -/
lemma fenchelConjugateBilin_indicator_properCone {F : Type*}
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [(-p).IsContPerfPair] (K : ProperCone ℝ E) :
    fenchelConjugateBilin p (extendedIndicator (K : Set E)) =
      extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F) := by
  exact fenchelConjugateBilin_indicator_pointedCone p K.toSubmodule


/-- For a proper cone under a continuous perfect pairing with negative sign, its polar is
nonempty, closed and convex, its bipolar is the original cone, and the two extended
indicators are Fenchel conjugates under the pairing and its flip. -/
theorem polarCone_polar_polar_eq_and_indicator_conjugate {F : Type*}
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [(-p).IsContPerfPair] (K : ProperCone ℝ E) :
    ((ProperCone.dual (-p) (K : Set E) : Set F).Nonempty ∧
        IsClosed (ProperCone.dual (-p) (K : Set E) : Set F) ∧
        Convex ℝ (ProperCone.dual (-p) (K : Set E) : Set F)) ∧
      ProperCone.dual (-p).flip (ProperCone.dual (-p) (K : Set E) : Set F) = K ∧
      fenchelConjugateBilin p (extendedIndicator (K : Set E)) =
          extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F) ∧
        fenchelConjugateBilin p.flip
            (extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F)) =
          extendedIndicator (K : Set E) := by
  have hbipolar := ProperCone.dual_flip_dual (-p) K
  refine ⟨⟨(ProperCone.dual (-p) (K : Set E)).nonempty,
    (ProperCone.dual (-p) (K : Set E)).isClosed, (ProperCone.dual (-p) (K : Set E)).convex⟩,
    hbipolar, fenchelConjugateBilin_indicator_properCone p K, ?_⟩
  calc
    fenchelConjugateBilin p.flip
        (extendedIndicator (ProperCone.dual (-p) (K : Set E) : Set F)) =
      extendedIndicator (ProperCone.dual (-p).flip
        (ProperCone.dual (-p) (K : Set E) : Set F) : Set E) :=
      fenchelConjugateBilin_indicator_pointedCone p.flip
        (ProperCone.dual (-p) (K : Set E)).toSubmodule
    _ = extendedIndicator (K : Set E) := by rw [hbipolar]

end

namespace ERealConvex

/-- The coordinate Fenchel conjugate of an extended indicator is the supremum of the
extended-real pairings over the set. Off-set points contribute bottom. -/
theorem fenchelConjugate_extendedIndicator_eq_sSup {n : ℕ} (C : Set (Fin n → ℝ))
    (p : Fin n → ℝ) :
    fenchelConjugate (extendedIndicator C) p = sSup ((fun x => ((dotProduct x p : ℝ) : EReal)) '' C) := by
  rw [fenchelConjugate_eq_conjugate_function, conjugate_function_extendedIndicator_eq_support_function]
  exact SupportFunction.coordinate_apply C p

/-- For a nonempty set with bounded pairings in direction `xStar`, the conjugate of
its extended indicator at `xStar` equals its real support coerced to `EReal`. -/
theorem fenchelConjugate_extendedIndicator_eq_coe_supportFunction {n : ℕ} (C : Set (Fin n → ℝ))
    (xStar : Fin n → ℝ) (hCne : C.Nonempty)
    (hbdd : BddAbove ((fun x => dotProduct x xStar) '' C)) :
    fenchelConjugate (extendedIndicator C) xStar = (supportFunction C xStar : EReal) := by
  rw [fenchelConjugate_extendedIndicator_eq_sSup, ← SupportFunction.coordinate_apply]
  exact SupportFunction.coordinate_eq_coe_supportFunction C xStar hCne hbdd

/-- If a nonempty set has bounded pairings in every direction, the Fenchel conjugate
of its extended indicator is the coerced real support function. -/
theorem fenchelConjugate_extendedIndicator_eq_coe_support {n : ℕ} (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hCbd : ∀ xStar : Fin n → ℝ, BddAbove ((fun x => dotProduct x xStar) '' C)) :
    fenchelConjugate (extendedIndicator C) = fun xStar => (supportFunction C xStar : EReal) := by
  funext xStar
  exact fenchelConjugate_extendedIndicator_eq_coe_supportFunction C xStar hCne (hCbd xStar)

/-- The coordinate Fenchel conjugate of an extended indicator is the extended-real support
function of the set. -/
theorem fenchelConjugate_extendedIndicator_eq_coordinate {n : ℕ} (C : Set (Fin n → ℝ)) :
    fenchelConjugate (extendedIndicator C) = SupportFunction.coordinate C := by
  funext p
  rw [fenchelConjugate_extendedIndicator_eq_sSup, SupportFunction.coordinate_apply]

/-- If a nonempty set has bounded pairings in every direction, the conjugate of its
coerced real support function is the closed convex envelope of its extended indicator. -/
theorem conjugate_coe_supportFunction_eq_clConv {n : ℕ} (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hCbd : ∀ p : Fin n → ℝ, BddAbove ((fun x => dotProduct x p) '' C)) :
    fenchelConjugate (fun p => (supportFunction C p : EReal)) = clConv n (extendedIndicator C) := by
  rw [← fenchelConjugate_extendedIndicator_eq_coe_support C hCne hCbd,
    fenchelConjugate_biconjugate_eq_clConv]

/-- The closed convex envelope of the extended indicator of a convex coordinate set is the
extended indicator of its closure. -/
theorem clConv_extendedIndicator {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) :
    clConv n (extendedIndicator C) = extendedIndicator (closure C) := by
  funext x
  by_cases hx : x ∈ closure C
  · rw [extendedIndicator_of_mem hx]
    refine le_antisymm ?_ ?_
    · -- Every affine minorant is nonpositive on the closure.
      unfold clConv
      refine sSup_le ?_
      rintro y ⟨h, hh, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (h.nonpos_on_closure_of_le_extendedIndicator hh x hx)
    · -- The constant zero affine map attains the bound.
      let h₀ := AffineMap.const ℝ (Fin n → ℝ) (0 : ℝ)
      have hh₀ := (coe_le_extendedIndicator_iff (C := C) (g := h₀)).2
        (fun y _ => by simp [h₀])
      simpa [h₀] using affine_le_clConv n (extendedIndicator C) h₀ hh₀ x
  · -- Outside the closure the affine minorants exceed every real height.
    rw [extendedIndicator_of_not_mem hx]
    refine (EReal.eq_top_iff_forall_lt _).2 fun μ => ?_
    obtain ⟨h, hh, hμ⟩ := hC.exists_affine_le_extendedIndicator_gt hx μ
    exact hμ.trans_le (affine_le_clConv n (extendedIndicator C) h hh x)

/-- For a nonempty convex coordinate set with bounded pairings in every direction, the
conjugate of the coerced real support function is the affine envelope of the extended
indicator, which in turn is the extended indicator of the closure. -/
theorem conjugate_coe_supportFunction_eq_closure_chain {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C) (hCne : C.Nonempty)
    (hCbd : ∀ p : Fin n → ℝ, BddAbove ((fun x => dotProduct x p) '' C)) :
    fenchelConjugate (fun p => (supportFunction C p : EReal)) = clConv n (extendedIndicator C) ∧
      clConv n (extendedIndicator C) = extendedIndicator (closure C) :=
  ⟨conjugate_coe_supportFunction_eq_clConv C hCne hCbd, clConv_extendedIndicator C hC⟩

/-- The coordinate Fenchel conjugate of the extended-real support function of a convex set
is the extended indicator of its closure. -/
theorem conjugate_support_eq_extendedIndicator_closure {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C) :
    fenchelConjugate (SupportFunction.coordinate C) = extendedIndicator (closure C) := by
  rw [← fenchelConjugate_extendedIndicator_eq_coordinate,
    fenchelConjugate_biconjugate_eq_clConv, clConv_extendedIndicator C hC]

/-- The extended indicator and extended-real support function of a closed convex coordinate
set are Fenchel conjugates of each other. -/
theorem indicator_support_conjugate_pair {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C) (hCclosed : IsClosed C) :
    fenchelConjugate (extendedIndicator C) = SupportFunction.coordinate C ∧
      fenchelConjugate (SupportFunction.coordinate C) = extendedIndicator C :=
  ⟨fenchelConjugate_extendedIndicator_eq_coordinate C,
    by simpa only [hCclosed.closure_eq] using conjugate_support_eq_extendedIndicator_closure C hC⟩

end ERealConvex

open scoped Matrix

/-- The coordinate Fenchel conjugate of the extended indicator of a subspace is the
extended indicator of its orthogonal complement. -/
theorem fenchelConjugate_extendedIndicator_submodule (n : Nat) (L : Submodule ℝ (Fin n → Real)) :
    ERealConvex.fenchelConjugate (extendedIndicator (L : Set (Fin n → Real))) =
      extendedIndicator {xStar : Fin n → Real | ∀ x : Fin n → Real, x ∈ L → x ⬝ᵥ xStar = 0} := by
  rw [ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate]
  have hCone : IsCone (L : Set (Fin n → Real)) :=
    isCone_iff_smul_mem.mpr (fun {a} _ {_} hx => L.smul_mem a hx)
  funext xStar
  rw [SupportFunction.coordinate,
    support_function_eq_indicatorFunction_polarCone _ hCone L.zero_mem]
  have hmem : dotProductEquiv ℝ (Fin n) xStar ∈ polar_cone (L : Set (Fin n → Real)) ↔
      ∀ x : Fin n → Real, x ∈ L → x ⬝ᵥ xStar = 0 := by
    rw [polar_cone_submodule_eq_dualAnnihilator]
    change dotProductEquiv ℝ (Fin n) xStar ∈ L.dualAnnihilator ↔ _
    rw [Submodule.mem_dualAnnihilator]
    change (∀ x ∈ L, xStar ⬝ᵥ x = 0) ↔ _
    simp only [dotProduct_comm xStar]
  by_cases hx : xStar ∈ {p : Fin n → Real | ∀ x : Fin n → Real, x ∈ L → x ⬝ᵥ p = 0}
  · rw [extendedIndicator_of_mem (hmem.mpr hx), extendedIndicator_of_mem hx]
  · rw [extendedIndicator_of_not_mem (fun h => hx (hmem.mp h)), extendedIndicator_of_not_mem hx]

namespace ERealConvex

/-- The conjugate of the constant zero function is the extended-real indicator of the origin. -/
lemma fenchelConjugate_const_zero {n : ℕ} :
    fenchelConjugate (fun _ : (Fin n → ℝ) => (0 : EReal)) =
      extendedIndicator ({0} : Set (Fin n → ℝ)) := by
  classical
  have hzero : (fun _ : Fin n → ℝ => (0 : EReal)) = extendedIndicator Set.univ := by
    funext x
    exact (extendedIndicator_of_mem (Set.mem_univ x)).symm
  rw [hzero, fenchelConjugate_extendedIndicator_eq_coordinate]
  funext p
  by_cases hp : p = 0
  · subst p
    rw [extendedIndicator_of_mem (Set.mem_singleton 0), SupportFunction.coordinate_apply]
    simp
  · rw [SupportFunction.coordinate_univ_eq_top_of_ne_zero hp,
      extendedIndicator_of_not_mem (fun h => hp (Set.mem_singleton_iff.mp h))]

/-- The conjugate of the extended-real indicator of the origin is the constant zero function. -/
lemma fenchelConjugate_indicator_zero {n : ℕ} :
    fenchelConjugate (extendedIndicator ({0} : Set (Fin n → ℝ))) = (fun _ => (0 : EReal)) := by
  rw [fenchelConjugate_extendedIndicator_eq_coordinate]
  funext p
  rw [SupportFunction.coordinate_apply]
  simp

end ERealConvex

namespace SupportFunction

/-- Closed convex sets in finite real coordinate space are determined by their extended-real
support functions. -/
lemma eq_of_coordinate_eq_of_closed_convex {n : ℕ}
    (S T : Set (Fin n → ℝ))
    (hSClosed : _root_.IsClosed S) (hSConv : Convex ℝ S)
    (hTClosed : _root_.IsClosed T) (hTConv : Convex ℝ T)
    (hSupport : SupportFunction.coordinate S = SupportFunction.coordinate T) :
    S = T := by
  apply extendedIndicator_injective
  calc
    extendedIndicator S = ERealConvex.fenchelConjugate (SupportFunction.coordinate S) :=
      (ERealConvex.indicator_support_conjugate_pair S hSConv hSClosed).2.symm
    _ = ERealConvex.fenchelConjugate (SupportFunction.coordinate T) := by rw [hSupport]
    _ = extendedIndicator T :=
      (ERealConvex.indicator_support_conjugate_pair T hTConv hTClosed).2

/-- If a convex set and a closed convex set have equal extended-real support functions,
the closure of the first set equals the second set. -/
lemma closure_eq_of_coordinate_eq {n : ℕ}
    (S T : Set (Fin n → ℝ))
    (hSConv : Convex ℝ S)
    (hTClosed : _root_.IsClosed T) (hTConv : Convex ℝ T)
    (hSupport : SupportFunction.coordinate S = SupportFunction.coordinate T) :
    closure S = T := by
  apply extendedIndicator_injective
  calc
    extendedIndicator (closure S) = ERealConvex.fenchelConjugate (SupportFunction.coordinate S) :=
      (ERealConvex.conjugate_support_eq_extendedIndicator_closure S hSConv).symm
    _ = ERealConvex.fenchelConjugate (SupportFunction.coordinate T) := by rw [hSupport]
    _ = extendedIndicator T :=
      (ERealConvex.indicator_support_conjugate_pair T hTConv hTClosed).2

end SupportFunction
