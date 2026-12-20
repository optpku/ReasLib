/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Legendre.Subdifferential
public import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
import ReasLib.Analysis.Convex.Conjugate.Proper

/-!
# Legendre duality

For a lower semicontinuous proper convex function on a finite real coordinate space,
Legendre type on the interior of the effective domain is equivalent to the same
property for its Fenchel conjugate. The unique subgradient selections are inverse
homeomorphisms between the two interiors. A Legendre conjugate package records
well-definedness of the conjugate value on the image of the Legendre map.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 26.
-/

@[expose] public section

namespace ReasLib

open ERealConvex Set

/-- A Legendre conjugate relative to a pairing is represented by a map on the source
set and a function on its image. The value given by the pairing minus the source
function depends only on the image point. -/
structure LegendreConjugatePackageOn {X Y : Type*} (pair : X → Y → ℝ) (C : Set X) (f : X → EReal) where
  target : Set Y
  conjFun : Y → EReal
  toFun : X → Y
  image_eq : target = toFun '' C
  fiber_well_defined : ∀ ⦃x₁ x₂ xStar⦄,
      x₁ ∈ C →
      x₂ ∈ C →
      toFun x₁ = xStar →
      toFun x₂ = xStar →
      (((pair x₁ xStar : ℝ) : EReal) - f x₁) =
        (((pair x₂ xStar : ℝ) : EReal) - f x₂)
  value_eq : ∀ ⦃x⦄, x ∈ C → conjFun (toFun x) = (((pair x (toFun x) : ℝ) : EReal) - f x)

/-- A Legendre conjugate relative to a pairing, with an ambient inverse map that
takes the target back to the source and is inverse on the two distinguished sets. -/
structure InvolutiveLegendreTransformationOn {X Y : Type*}
    (pair : X → Y → ℝ) (C : Set X) (f : X → EReal)
    extends LegendreConjugatePackageOn pair C f where
  invFun : Y → X
  left_inv : ∀ ⦃x⦄, x ∈ C → invFun (toFun x) = x
  inv_mem : ∀ ⦃y⦄, y ∈ target → invFun y ∈ C
  right_inv : ∀ ⦃y⦄, y ∈ target → toFun (invFun y) = y

/-- Equip a Legendre conjugate with an ambient inverse using the source and target
round-trip laws and the inverse's target-to-source membership law. -/
def InvolutiveLegendreTransformationOn.ofInverse {X Y : Type*}
    {pair : X → Y → ℝ} {C : Set X} {f : X → EReal}
    (L : LegendreConjugatePackageOn pair C f) (inv : Y → X)
    (left_inv : ∀ ⦃x⦄, x ∈ C → inv (L.toFun x) = x)
    (inv_mem : ∀ ⦃y⦄, y ∈ L.target → inv y ∈ C)
    (right_inv : ∀ ⦃y⦄, y ∈ L.target → L.toFun (inv y) = y) :
    InvolutiveLegendreTransformationOn pair C f where
  toLegendreConjugatePackageOn := L
  invFun := inv
  left_inv := left_inv
  inv_mem := inv_mem
  right_inv := right_inv

/-- A supporting-slope selection on `C` gives a Legendre conjugate on its image,
with values given by the Fenchel conjugate. -/
noncomputable def LegendreConjugatePackageOn.ofFenchelSubgradient
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    (hf : ProperConvexFunctionOn Set.univ f) (grad : (Fin n → ℝ) → (Fin n → ℝ))
    (hgrad : ∀ x ∈ C, dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) :
    LegendreConjugatePackageOn (fun x y : Fin n → ℝ => dotProduct x y) C f := by
  have hvalue : ∀ x ∈ C, fenchelConjugate f (grad x) =
      ((dotProduct x (grad x) : ℝ) : EReal) - f x := by
    intro x hx
    have heq := (fenchelYoung_and_eq_iff_subgradient f hf x (grad x)).2.mpr (hgrad x hx)
    have hbot := hf.2.2 x (mem_univ x)
    have htop : f x ≠ ⊤ := by
      intro ht
      have hdual := (proper_fenchelConjugate_of_proper n hf).2.2 (grad x) (mem_univ _)
      rw [ht, EReal.top_add_of_ne_bot hdual] at heq
      exact EReal.coe_ne_top _ heq.symm
    have hreal := EReal.coe_toReal htop hbot
    rw [← hreal] at heq ⊢
    rw [← heq, EReal.add_sub_cancel_left]
  refine ⟨grad '' C, fenchelConjugate f, grad, rfl, ?_, fun {_} hx => hvalue _ hx⟩
  intro x y u hx hy hxu hyu
  simpa only [hxu, hyu] using (hvalue x hx).symm.trans (by rw [hxu, ← hyu]; exact hvalue y hy)

private theorem jensenProperConvex_of_proper {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) : IsJensenProperConvex f := by
  have hbot : ∀ x, f x ≠ ⊥ := fun x => hf.2.2 x (mem_univ x)
  refine ⟨⟨hbot, exists_point_ne_top_of_proper hf⟩, ?_⟩
  intro x y a b ha hb hab
  obtain rfl | ha := ha.eq_or_lt
  · have : b = 1 := by linarith
    simp [this]
  obtain rfl | hb := hb.eq_or_lt
  · have : a = 1 := by linarith
    simp [this]
  have ha' : 1 - b = a := by linarith
  simpa only [ha'] using
    (convexFunctionOn_iff_segment_inequality convex_univ hf.2.2).mp hf.1
      x (mem_univ x) y (mem_univ y) b hb (by linarith)

/-- A lower semicontinuous proper convex function on a finite real coordinate space
is of Legendre type on the interior of its effective domain if and only if its
Fenchel conjugate is of Legendre type there. In that case the unique supporting-slope
selections give mutual Legendre conjugates and restrict to inverse homeomorphisms
between the two interiors. -/
theorem legendreTypeOn_interior_iff_fenchelConjugate
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f) :
    let C : Set (Fin n → ℝ) := interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    let fStar : (Fin n → ℝ) → EReal := fenchelConjugate f
    let CStar : Set (Fin n → ℝ) :=
      interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) fStar)
    (IsLegendreTypeOn C f ↔ IsLegendreTypeOn CStar fStar) ∧
      (IsLegendreTypeOn C f →
        ∃ L : LegendreConjugatePackageOn (fun x xStar : Fin n → ℝ => dotProduct x xStar) C f,
          L.target = CStar ∧
          Set.EqOn L.conjFun fStar CStar ∧
          ∃ LStar :
              LegendreConjugatePackageOn
                (fun xStar x : Fin n → ℝ => dotProduct x xStar) CStar fStar,
            LStar.target = C ∧
            Set.EqOn LStar.conjFun f C ∧
            ∃ grad gradStar : (Fin n → ℝ) → (Fin n → ℝ),
              L.toFun = grad ∧
              LStar.toFun = gradStar ∧
              (∀ x ∈ C, dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) ∧
              (∀ ⦃x xStar⦄, x ∈ C →
                dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x →
                  xStar = grad x) ∧
              (∀ xStar ∈ CStar,
                dotProductEquiv ℝ (Fin n) (gradStar xStar) ∈ subgradientInequalitySet fStar xStar) ∧
              (∀ ⦃xStar x⦄, xStar ∈ CStar →
                dotProductEquiv ℝ (Fin n) x ∈ subgradientInequalitySet fStar xStar →
                  x = gradStar xStar) ∧
              ∃ h : {x // x ∈ C} ≃ₜ {xStar // xStar ∈ CStar},
                (∀ x : {x // x ∈ C}, ((h x : {xStar // xStar ∈ CStar}) : Fin n → ℝ) = grad x.1) ∧
                ∀ xStar : {xStar // xStar ∈ CStar},
                  ((h.symm xStar : {x // x ∈ C}) : Fin n → ℝ) = gradStar xStar.1) := by
  intro C fStar CStar
  have hp := properConvexFunctionOn_univ_of_jensen f hf
  have hpStar : ProperConvexFunctionOn Set.univ fStar := proper_fenchelConjugate_of_proper n hp
  have hsStar : LowerSemicontinuous fStar := (fenchelConjugate_closedConvex (n := n) (f := f)).1
  have hjStar := jensenProperConvex_of_proper hpStar
  have hc : ERealFunction.ClosedConvexFunction f := ⟨hp.1, hf_closed⟩
  have hcStar : ERealFunction.ClosedConvexFunction fStar := ⟨hpStar.1, hsStar⟩
  have hbi : fenchelConjugate fStar = f :=
    fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed hc.1
      (fun x => hp.2.2 x (mem_univ x))
  have hswap (x y : Fin n → ℝ) :
      dotProductEquiv ℝ (Fin n) y ∈ subgradientInequalitySet f x ↔
      dotProductEquiv ℝ (Fin n) x ∈ subgradientInequalitySet fStar y :=
    mem_subgradient_iff_mem_conjugate_subgradient f hc hp x y
  have transfer (g : (Fin n → ℝ) → EReal)
      (hg : ERealFunction.ClosedConvexFunction g) (hpg : ProperConvexFunctionOn Set.univ g)
      (hu : Relator.BiUnique (fun x u => u ∈ subgradientInequalitySet g x)) :
      Relator.BiUnique (fun x u => u ∈ subgradientInequalitySet (fenchelConjugate g) x) := by
    have hswapG := mem_subgradient_iff_mem_conjugate_subgradient g hg hpg
    constructor
    · intro x y u hx hy
      obtain ⟨z, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective u
      exact (dotProductEquiv ℝ (Fin n)).injective
        (hu.2 ((hswapG z x).mpr hx) ((hswapG z y).mpr hy))
    · intro x u v hu' hv
      obtain ⟨y, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective u
      obtain ⟨z, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective v
      exact congrArg (dotProductEquiv ℝ (Fin n))
        (hu.1 ((hswapG y x).mpr hu') ((hswapG z x).mpr hv))
  have hiff : IsLegendreTypeOn C f ↔ IsLegendreTypeOn CStar fStar := by
    have h1 := biUnique_subgradient_iff_legendreTypeOn_interior f hf hf_closed
    have h2 := biUnique_subgradient_iff_legendreTypeOn_interior fStar hjStar hsStar
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact ⟨transfer f hc hp, fun h => hbi ▸ transfer fStar hcStar hpStar h⟩
  refine ⟨hiff, ?_⟩
  intro hLeg
  have hs := ((legendreTypeOn_interior_iff f hf).mp hLeg).2
  have hs' := ((legendreTypeOn_interior_iff fStar hjStar).mp (hiff.mp hLeg)).2
  have hs_copy := hs
  have hs_copy' := hs'
  obtain ⟨_, _, grad, hgrad, huniq, _⟩ := hs_copy
  obtain ⟨_, _, gradStar, hgradStar, huniqStar, _⟩ := hs_copy'
  have hgradDual (x) (hx : x ∈ C) := (hswap x (grad x)).mp (hgrad x hx)
  have hgradPrimal (y) (hy : y ∈ CStar) := (hswap (gradStar y) y).mpr (hgradStar y hy)
  have hmaps (x) (hx : x ∈ C) : grad x ∈ CStar := by
    by_contra hn
    simpa [hs'.subgradient_eq_empty_of_not_mem_interior (grad x) hn] using hgradDual x hx
  have hmapsStar (y) (hy : y ∈ CStar) : gradStar y ∈ C := by
    by_contra hn
    simpa [hs.subgradient_eq_empty_of_not_mem_interior (gradStar y) hn] using hgradPrimal y hy
  have hinv (x) (hx : x ∈ C) : gradStar (grad x) = x :=
    (huniqStar (hmaps x hx) (hgradDual x hx)).symm
  have hinvStar (y) (hy : y ∈ CStar) : grad (gradStar y) = y :=
    (huniq (hmapsStar y hy) (hgradPrimal y hy)).symm
  have himage : grad '' C = CStar := by
    exact subset_antisymm (image_subset_iff.mpr hmaps)
      (fun y hy => ⟨gradStar y, hmapsStar y hy, hinvStar y hy⟩)
  have himageStar : gradStar '' CStar = C := by
    exact subset_antisymm (image_subset_iff.mpr hmapsStar)
      (fun x hx => ⟨grad x, hmaps x hx, hinv x hx⟩)
  let L := LegendreConjugatePackageOn.ofFenchelSubgradient hp grad hgrad
  let raw := LegendreConjugatePackageOn.ofFenchelSubgradient hpStar gradStar hgradStar
  let LStar : LegendreConjugatePackageOn (fun xStar x : Fin n → ℝ => dotProduct x xStar) CStar fStar :=
    { target := raw.target
      conjFun := raw.conjFun
      toFun := raw.toFun
      image_eq := raw.image_eq
      fiber_well_defined := by
        intro y z u hy hz hyu hzu
        simpa only [dotProduct_comm u y, dotProduct_comm u z] using raw.fiber_well_defined hy hz hyu hzu
      value_eq := by
        intro y hy
        simpa only [dotProduct_comm (raw.toFun y) y] using raw.value_eq hy }
  have hcont := hs.continuousOn_subgradientSelection hf_closed hgrad
  have hcontStar := hs'.continuousOn_subgradientSelection hsStar hgradStar
  let homeo : {x // x ∈ C} ≃ₜ {y // y ∈ CStar} :=
    { toFun := fun x => ⟨grad x.1, hmaps x.1 x.2⟩
      invFun := fun y => ⟨gradStar y.1, hmapsStar y.1 y.2⟩
      left_inv := fun x => Subtype.ext (hinv x.1 x.2)
      right_inv := fun y => Subtype.ext (hinvStar y.1 y.2)
      continuous_toFun := hcont.domRestrict.subtype_mk fun x => hmaps x.1 x.2
      continuous_invFun := hcontStar.domRestrict.subtype_mk fun y => hmapsStar y.1 y.2 }
  refine ⟨L, L.image_eq.trans himage, fun _ _ => rfl,
    LStar, LStar.image_eq.trans himageStar, ?_, grad, gradStar, rfl, rfl,
    hgrad, huniq, hgradStar, huniqStar, homeo, fun _ => rfl, fun _ => rfl⟩
  intro x _
  exact congrFun hbi x

/-- A supporting-slope selection for a proper convex function on a set gives a
Legendre conjugate on the image of the selection. Its values agree there with
the Fenchel conjugate, and its target is contained in the conjugate effective domain. -/
theorem legendreConjugate_exists_of_subgradientSelection
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f)
    (C : Set (Fin n → ℝ)) (grad : (Fin n → ℝ) → (Fin n → ℝ))
    (hm : ∀ x ∈ C, dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) :
    ∃ L : LegendreConjugatePackageOn (fun x y : Fin n → ℝ => dotProduct x y) C f,
      L.toFun = grad ∧ L.target = grad '' C ∧
      Set.EqOn L.conjFun (fenchelConjugate f) L.target ∧
      L.target ⊆ effectiveDomain Set.univ (fenchelConjugate f) := by
  let L := LegendreConjugatePackageOn.ofFenchelSubgradient hf grad hm
  refine ⟨L, rfl, rfl, fun _ _ => rfl, ?_⟩
  have hp : IsProperExtendedRealFunction f := by
    refine ⟨fun x => hf.2.2 x (mem_univ x), ?_⟩
    obtain ⟨x, hx⟩ := exists_point_ne_top_of_proper hf
    exact ⟨x, mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hx)⟩
  rintro _ ⟨x, hx, rfl⟩
  have hs := hm x hx
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain
    hp.effective_domain_nonempty] at hs
  have hc := mem_effective_domain_conjugate_function_of_mem_subdifferential f hp hs
  rw [effectiveDomain_univ_eq_effective_domain, mem_effective_domain,
    fenchelConjugate_eq_conjugate_function]
  exact mem_effective_domain.mp hc

/-- An involutive Legendre package realizes the subgradient when the function is convex
and its forward map gives the unique coordinate slope at each point with a nonempty
supporting-slope fiber. -/
structure RealizesSubgradientOn {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (L : InvolutiveLegendreTransformationOn (fun x y : Fin n → ℝ => dotProduct x y)
      {x | (subgradientInequalitySet f x).Nonempty} f) : Prop where
  convex : ConvexFunction f
  subgradient_mem :
    ∀ x : Fin n → ℝ, (subgradientInequalitySet f x).Nonempty →
      dotProductEquiv ℝ (Fin n) (L.toFun x) ∈ subgradientInequalitySet f x
  subgradient_unique :
    ∀ ⦃x u⦄, (subgradientInequalitySet f x).Nonempty →
      dotProductEquiv ℝ (Fin n) u ∈ subgradientInequalitySet f x → u = L.toFun x

/-- A function has an involutive Legendre transformation realizing its subgradient
when such a package exists on the set of points with nonempty supporting-slope fibers. -/
def LegendreWellDefinedInvolutory {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  ∃ L : InvolutiveLegendreTransformationOn (fun x y : Fin n → ℝ => dotProduct x y)
      {x | (subgradientInequalitySet f x).Nonempty} f,
    RealizesSubgradientOn f L

/-- Select a supporting slope in coordinates on the nonempty fibers and extend the selection
by zero elsewhere. -/
private noncomputable def selectedSubgradientVector {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if hx : (subgradientInequalitySet f x).Nonempty then
    (dotProductEquiv ℝ (Fin n)).symm hx.choose else 0

private theorem selectedSubgradientVector_mem {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {x : Fin n → ℝ} (hx : (subgradientInequalitySet f x).Nonempty) :
    dotProductEquiv ℝ (Fin n) (selectedSubgradientVector f x) ∈
      subgradientInequalitySet f x := by
  classical
  simpa [selectedSubgradientVector, hx] using hx.choose_spec

private theorem selectedSubgradientVector_unique {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hr : Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x))
    {x u : Fin n → ℝ} (hx : (subgradientInequalitySet f x).Nonempty)
    (hu : dotProductEquiv ℝ (Fin n) u ∈ subgradientInequalitySet f x) :
    u = selectedSubgradientVector f x :=
  (dotProductEquiv ℝ (Fin n)).injective (hr hu (selectedSubgradientVector_mem hx))

private theorem selectedSubgradientVector_injOn {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hl : Relator.LeftUnique (fun x u => u ∈ subgradientInequalitySet f x)) :
    Set.InjOn (selectedSubgradientVector f) {x | (subgradientInequalitySet f x).Nonempty} := by
  intro x hx y hy hxy
  exact hl (selectedSubgradientVector_mem hx)
    (hxy.symm ▸ selectedSubgradientVector_mem hy)

/-- The subgradient is realized by an involutive Legendre transformation exactly
when the function is convex and supporting slopes are unique in both directions. -/
theorem legendreWellDefinedInvolutory_iff_subgradient_biunique
    {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    LegendreWellDefinedInvolutory f ↔ ConvexFunction f ∧
      Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x) ∧
      Relator.LeftUnique (fun x u => u ∈ subgradientInequalitySet f x) := by
  classical
  let C : Set (Fin n → ℝ) := {x | (subgradientInequalitySet f x).Nonempty}
  constructor
  · rintro ⟨L, hL⟩
    have hvec {x : Fin n → ℝ} {u : Module.Dual ℝ (Fin n → ℝ)}
        (hu : u ∈ subgradientInequalitySet f x) :
        (dotProductEquiv ℝ (Fin n)).symm u = L.toFun x :=
      hL.subgradient_unique ⟨u, hu⟩ (by simpa using hu)
    refine ⟨hL.convex, ?_, ?_⟩
    · intro x u v hu hv
      exact (dotProductEquiv ℝ (Fin n)).symm.injective ((hvec hu).trans (hvec hv).symm)
    · intro x y u hx hy
      calc
        x = L.invFun (L.toFun x) := (L.left_inv ⟨u, hx⟩).symm
        _ = L.invFun (L.toFun y) := congrArg L.invFun ((hvec hx).symm.trans (hvec hy))
        _ = y := L.left_inv ⟨u, hy⟩
  · rintro ⟨hf, hr, hl⟩
    let selected := selectedSubgradientVector f
    let target := selected '' C
    have hpreimage {y} (hy : y ∈ target) : ∃ x ∈ C, selected x = y := hy
    let invFun (y : Fin n → ℝ) := if hy : y ∈ target then (hpreimage hy).choose else 0
    let conjFun (y : Fin n → ℝ) : EReal :=
      if y ∈ target then ((dotProduct (invFun y) y : ℝ) : EReal) - f (invFun y) else 0
    have hinj : Set.InjOn selected C := selectedSubgradientVector_injOn hl
    have himage {x} (hx : x ∈ C) : selected x ∈ target := ⟨x, hx, rfl⟩
    have hinv_mem {y} (hy : y ∈ target) : invFun y ∈ C := by
      simpa [invFun, hy] using (hpreimage hy).choose_spec.1
    have hright {y} (hy : y ∈ target) : selected (invFun y) = y := by
      simpa [invFun, hy] using (hpreimage hy).choose_spec.2
    have hleft {x} (hx : x ∈ C) : invFun (selected x) = x :=
      hinj (hinv_mem (himage hx)) hx (hright (himage hx))
    let L : LegendreConjugatePackageOn (fun x y : Fin n → ℝ => dotProduct x y) C f :=
      { target := target
        conjFun := conjFun
        toFun := selected
        image_eq := rfl
        fiber_well_defined := by
          intro x z y hx hz hxy hzy
          rw [hinj hx hz (hxy.trans hzy.symm)]
        value_eq := by
          intro x hx
          simp [conjFun, himage hx, hleft hx] }
    refine ⟨InvolutiveLegendreTransformationOn.ofInverse L invFun ?_ ?_ ?_, ?_⟩
    · intro x hx
      exact hleft hx
    · intro y hy
      exact hinv_mem hy
    · intro y hy
      exact hright hy
    · exact ⟨hf, fun _ hx => selectedSubgradientVector_mem hx,
        fun {_ _} hx hu => selectedSubgradientVector_unique hr hx hu⟩

end ReasLib
