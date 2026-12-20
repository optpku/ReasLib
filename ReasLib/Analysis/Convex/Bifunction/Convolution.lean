/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Sections
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Conjugate.Sum
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.LinearAlgebra.FinAppend
import Mathlib.Tactic.FinCases

/-!
# Infimal convolution of convex bifunctions

At each parameter, second-variable infimal convolution takes the infimum of the sum of
two slice values over all decompositions of the decision vector. If the two slices
avoid negative infinity, the parameter belongs to the domain of the convolution
exactly when both slices have nonempty effective domains.

For globally proper bifunctions with convex slices, the convolution has convex
slices and each slice's Fenchel conjugate is the sum of the input slice conjugates.
Joint convexity of the inputs also gives joint convexity of the convolution.
-/

@[expose] public section

open scoped Matrix

/-- Infimal convolution in the decision variable at each fixed parameter:
`(F₁ □ F₂) u x = inf_y (F₁ u (x - y) + F₂ u y)`. -/
noncomputable def bifunctionInfimalConvolutionInSecond
    {U X : Type*} [Sub X]
    (F₁ F₂ : U → X → EReal) : U → X → EReal :=
  fun u x => ⨅ y : X, F₁ u (x - y) + F₂ u y

/-- At a fixed parameter and decision, raw second-variable infimal convolution is the
indexed infimum over the second summand of the decision. -/
@[simp] theorem bifunctionInfimalConvolutionInSecond_apply {U X : Type*} [Sub X]
    (F G : U → X → EReal) (u : U) (x : X) :
    bifunctionInfimalConvolutionInSecond F G u x = ⨅ y : X, F u (x - y) + G u y :=
  rfl

/-- The second-variable infimal convolution of two globally proper, slice-wise convex
bifunctions minimizes the sum over all decompositions of the decision vector. -/
noncomputable def bifunctionInfimalConvolution {m n : ℕ}
    (F₁ F₂ : FiberwiseProperConvexBifunction m n) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  bifunctionInfimalConvolutionInSecond F₁.toFun F₂.toFun

/-- The Fenchel pairing of a decision slice with an algebraic dual vector is the supremum
`sup_x (xStar x - F u x)`. -/
noncomputable def bifunctionConvexSlicePairing
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (F : U → X → EReal) (u : U) (xStar : Module.Dual ℝ X) : EReal :=
  conjugate_function (F u) xStar

namespace Bifunction

/-- The slice Fenchel pairing is the supremum of the dual evaluation minus the slice value. -/
theorem slicePairing_eq_iSup {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X] (F : U → X → EReal) (u : U) (xStar : Module.Dual ℝ X) :
    bifunctionConvexSlicePairing F u xStar = ⨆ x, (xStar x : EReal) - F u x := by
  rw [bifunctionConvexSlicePairing, conjugate_function_apply, sSup_range]

/-- Evaluating the Fenchel conjugate at a dual coordinate vector gives the slice pairing
with the corresponding algebraic dual functional. -/
theorem slicePairing_eq_fenchelConjugate {U : Type*} {n : ℕ}
    [AddCommMonoid U] [Module ℝ U] (F : U → (Fin n → ℝ) → EReal)
    (u : U) (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    bifunctionConvexSlicePairing F u xStar =
      ERealConvex.fenchelConjugate (F u) ((dotProductEquiv ℝ (Fin n)).symm xStar) := by
  rw [bifunctionConvexSlicePairing, ERealConvex.fenchelConjugate_eq_conjugate_function]
  simp

/-- The slice of second-variable infimal convolution is the scalar infimal convolution
of the two slices. -/
theorem infimalConvolutionInSecond_slice {U X : Type*} [AddCommGroup X]
    (F G : U → X → EReal) (u : U) :
    bifunctionInfimalConvolutionInSecond F G u = infimal_convolution (F u) (G u) := by
  funext x
  have hparam : infimal_convolution (F u) (G u) x =
      sInf {r : EReal | ∃ y : X, r = G u y + F u (x - y)} :=
    infimal_convolution_eq_sInf_param (F u) (G u) x
  rw [hparam]
  change (⨅ y : X, F u (x - y) + G u y) = _
  rw [← sInf_range]
  congr 1
  ext r
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, add_comm _ _⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, add_comm _ _⟩

/-- Second-variable infimal convolution of the bundled bifunctions reduces to the
infimal convolution of their corresponding decision slices. -/
theorem infimalConvolution_slice {m n : ℕ} (F G : FiberwiseProperConvexBifunction m n)
    (u : Fin m → ℝ) :
    bifunctionInfimalConvolution F G u = infimal_convolution (F.toFun u) (G.toFun u) :=
  infimalConvolutionInSecond_slice F.toFun G.toFun u

/-- A parameter belongs to the domain of the second-variable infimal convolution of
two bifunctions at which both slices avoid bottom exactly when both slices have nonempty domains. -/
theorem mem_dom_infimalConvolution_iff {U X : Type*} [AddCommGroup X]
    (F G : U → X → EReal) (u : U) (hF : ∀ x, F u x ≠ ⊥) (hG : ∀ x, G u x ≠ ⊥) :
    u ∈ bifunctionDom (bifunctionInfimalConvolutionInSecond F G) ↔
      u ∈ bifunctionDom F ∧ u ∈ bifunctionDom G := by
  have hdom (H : U → X → EReal) : u ∈ bifunctionDom H ↔ (effective_domain (H u)).Nonempty := by
    change (∃ x, H u x ≠ ⊤) ↔ ∃ x, H u x < ⊤
    simp only [lt_top_iff_ne_top]
  rw [hdom, hdom F, hdom G, infimalConvolutionInSecond_slice,
    effective_domain_infimal_convolution_eq_sum (F u) (G u) hF hG]
  exact Set.image2_nonempty_iff

private theorem sliceProperConvex_of_mem_dom {m n : Nat}
    (F : FiberwiseProperConvexBifunction m n) (u : Fin m → ℝ)
    (hu : u ∈ bifunctionDom F.toFun) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (F.toFun u) := by
  have hconv : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (F.toFun u) := by
    exact (convexFunctionOn_univ_iff_is_convex_function _).2 (F.convex u)
  have hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → ℝ)) (F.toFun u)) := by
    exact (nonempty_epigraph_iff_nonempty_effectiveDomain Set.univ (F.toFun u)).mpr
      ((mem_dom_iff_sliceEffectiveDomain_nonempty F.toFun u).mp hu)
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), F.toFun u x ≠ (⊥ : EReal) := by
    intro x hx
    exact F.proper.1 u x
  exact ⟨hconv, hne, hnotbot⟩

private theorem infimalConvolution_slice_eq_top_of_missing_dom {m n : ℕ}
    (F G : FiberwiseProperConvexBifunction m n) (u : Fin m → ℝ)
    (h : u ∉ bifunctionDom F.toFun ∨ u ∉ bifunctionDom G.toFun) :
    bifunctionInfimalConvolution F G u = fun _ => ⊤ := by
  apply slice_eq_top_off_dom
  intro hu
  have hboth := (mem_dom_infimalConvolution_iff _ _ u (F.proper.1 u) (G.proper.1 u)).mp hu
  exact h.elim (fun hn => hn hboth.1) (fun hn => hn hboth.2)

/-- The second-variable infimal convolution is convex in each decision slice, its parameter
domain is the intersection of the input domains, and its slice Fenchel pairing is the sum
of the two input pairings. With ordinary extended-real addition, a missing slice contributes
an absorbing negative infinity to the sum. -/
theorem infimalConvolution_fiberwiseConvex_dom_pairing {m n : ℕ}
    (F₁ F₂ : FiberwiseProperConvexBifunction m n) :
    IsFiberwiseConvexBifunction (bifunctionInfimalConvolution F₁ F₂) ∧
      bifunctionDom (bifunctionInfimalConvolution F₁ F₂) =
        bifunctionDom F₁.toFun ∩ bifunctionDom F₂.toFun ∧
      (∀ (u : Fin m → ℝ) (xStar : Module.Dual ℝ (Fin n → ℝ)),
        bifunctionConvexSlicePairing (bifunctionInfimalConvolution F₁ F₂) u xStar =
          bifunctionConvexSlicePairing F₁.toFun u xStar +
            bifunctionConvexSlicePairing F₂.toFun u xStar) :=
  by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      rw [bifunctionInfimalConvolution, infimalConvolutionInSecond_slice]
      exact infimal_convolution.isConvex_of_ne_bot _ _ (F₁.convex u) (F₂.convex u)
        (F₁.proper.1 u) (F₂.proper.1 u)
    · ext u
      exact mem_dom_infimalConvolution_iff _ _ u (F₁.proper.1 u) (F₂.proper.1 u)
    · intro u xStar
      by_cases h₁ : u ∈ bifunctionDom F₁.toFun
      · by_cases h₂ : u ∈ bifunctionDom F₂.toFun
        · let f : Fin 2 → (Fin n → ℝ) → EReal :=
            fun i => if i = 0 then F₁.toFun u else F₂.toFun u
          have hf : ∀ i, ProperConvexFunctionOn Set.univ (f i) := by
            intro i
            fin_cases i
            · simpa [f] using sliceProperConvex_of_mem_dom F₁ u h₁
            · simpa [f] using sliceProperConvex_of_mem_dom F₂ u h₂
          simp only [slicePairing_eq_fenchelConjugate, bifunctionInfimalConvolution,
            infimalConvolutionInSecond_slice,
            infimal_convolution_eq_family_two (F₁.toFun u) (F₂.toFun u)]
          simpa [f, Fin.sum_univ_two] using
            congrFun (ERealConvex.conjugate_infConv_family_eq_sum f hf)
              ((dotProductEquiv ℝ (Fin n)).symm xStar)
        · simp only [slicePairing_eq_fenchelConjugate,
            infimalConvolution_slice_eq_top_of_missing_dom F₁ F₂ u (Or.inr h₂),
            slice_eq_top_off_dom F₂.toFun u h₂]
          simp [fenchelConjugate_eq_iSup]
      · simp only [slicePairing_eq_fenchelConjugate,
          infimalConvolution_slice_eq_top_of_missing_dom F₁ F₂ u (Or.inl h₁),
          slice_eq_top_off_dom F₁.toFun u h₁]
        simp [fenchelConjugate_eq_iSup]

/-- The frozen slice conjugate of a bifunction infimal convolution is the sum of the two frozen
slice conjugates. -/
lemma fenchelConjugate_infimalConvolution_slice
    {m n : Nat} (F₁ F₂ : FiberwiseProperConvexBifunction m n)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (bifunctionInfimalConvolution F₁ F₂ u) xStar =
      ERealConvex.fenchelConjugate (F₁.toFun u) xStar + ERealConvex.fenchelConjugate (F₂.toFun u) xStar := by
  let xDual : Module.Dual ℝ (Fin n → ℝ) := (dotProductEquiv ℝ (Fin n)) xStar
  have hpair :=
    (infimalConvolution_fiberwiseConvex_dom_pairing F₁ F₂).2.2 u xDual
  simpa [xDual, slicePairing_eq_fenchelConjugate] using hpair

/-- For jointly proper convex bifunctions, second-variable infimal convolution is jointly convex.
Its parameter domain is the intersection of the input domains, and each slice Fenchel pairing
is the sum of the two input pairings. -/
theorem infimalConvolution_convex_dom_pairing {m n : ℕ}
    (F G : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : ProperConvexBifunction F) (hG : ProperConvexBifunction G) :
    ConvexBifunction (bifunctionInfimalConvolutionInSecond F G) ∧
      bifunctionDom (bifunctionInfimalConvolutionInSecond F G) =
        bifunctionDom F ∩ bifunctionDom G ∧
      (∀ (u : Fin m → ℝ) (xStar : Module.Dual ℝ (Fin n → ℝ)),
        bifunctionConvexSlicePairing (bifunctionInfimalConvolutionInSecond F G) u xStar =
          bifunctionConvexSlicePairing F u xStar + bifunctionConvexSlicePairing G u xStar) := by
  let FP := FiberwiseProperConvexBifunction.ofProperConvexBifunction F hF
  let GP := FiberwiseProperConvexBifunction.ofProperConvexBifunction G hG
  refine ⟨?_, (infimalConvolution_fiberwiseConvex_dom_pairing FP GP).2⟩
  let U := Fin m → ℝ
  let X := Fin n → ℝ
  let e : (U × X) ≃ₗ[ℝ] (Fin (m + n) → ℝ) := Fin.appendLinearEquiv m n
  let left : U × (X × X) →ₗ[ℝ] U × X :=
    (LinearMap.fst ℝ U (X × X)).prod
      ((LinearMap.fst ℝ X X).comp (LinearMap.snd ℝ U (X × X)))
  let right : U × (X × X) →ₗ[ℝ] U × X :=
    (LinearMap.fst ℝ U (X × X)).prod
      ((LinearMap.snd ℝ X X).comp (LinearMap.snd ℝ U (X × X)))
  let addDecision : U × (X × X) →ₗ[ℝ] U × X := left + right -
    (LinearMap.fst ℝ U (X × X)).prod (0 : U × (X × X) →ₗ[ℝ] X)
  let kernel : U × (X × X) → EReal := fun p => F p.1 p.2.1 + G p.1 p.2.2
  have hgraph (H : U → X → EReal) (hH : ConvexBifunction H) :
      is_convex_function (bifunctionGraphFunction H) :=
    (convexFunctionOn_univ_iff_is_convex_function _).1 hH
  have hval (H : U → X → EReal) (p : U × X) :
      bifunctionGraphFunction H (e p) = H p.1 p.2 := by
    change bifunctionGraphFunction H (Fin.append p.1 p.2) = _
    simp [bifunctionGraphFunction]
  have hleft : is_convex_function (fun p : U × (X × X) => F p.1 p.2.1) := by
    have h := is_convex_function_precompose_affineMap (hgraph F hF.1)
      (e.toLinearMap.comp left).toAffineMap
    change is_convex_function (fun p : U × (X × X) => bifunctionGraphFunction F (e (p.1, p.2.1))) at h
    simpa only [hval] using h
  have hright : is_convex_function (fun p : U × (X × X) => G p.1 p.2.2) := by
    have h := is_convex_function_precompose_affineMap (hgraph G hG.1)
      (e.toLinearMap.comp right).toAffineMap
    change is_convex_function (fun p : U × (X × X) => bifunctionGraphFunction G (e (p.1, p.2.2))) at h
    simpa only [hval] using h
  have hk : is_convex_function kernel :=
    is_convex_function_pointwise_add hleft hright (fun p => FP.proper.1 p.1 p.2.1)
      (fun p => GP.proper.1 p.1 p.2.2)
  have hadd (p : U × (X × X)) : addDecision p = (p.1, p.2.1 + p.2.2) := by
    simp [addDecision, left, right]
  have hfib : fiberInfimum addDecision kernel =
      fun p => bifunctionInfimalConvolutionInSecond F G p.1 p.2 := by
    funext p
    rcases p with ⟨u, x⟩
    rw [fiberInfimum_apply, bifunctionInfimalConvolutionInSecond, ← sInf_range]
    congr 1
    ext r
    constructor
    · rintro ⟨⟨v, a, b⟩, hp, rfl⟩
      rw [hadd] at hp
      obtain ⟨rfl, hab⟩ := Prod.mk.inj hp
      have ha : a = x - b := eq_sub_of_add_eq hab
      subst a
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨(u, x - b, b), by simp [hadd], rfl⟩
  have hconv := is_convex_function_fiberInfimum_linearMap addDecision hk
  rw [hfib] at hconv
  apply (convexFunctionOn_univ_iff_is_convex_function _).2
  exact is_convex_function_precompose_affineMap hconv e.symm.toLinearMap.toAffineMap

end Bifunction
