/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Pairing
public import ReasLib.Analysis.Convex.Bifunction.Orientation
public import Mathlib.Analysis.Convex.Basic
import ReasLib.Data.EReal.WeightedSum

public import ReasLib.Analysis.Convex.Bifunction

/-!
# Primal and adjoint domains of bifunctions

The primal domain records parameters with a section that takes a value below
`⊤`. The adjoint domain records dual vectors with an adjoint section that takes
a value above `⊥`. At a pair outside the respective domains the two Fenchel
pairings take opposite infinite values. Consequently a global pairing identity
requires the primal domain or the adjoint domain to be the whole space.

The module also describes effective domains and properness for convex and
concave bifunctions. For a saddle kernel, the effective domain is the product
of the coordinate domains where every value in the corresponding slice avoids
the relevant infinite endpoint. For a globally concave-convex kernel, both
coordinate domains and their product are convex, and the kernel is finite on
that product.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

open scoped Matrix

/-- The domain (in the `u`-variable) of a bifunction `F : U → X → EReal`: those `u` for which the
function `x ↦ F u x` is not identically `+∞` (equivalently, there exists `x` with `F u x ≠ +∞`). -/
def bifunctionDom {U X : Type*} (F : U → X → EReal) : Set U :=
  {u | ∃ x : X, F u x ≠ ⊤}

/-- The `-∞`-effective domain (in the first variable) of a bifunction `F : U → X → EReal`:
those `u` for which there exists `x` with `F u x ≠ -∞`. This is used for concave/negated
bifunctions such as inverses of convex bifunctions. -/
def bifunctionDomBot {U X : Type*} (F : U → X → EReal) : Set U :=
  {u | ∃ x : X, F u x ≠ ⊥}

namespace Bifunction

variable {m n : ℕ}

/-- A parameter belongs to the domain exactly when its decision slice has nonempty
effective domain. -/
theorem mem_dom_iff_sliceEffectiveDomain_nonempty {U : Type*}
    (F : U → (Fin n → ℝ) → EReal) (u : U) :
    u ∈ bifunctionDom F ↔ (effectiveDomain Set.univ (F u)).Nonempty := by
  simp [bifunctionDom, effectiveDomain_eq, Set.Nonempty, lt_top_iff_ne_top]

/-- Outside the parameter domain, a decision slice is identically positive infinity. -/
theorem slice_eq_top_off_dom {U X : Type*} (F : U → X → EReal)
    (u : U) (hu : u ∉ bifunctionDom F) : F u = fun _ => ⊤ := by
  funext x
  by_contra hx
  exact hu ⟨x, hx⟩

/-- The primal domain consists of parameters whose section has a value
different from top. -/
def primalDom (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Set (Fin m → ℝ) :=
  bifunctionDom F

/-- The adjoint domain consists of objective dual vectors whose adjoint section
has a value different from bottom. -/
def adjointDom (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Set (Fin n → ℝ) :=
  {xStar | ∃ uStar, adjointCoord F xStar uStar ≠ ⊥}

/-- Outside the adjoint domain, the whole adjoint section is bottom. -/
theorem adjointCoord_eq_bot_off_domain {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {xStar : Fin n → ℝ} (hx : xStar ∉ adjointDom F) :
    ∀ uStar, adjointCoord F xStar uStar = ⊥ := by
  intro uStar
  by_contra h
  exact hx ⟨uStar, h⟩

/-- Outside the primal domain, the primal section is constantly top and its
Fenchel pairing is constantly bottom. -/
theorem primalCollapse_off_domain {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} (hu : u ∉ primalDom F) :
    (∀ x, F u x = ⊤) ∧ (∀ xStar, ERealConvex.fenchelConjugate (F u) xStar = ⊥) := by
  have hTop (x : Fin n → ℝ) : F u x = ⊤ := by
    exact congrFun (slice_eq_top_off_dom F u hu) x
  refine ⟨hTop, fun xStar => ?_⟩
  have hSection : F u = constPosInf n := funext hTop
  rw [hSection]
  exact fenchelConjugate_constPosInf_apply n xStar

private theorem adjointCollapse_off_domain {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {xStar : Fin n → ℝ} (hx : xStar ∉ adjointDom F) :
    (∀ uStar, adjointCoord F xStar uStar = ⊥) ∧
      (∀ u, adjointPairingCoord F u xStar = ⊤) :=
  ⟨adjointCoord_eq_bot_off_domain hx,
    adjointPairingCoord_eq_top_of_adjoint_eq_bot (adjointCoord_eq_bot_off_domain hx)⟩

/-- A Fenchel pairing represented by a square-coordinate kernel without bottom
values has full primal parameter domain. -/
theorem primalDom_eq_univ_of_pairing_ne_bot {K F : (Fin n → ℝ) → (Fin n → ℝ) → EReal}
    (hRep : K = fun u xStar => ERealConvex.fenchelConjugate (F u) xStar)
    (hNoBot : ∀ u xStar, K u xStar ≠ ⊥) :
    primalDom F = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  by_contra hu
  apply hNoBot u 0
  rw [hRep]
  exact (primalCollapse_off_domain hu).2 0

/-- Full primal domain gives a non-top witness in every section. -/
theorem exists_ne_top_of_primalDom_eq_univ {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hDom : primalDom F = Set.univ) :
    ∀ u, ∃ x, F u x ≠ ⊤ := by
  intro u
  change u ∈ primalDom F
  rw [hDom]
  exact Set.mem_univ u

/-- Full primal domain ensures that every translated and tilted zero-section
infimum differs from top. -/
theorem sInf_translateTilt_zero_ne_top_of_fullDomain
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hDom : primalDom F = Set.univ) :
    ∀ u xStar, sInf (Set.range (translatedTiltedBifunction F u xStar 0)) ≠ ⊤ := by
  intro u xStar
  obtain ⟨x, hx⟩ := exists_ne_top_of_primalDom_eq_univ hDom u
  have hValue : translatedTiltedBifunction F u xStar 0 x ≠ ⊤ := by
    unfold translatedTiltedBifunction
    rw [translateTilt_zero]
    change F u x - ↑(x ⬝ᵥ xStar) ≠ ⊤
    simpa [sub_eq_add_neg] using
      (EReal.add_ne_top hx (EReal.coe_ne_top (-(x ⬝ᵥ xStar))))
  exact ne_top_of_le_ne_top hValue (sInf_le ⟨x, rfl⟩)

/-- Full primal domain also gives full strict primal domain, where the
section contains a value strictly below top. -/
theorem strictPrimalDom_eq_univ_of_fullDomain {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hDom : primalDom F = Set.univ) :
    {u | ∃ x, F u x < ⊤} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨x, hx⟩ := exists_ne_top_of_primalDom_eq_univ hDom u
  exact ⟨x, lt_top_iff_ne_top.mpr hx⟩

/-- A single non-top primal value ensures that for each objective dual vector,
some section has non-bottom Fenchel pairing. -/
theorem pairingDom_eq_univ_of_primalWitness {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hWitness : ∃ u x, F u x ≠ ⊤) :
    {xStar | ∃ u, ERealConvex.fenchelConjugate (F u) xStar ≠ ⊥} = Set.univ := by
  obtain ⟨u, x, hx⟩ := hWitness
  exact Set.eq_univ_of_forall fun xStar =>
    ⟨u, fenchelConjugate_ne_bot_of_exists_ne_top n (F u) ⟨x, hx⟩ xStar⟩

end Bifunction

/-- Outside both domains, the primal section is top and the adjoint section is
bottom. Their Fenchel and adjoint pairings are bottom and top, respectively. -/
theorem oppositeInfinities_off_both_convexBifunctionDomains {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {u : Fin m → ℝ} {xStar : Fin n → ℝ}
    (hu : u ∉ Bifunction.primalDom F) (hx : xStar ∉ Bifunction.adjointDom F) :
    (∀ x, F u x = ⊤) ∧ (∀ uStar, Bifunction.adjointCoord F xStar uStar = ⊥) ∧
      ERealConvex.fenchelConjugate (F u) xStar = ⊥ ∧ Bifunction.adjointPairingCoord F u xStar = ⊤ := by
  obtain ⟨hPrimal, hPairing⟩ := Bifunction.primalCollapse_off_domain hu
  obtain ⟨hAdjoint, hAdjointPairing⟩ := Bifunction.adjointCollapse_off_domain hx
  exact ⟨hPrimal, hAdjoint, hPairing xStar, hAdjointPairing u⟩

namespace Bifunction

/-- The pairing identity is impossible at a point outside both domains, where the two
pairings attain opposite infinities. -/
theorem false_of_innerProductEquation_off_domains
    {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {xStar : Fin n → ℝ}
    (hInner : HasInnerProductEquation F) (hu : u ∉ primalDom F) (hx : xStar ∉ adjointDom F) :
    False := by
  obtain ⟨_, _, hPrimal, hAdjoint⟩ := oppositeInfinities_off_both_convexBifunctionDomains hu hx
  have hEq := hInner u xStar
  rw [hPrimal, hAdjoint] at hEq
  exact bot_ne_top hEq

/-- If both the primal and adjoint domains omit a point, the global pairing identity fails. -/
theorem not_hasInnerProductEquation_of_nonfull_domains :
    ∀ {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal},
      primalDom F ≠ Set.univ → adjointDom F ≠ Set.univ → ¬HasInnerProductEquation F := by
  intro m n F hDom hAdjDom hInner
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem (primalDom F)).mp hDom
  obtain ⟨xStar, hx⟩ := (Set.ne_univ_iff_exists_notMem (adjointDom F)).mp hAdjDom
  exact false_of_innerProductEquation_off_domains hInner hu hx

/-- The global pairing identity forces either full primal domain or full adjoint domain. -/
theorem fullDomain_or_fullAdjoint_of_innerProductEquation
    {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hInner : HasInnerProductEquation F) :
    primalDom F = Set.univ ∨ adjointDom F = Set.univ := by
  by_cases hDom : primalDom F = Set.univ
  · exact Or.inl hDom
  · exact Or.inr (by
      by_contra hAdjDom
      exact not_hasInnerProductEquation_of_nonfull_domains hDom hAdjDom hInner)

end Bifunction

namespace Bifunction

/-- First coordinates where the kernel stays strictly above bottom for every second coordinate. -/
def saddleFirstDomain {U X : Type*} (K : U → X → EReal) : Set U :=
  {u | ∀ x, ⊥ < K u x}

/-- Second coordinates where the kernel stays strictly below top for every first coordinate. -/
def saddleSecondDomain {U X : Type*} (K : U → X → EReal) : Set X :=
  {x | ∀ u, K u x < ⊤}

/-- Membership in the first saddle domain is uniform strict separation from bottom. -/
theorem mem_saddleFirstDomain {U X : Type*} {K : U → X → EReal} {u : U} :
    u ∈ saddleFirstDomain K ↔ ∀ x, ⊥ < K u x :=
  Iff.rfl

/-- Membership in the second saddle domain is uniform strict separation from top. -/
theorem mem_saddleSecondDomain {U X : Type*} {K : U → X → EReal} {x : X} :
    x ∈ saddleSecondDomain K ↔ ∀ u, K u x < ⊤ :=
  Iff.rfl

/-- The saddle effective domain is the product of the two uniform coordinate domains. -/
def saddleEffectiveDomain {U X : Type*} (K : U → X → EReal) : Set (U × X) :=
  saddleFirstDomain K ×ˢ saddleSecondDomain K

/-- The finiteness locus consists of pairs at which the kernel avoids both infinite endpoints. -/
def saddleFinitenessDomain {U X : Type*} (K : U → X → EReal) : Set (U × X) :=
  {p | K p.1 p.2 ≠ ⊤ ∧ K p.1 p.2 ≠ ⊥}

/-- A saddle kernel is proper when its product effective domain is nonempty. -/
def IsProperSaddleFunction {U X : Type*} (K : U → X → EReal) : Prop :=
  saddleEffectiveDomain K ≠ ∅

/-- The first saddle domain is the intersection of the strict lower loci of all first sections. -/
theorem saddleFirstDomain_eq_iInter {U X : Type*} (K : U → X → EReal) :
    saddleFirstDomain K = ⋂ x, {u | ⊥ < K u x} := by
  ext u
  simp only [mem_saddleFirstDomain, Set.mem_iInter, Set.mem_setOf_eq]

/-- The second saddle domain is the intersection of the strict upper loci of all second sections. -/
theorem saddleSecondDomain_eq_iInter {U X : Type*} (K : U → X → EReal) :
    saddleSecondDomain K = ⋂ u, {x | K u x < ⊤} := by
  ext x
  simp only [mem_saddleSecondDomain, Set.mem_iInter, Set.mem_setOf_eq]

/-- At a pair of points in the respective uniform coordinate domains, the kernel avoids
both infinite endpoints. -/
theorem ne_top_and_ne_bot_of_mem_saddleDomains {U X : Type*} {K : U → X → EReal}
    {u : U} {x : X} (hu : u ∈ saddleFirstDomain K) (hx : x ∈ saddleSecondDomain K) :
    K u x ≠ ⊤ ∧ K u x ≠ ⊥ :=
  ⟨(mem_saddleSecondDomain.mp hx u).ne, (mem_saddleFirstDomain.mp hu x).ne'⟩

/-- The saddle effective domain is contained in the finiteness locus of the kernel. -/
theorem saddleEffectiveDomain_subset_finitenessDomain {U X : Type*} (K : U → X → EReal) :
    saddleEffectiveDomain K ⊆ saddleFinitenessDomain K := by
  intro p hp
  obtain ⟨hu, hx⟩ := Set.mem_prod.mp hp
  exact ne_top_and_ne_bot_of_mem_saddleDomains hu hx

private theorem convex_bot_lt_locus {U : Type*} [AddCommMonoid U] [Module ℝ U]
    {f : U → EReal} (h : ERealFunction.IsJensenConcaveOn Set.univ f) :
    Convex ℝ {u | ⊥ < f u} := by
  intro x hx y hy a b ha hb hab
  change ⊥ < f (a • x + b • y)
  exact lt_of_lt_of_le (EReal.bot_lt_weightedSum ha hb hx hy)
    (h (Set.mem_univ x) (Set.mem_univ y) ha hb hab (Set.mem_univ _))

private theorem convex_lt_top_locus {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (h : ERealFunction.IsJensenConvexOn Set.univ f) :
    Convex ℝ {x | f x < ⊤} := by
  intro x hx y hy a b ha hb hab
  change f (a • x + b • y) < ⊤
  exact lt_of_le_of_lt
    (h (Set.mem_univ x) (Set.mem_univ y) ha hb hab (Set.mem_univ _))
    (EReal.weightedSum_lt_top ha hb hx hy)

/-- The uniform first saddle domain is convex when every first section is globally
Jensen concave. -/
theorem convex_saddleFirstDomain {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    {K : U → X → EReal}
    (h : ∀ x, ERealFunction.IsJensenConcaveOn Set.univ (fun u => K u x)) :
    Convex ℝ (saddleFirstDomain K) := by
  rw [saddleFirstDomain_eq_iInter]
  exact convex_iInter fun x => convex_bot_lt_locus (h x)

/-- The uniform second saddle domain is convex when every second section is globally
Jensen convex. -/
theorem convex_saddleSecondDomain {U X : Type*} [AddCommMonoid X] [Module ℝ X]
    {K : U → X → EReal}
    (h : ∀ u, ERealFunction.IsJensenConvexOn Set.univ (K u)) :
    Convex ℝ (saddleSecondDomain K) := by
  rw [saddleSecondDomain_eq_iInter]
  exact convex_iInter fun u => convex_lt_top_locus (h u)

/-- A globally concave-convex kernel has convex coordinate saddle domains and a convex
product effective domain, on which every kernel value is finite. -/
theorem saddleDomains_convex_and_subset_finitenessDomain {U X : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (K : U → X → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K) :
    Convex ℝ (saddleFirstDomain K) ∧
      Convex ℝ (saddleSecondDomain K) ∧
      Convex ℝ (saddleEffectiveDomain K) ∧
      saddleEffectiveDomain K ⊆ saddleFinitenessDomain K := by
  have hFirst := convex_saddleFirstDomain (K := K) fun x => h.1 x (Set.mem_univ x)
  have hSecond := convex_saddleSecondDomain (K := K) fun u => h.2 u (Set.mem_univ u)
  exact ⟨hFirst, hSecond, hFirst.prod hSecond, saddleEffectiveDomain_subset_finitenessDomain K⟩

end Bifunction

section

variable {m n : ℕ}

/-- The uniform first-coordinate domain of the sectionwise Fenchel pairing of `F`. -/
def convexBifunctionDomain
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Set (Fin m → ℝ) :=
  Bifunction.saddleFirstDomain (convexBifunctionClosedKernel F)

/-- The uniform second-coordinate domain of the sectionwise Fenchel pairing of `F`. -/
def convexBifunctionKernelAdjointDomain
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Set (Fin n → ℝ) :=
  Bifunction.saddleSecondDomain (convexBifunctionClosedKernel F)

/-- Parameters at which some decision value of `F` lies strictly below top. -/
def convexBifunctionEffectiveDomain
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Set (Fin m → ℝ) :=
  {u | ∃ x, F u x < ⊤}

/-- The strict convex effective domain is the primal domain. -/
theorem convexBifunctionEffectiveDomain_eq_primalDom
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    convexBifunctionEffectiveDomain F = Bifunction.primalDom F := by
  ext u
  simp only [convexBifunctionEffectiveDomain, Bifunction.primalDom, bifunctionDom, Set.mem_setOf_eq,
    lt_top_iff_ne_top]

/-- Parameters at which some decision value of `G` lies strictly above bottom. -/
def concaveBifunctionEffectiveDomain
    (G : (Fin n → ℝ) → (Fin m → ℝ) → EReal) : Set (Fin n → ℝ) :=
  {xStar | ∃ uStar, ⊥ < G xStar uStar}

/-- Convex properness means that `F` avoids bottom and has a nonempty effective domain. -/
def IsProperConvexBifunction
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  (∀ u x, F u x ≠ ⊥) ∧ (convexBifunctionEffectiveDomain F).Nonempty

/-- Concave properness means that `G` avoids top and has a nonempty effective domain. -/
def IsProperConcaveBifunction
    (G : (Fin n → ℝ) → (Fin m → ℝ) → EReal) : Prop :=
  (∀ xStar uStar, G xStar uStar ≠ ⊤) ∧ (concaveBifunctionEffectiveDomain G).Nonempty

end

namespace Bifunction

variable {m n : ℕ}

/-- The first uniform saddle domain of the sectionwise Fenchel kernel is the primal
effective domain, where at least one decision value lies below top. -/
theorem saddleFirstDomain_closedKernel_eq_effectiveDomain
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    saddleFirstDomain (convexBifunctionClosedKernel F) = convexBifunctionEffectiveDomain F := by
  rw [convexBifunctionEffectiveDomain_eq_primalDom]
  ext u
  constructor
  · intro hu
    by_contra h
    exact (mem_saddleFirstDomain.mp hu 0).ne' ((primalCollapse_off_domain h).2 0)
  · rintro ⟨x, hx⟩
    exact mem_saddleFirstDomain.mpr fun xStar => bot_lt_iff_ne_bot.mpr
      (fenchelConjugate_ne_bot_of_exists_ne_top n (F u) ⟨x, hx⟩ xStar)

/-- When the sectionwise Fenchel kernel equals the coordinate adjoint pairing, its second
uniform saddle domain is the effective domain of the coordinate adjoint. -/
theorem saddleSecondDomain_closedKernel_eq_adjointEffectiveDomain
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hPairing : convexBifunctionClosedKernel F = adjointPairingCoord F) :
    saddleSecondDomain (convexBifunctionClosedKernel F) =
      concaveBifunctionEffectiveDomain (adjointCoord F) := by
  rw [hPairing]
  ext xStar
  constructor
  · intro hx
    by_contra h
    have hAllBot (uStar : Fin m → ℝ) : adjointCoord F xStar uStar = ⊥ := by
      by_contra hne
      exact h ⟨uStar, bot_lt_iff_ne_bot.mpr hne⟩
    exact (mem_saddleSecondDomain.mp hx 0).ne
      (adjointPairingCoord_eq_top_of_adjoint_eq_bot hAllBot 0)
  · rintro ⟨uStar, huStar⟩
    apply mem_saddleSecondDomain.mpr
    intro u
    rw [adjointPairingCoord, sInf_range]
    refine (iInf_le _ uStar).trans_lt ?_
    rw [sub_eq_add_neg]
    exact EReal.add_lt_top (EReal.coe_ne_top _)
      (by simpa using huStar.ne')

end Bifunction

namespace Bifunction

/-- The domain of an inverse consists of the second coordinates at which the original
bifunction has a value other than negative infinity. -/
theorem dom_inverse
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (H : U → X → EReal) :
    bifunctionDom (bifunctionInverse H) = {x : X | ∃ u : U, H u x ≠ ⊥} := by
  ext x
  simp [bifunctionDom, bifunctionInverse, EReal.neg_eq_top_iff]

/-- The bottom-excluding domain of an inverse consists of the second coordinates at which
the original bifunction has a value other than positive infinity. -/
theorem domBot_inverse
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (H : U → X → EReal) :
    bifunctionDomBot (bifunctionInverse H) = {x : X | ∃ u : U, H u x ≠ ⊤} := by
  ext x
  simp [bifunctionDomBot, bifunctionInverse, EReal.neg_eq_bot_iff]

end Bifunction
