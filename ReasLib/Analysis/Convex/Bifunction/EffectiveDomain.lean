/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import ReasLib.Analysis.Convex.Bifunction.Orientation
import ReasLib.Data.EReal.WeightedSum

/-!
# Effective domains of bifunctions

For an extended-real-valued bifunction, the first effective domain consists of
rows whose values are strictly above `-∞`. The second consists of columns whose
values are strictly below `+∞`. Concavity in the first variable and convexity in
the second imply convexity of the respective domains.

In finite dimensions, if the product of the effective domains is nonempty,
then each domain has nonempty relative interior.
-/

@[expose] public section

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
  simp only [mem_saddleFirstDomain, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The second saddle domain is the intersection of the strict upper loci of all second sections. -/
theorem saddleSecondDomain_eq_iInter {U X : Type*} (K : U → X → EReal) :
    saddleSecondDomain K = ⋂ u, {x | K u x < ⊤} := by
  ext x
  simp only [mem_saddleSecondDomain, Set.mem_iInter, Set.mem_ofPred_eq]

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

/-- A whole-space concave-convex function with nonempty product domain has nonempty relative
interior in each effective coordinate domain. -/
theorem IsConcaveConvexOn.intrinsicInterior_effectiveDomains_nonempty
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : U → V → EReal} (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hdom : (saddleEffectiveDomain K).Nonempty) :
    (intrinsicInterior ℝ (saddleFirstDomain K)).Nonempty ∧
      (intrinsicInterior ℝ (saddleSecondDomain K)).Nonempty := by
  obtain ⟨⟨u, v⟩, hu, hv⟩ := hdom
  obtain ⟨hFirst, hSecond, _, _⟩ := saddleDomains_convex_and_subset_finitenessDomain K hK
  exact ⟨Set.Nonempty.intrinsicInterior hFirst ⟨u, hu⟩,
    Set.Nonempty.intrinsicInterior hSecond ⟨v, hv⟩⟩

end Bifunction
