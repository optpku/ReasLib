/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/DeltaFunctor/Basic.lean
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact Windows of Cohomological Delta Functors

This leaf names the six objects and five arrows around one connecting map in
the long exact sequence of a cohomological delta functor. It also packages the
map of windows induced by a morphism of delta functors.
-/

open CategoryTheory.ComposableArrows

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- The six-object, five-arrow window around the degree-`n` connecting map
associated to a short exact sequence. -/
@[stacks 010Q "exact window of a cohomological delta functor"]
def exactWindow (F : CohomologicalDeltaFunctor A B)
    {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    ComposableArrows B 5 :=
  mk₅ ((F.F n).obj.map S.f) ((F.F n).obj.map S.g) (F.δ hS n)
    ((F.F (n + 1)).obj.map S.f) ((F.F (n + 1)).obj.map S.g)

/-- A morphism of cohomological delta functors induces a morphism between
their exact windows. -/
@[stacks 010R "map of cohomological delta-functor exact windows"]
def exactWindowMap {F G : CohomologicalDeltaFunctor A B} (τ : Hom F G)
    {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    F.exactWindow hS n ⟶ G.exactWindow hS n :=
  ComposableArrows.homMk₅
    ((τ.app n).app S.X₁) ((τ.app n).app S.X₂) ((τ.app n).app S.X₃)
    ((τ.app (n + 1)).app S.X₁) ((τ.app (n + 1)).app S.X₂)
    ((τ.app (n + 1)).app S.X₃)
    ((τ.app n).naturality S.f) ((τ.app n).naturality S.g)
    (τ.comm hS n).w.symm
    ((τ.app (n + 1)).naturality S.f) ((τ.app (n + 1)).naturality S.g)

/-- The first nonnegative-degree exact window of a cohomological delta
functor. -/
@[stacks 010Q "low-degree window of a cohomological delta functor"]
abbrev lowDegreeWindow (F : CohomologicalDeltaFunctor A B)
    {S : ShortComplex A} (hS : S.ShortExact) : ComposableArrows B 5 :=
  F.exactWindow hS 0

/-- A morphism of cohomological delta functors induces a map of low-degree
exact windows. -/
@[stacks 010R "map of low-degree delta-functor windows"]
abbrev lowDegreeWindowMap {F G : CohomologicalDeltaFunctor A B} (τ : Hom F G)
    {S : ShortComplex A} (hS : S.ShortExact) :
    F.lowDegreeWindow hS ⟶ G.lowDegreeWindow hS :=
  exactWindowMap τ hS 0

end CategoryTheory.CohomologicalDeltaFunctor

universe v v' u u'

namespace CategoryTheory.CohomologicalDeltaFunctor

open Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  [Preadditive A] [Preadditive B] (F : CohomologicalDeltaFunctor A B)

/-- The second composite in the exact window vanishes. -/
@[reassoc]
lemma map_g_δ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (F.F n).obj.map S.g ≫ F.δ hS n = 0 :=
  (F.exact₅ hS n).toIsComplex.zero' 1 2 3

/-- The third composite in the exact window vanishes. -/
@[reassoc]
lemma δ_map_f {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    F.δ hS n ≫ (F.F (n + 1)).obj.map S.f = 0 :=
  (F.exact₅ hS n).toIsComplex.zero' 2 3 4

/-- Exactness of the three terms in a single degree. -/
lemma exact_map {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (S.map (F.F n).obj).Exact :=
  (F.exact₅ hS n).exact' 0 1 2

/-- `Fⁿ(X₁) → Fⁿ(X₂) → Fⁿ(X₃)` composes to zero (this needs no exactness: `Fⁿ` is additive). -/
@[reassoc (attr := simp)]
lemma map_f_comp_map_g {S : ShortComplex A} (n : ℕ) :
    (F.F n).obj.map S.f ≫ (F.F n).obj.map S.g = 0 := by
  rw [← Functor.map_comp, S.zero, Functor.map_zero]

/-- The short complex `Fⁿ(X₂) → Fⁿ(X₃) → Fⁿ⁺¹(X₁)`. -/
abbrev scδ₁ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : ShortComplex B :=
  ShortComplex.mk ((F.F n).obj.map S.g) (F.δ hS n) (F.map_g_δ hS n)

/-- The short complex `Fⁿ(X₃) → Fⁿ⁺¹(X₁) → Fⁿ⁺¹(X₂)`. -/
abbrev scδ₂ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : ShortComplex B :=
  ShortComplex.mk (F.δ hS n) ((F.F (n + 1)).obj.map S.f) (F.δ_map_f hS n)

lemma scδ₁_exact {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : (F.scδ₁ hS n).Exact :=
  (F.exact₅ hS n).exact' 1 2 3

lemma scδ₂_exact {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : (F.scδ₂ hS n).Exact :=
  (F.exact₅ hS n).exact' 2 3 4

/-- If `Fⁿ⁺¹(X₁) → Fⁿ⁺¹(X₂)` is zero then the connecting morphism `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is
an epimorphism (exactness of `Fⁿ(X₃) → Fⁿ⁺¹(X₁) → Fⁿ⁺¹(X₂)`). -/
lemma epi_δ_of_map_f_eq_zero {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (h : (F.F (n + 1)).obj.map S.f = 0) : Epi (F.δ hS n) :=
  (F.scδ₂_exact hS n).epi_f h

/-- If `Fⁿ(X₂) → Fⁿ(X₃)` is zero then the connecting morphism `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is a
monomorphism (exactness of `Fⁿ(X₂) → Fⁿ(X₃) → Fⁿ⁺¹(X₁)`). -/
lemma mono_δ_of_map_g_eq_zero {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (h : (F.F n).obj.map S.g = 0) : Mono (F.δ hS n) :=
  (F.scδ₁_exact hS n).mono_g h

/-- When `Fⁿ⁺¹(X₁) → Fⁿ⁺¹(X₂)` is zero, `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is a cokernel of
`Fⁿ(X₂) → Fⁿ(X₃)`. This is the description `Fⁿ⁺¹(X₁) = Coker(Fⁿ(X₂) → Fⁿ(X₃))` used in the
proof of Stacks 010T. -/
noncomputable def δIsCokernel [Balanced B] {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) (h : (F.F (n + 1)).obj.map S.f = 0) :
    IsColimit (CokernelCofork.ofπ (F.δ hS n) (F.map_g_δ hS n)) :=
  have := F.epi_δ_of_map_f_eq_zero hS n h
  (F.scδ₁_exact hS n).gIsCokernel

end CategoryTheory.CohomologicalDeltaFunctor
