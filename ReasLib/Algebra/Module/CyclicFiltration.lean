/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Ideal/AssociatedPrime/Finiteness.lean
-/

module

public import Mathlib.Order.RelSeries
public import ReasLib.LinearAlgebra.Span.Filtration

/-! # Filtrations of finite modules by cyclic subquotients
-/

@[expose] public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- `N₁.IsQuotientEquivQuotientCyclic N₂` asserts that `N₁ ≤ N₂` and that the subquotient `N₂ ⧸ N₁`
is cyclic, i.e. isomorphic to `R ⧸ I` for some ideal `I` of `R`.

This is the cyclic-quotient analogue of `Submodule.IsQuotientEquivQuotientPrime`. -/
@[stacks 00KZ "cyclic quotient submodule step"]
def IsQuotientEquivQuotientCyclic (N₁ N₂ : Submodule R M) : Prop :=
  N₁ ≤ N₂ ∧ ∃ I : Ideal R, Nonempty ((↥N₂ ⧸ N₁.submoduleOf N₂) ≃ₗ[R] R ⧸ I)

end Submodule

namespace Module

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- A cyclic filtration is a relation series of submodules whose successive
quotients are cyclic quotients of the base ring. -/
@[stacks 00KZ "cyclic filtration"]
abbrev CyclicFiltration :=
  RelSeries {(N₁, N₂) : Submodule R M × Submodule R M |
    Submodule.IsQuotientEquivQuotientCyclic N₁ N₂}

namespace CyclicFiltration

/-- The `i`th successive quotient of a cyclic filtration. -/
abbrev successiveQuotient (s : CyclicFiltration R M) (i : Fin s.length) :=
  (s i.succ) ⧸ (s i.castSucc).submoduleOf (s i.succ)

end CyclicFiltration

end Module

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Adjoining a single generator `a` to a submodule `N'` yields a cyclic subquotient:
`N'.IsQuotientEquivQuotientCyclic (N' ⊔ R ∙ a)`. -/
theorem isQuotientEquivQuotientCyclic_sup_span_singleton (N' : Submodule R M) (a : M) :
    N'.IsQuotientEquivQuotientCyclic (N' ⊔ Submodule.span R {a}) :=
  ⟨le_sup_left, exists_quotient_sup_span_singleton_equiv N' a⟩

variable (R) in
/-- Consecutive terms of `filtrationOfFinGeneratingFamily` have a cyclic quotient, since they differ
by a single generator (`filtrationOfFinGeneratingFamily_succ`). -/
theorem isQuotientEquivQuotientCyclic_filtrationOfFinGeneratingFamily {n : ℕ} (g : Fin n → M)
    (i : Fin n) : IsQuotientEquivQuotientCyclic (filtrationOfFinGeneratingFamily R g i.castSucc)
      (filtrationOfFinGeneratingFamily R g i.succ) := by
  rw [filtrationOfFinGeneratingFamily_succ]
  exact isQuotientEquivQuotientCyclic_sup_span_singleton _ (g i)

/-- Given a finite family `g : Fin n → M`, the submodule `span R (Set.range g)` admits a filtration
`0 ≤ ⋯ ≤ span R (Set.range g)`, packaged as a `RelSeries` of
`Submodule.IsQuotientEquivQuotientCyclic` (so the successive quotients are cyclic) whose terms are
all finitely generated. The filtration is `filtrationOfFinGeneratingFamily`, adding one generator at
a time. -/
theorem exists_cyclicFiltration_of_family {n : ℕ} (g : Fin n → M) :
    ∃ X : Module.CyclicFiltration R M,
      X.head = ⊥ ∧ X.last = Submodule.span R (Set.range g) ∧ ∀ i, Module.Finite R (X i) :=
  ⟨⟨n, filtrationOfFinGeneratingFamily R g,
      fun i => isQuotientEquivQuotientCyclic_filtrationOfFinGeneratingFamily R g i⟩,
    filtrationOfFinGeneratingFamily_zero R g, filtrationOfFinGeneratingFamily_last R g,
    fun i => filtrationOfFinGeneratingFamily_finite R g i⟩

end Submodule

/-- **Stacks 00KZ**.
Let `R` be a ring and `M` a finite `R`-module. Then `M` admits a finite filtration
`0 = M₀ ≤ M₁ ≤ ⋯ ≤ Mₙ = M`, packaged as a `RelSeries` of
`Submodule.IsQuotientEquivQuotientCyclic`, whose terms are finitely generated and whose successive
quotients `Mᵢ₊₁ ⧸ Mᵢ` are cyclic, i.e. each isomorphic to `R ⧸ Iᵢ` for some ideal `Iᵢ`.

The quotients are cyclic but not necessarily simple, so this is a filtration rather than a
composition series in the sense of `CompositionSeries` (which requires simple quotients, hence
finite length). -/
@[stacks 00KZ]
theorem Module.Finite.exists_cyclicFiltration (R M : Type*) [Ring R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ X : Module.CyclicFiltration R M,
      X.head = (⊥ : Submodule R M) ∧ X.last = ⊤ ∧ ∀ i, Module.Finite R (X i) := by
  obtain ⟨n, g, hg⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.fg_top (R := R) (M := M))
  obtain ⟨X, hhead, hlast, hfin⟩ :=
    Submodule.exists_cyclicFiltration_of_family (R := R) g
  exact ⟨X, hhead, hlast.trans hg, hfin⟩
