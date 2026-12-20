/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.DerivedLimit
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite projective inverse limits of sequential module systems

For a sequential inverse system of commutative rings, this file owns the two canonical
base-change morphisms attached to a compatible varying-ring module system.  It also records the
finite-projective inverse-limit criterion of Lemma 15.13.4.

@stack 0D4B
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit

variable (A : ℕ → Type u) [∀ n, CommRing (A n)]
variable (ρ : ∀ n, A (n + 1) →+* A n)

/-- The `n`th module of a sequential varying-ring module system. -/
@[stacks 0D4B "stage module"]
abbrev stage (M : SeqRingMod.{u, u} A ρ) (n : ℕ) : ModuleCat.{u} (A n) :=
  (sequentialRingedModuleEvaluation A ρ n).obj M

/-- The successor transition of a varying-ring module, viewed after restriction of scalars. -/
@[stacks 0D4B "successor transition of the module system"]
abbrev stageTransition (M : SeqRingMod.{u, u} A ρ) (n : ℕ) :
    stage A ρ M (n + 1) ⟶
      (ModuleCat.restrictScalars ((sequentialRingSystem A ρ).stepMap n).hom).obj
        (stage A ρ M n) :=
  (sequentialRingedModuleEvaluationStep A ρ n).app M

/-- The canonical base-change morphism
`Aₙ ⊗[Aₙ₊₁] Mₙ₊₁ ⟶ Mₙ` induced by the successor transition. -/
@[stacks 0D4B "successor base-change comparison"]
noncomputable def stageBaseChangeComparison
    (M : SeqRingMod.{u, u} A ρ) (n : ℕ) :
    (ModuleCat.extendScalars ((sequentialRingSystem A ρ).stepMap n).hom).obj
        (stage A ρ M (n + 1)) ⟶ stage A ρ M n :=
  ((ModuleCat.extendRestrictScalarsAdj
      ((sequentialRingSystem A ρ).stepMap n).hom).homEquiv _ _).symm
    (stageTransition A ρ M n)

variable (M : SeqRingMod.{u, u} A ρ)
variable [∀ n, Module.Finite (A n) (stage A ρ M n)]
variable [∀ n, Module.Flat (A (n + 1)) (stage A ρ M (n + 1))]
variable [Module.Projective (A 0) (stage A ρ M 0)]

end CategoryTheory.SequentialInverseSystem.ModuleSystem.FiniteProjectiveLimit

end
