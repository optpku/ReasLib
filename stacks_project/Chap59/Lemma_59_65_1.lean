/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_65_1_Equivalence
public import stacks_project.Chap59.Lemma_59_65_1_StalkRepresentation
public import stacks_project.Chap59.Lemma_59_65_1_Forward
public import stacks_project.Chap59.Lemma_59_65_1_ModuleSheafInverse
public import stacks_project.Chap59.Lemma_59_65_1_StalkComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped FintypeCatDiscrete

universe u

/- Lemma 59.65.1 (1): finite locally constant sheaves of sets on the small étale site of a
connected scheme `X` are equivalent to finite `π₁(X, x̄)`-sets. -/

/- Lemma 59.65.1 (2): finite locally constant sheaves of abelian groups on the small étale site
of a connected scheme `X` are equivalent to finite `π₁(X, x̄)`-modules. -/

/- Lemma 59.65.1 (3): for a finite ring `Λ`, finite-type locally constant sheaves of `Λ`-modules
on the small étale site of a connected scheme `X` are equivalent to finite `π₁(X, x̄)`-modules
with a commuting `Λ`-module structure. -/

