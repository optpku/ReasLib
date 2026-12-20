/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisFiber
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.GaloisComparison
public import ReasLib.CategoryTheory.Action.Finite.Discrete

/-!
# Embedding a separable closure in an algebraic closure

For a field `K` and a chosen separable closure `Ksep`, `finiteGaloisClosureEmbedding`
chooses a `K`-algebra embedding from `Ksep` into `AlgebraicClosure K`. This lets
constructions for finite étale schemes use the chosen separable closure inside the
canonical algebraic closure.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale

variable (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep]
  [IsSepClosure K Ksep]

/-- A supplied separable closure embeds in the canonical algebraic closure. -/
def finiteGaloisClosureEmbedding : Ksep →ₐ[K] AlgebraicClosure K := IsSepClosed.lift

section Embedded

variable [Algebra Ksep (AlgebraicClosure K)]
  [IsScalarTower K Ksep (AlgebraicClosure K)]

end Embedded

end AlgebraicGeometry.Scheme.Etale

end
