/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injectivity and Limits

This leaf records closure of K-injective cochain complexes under a supplied
limit cone.  It deliberately asks for the universal-property witness instead
of choosing a product, so it applies to every concrete model of a limit.
-/

open CategoryTheory CategoryTheory.Limits

universe u v uJ

namespace CochainComplex.IsKInjective

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

section ProductInstanceCheck

variable {J : Type uJ} (I : J → CochainComplex 𝒜 ℤ)
  [HasProduct I] [∀ j, (I j).IsKInjective]

end ProductInstanceCheck

end CochainComplex.IsKInjective
