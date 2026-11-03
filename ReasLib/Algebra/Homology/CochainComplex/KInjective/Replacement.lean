/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Resolution

@[expose] public section

/-!
# K-Injective Replacements

In an abelian category with enough injectives and exact countable products, every cochain
complex admits a K-injective resolution and a quasi-isomorphism to a K-injective complex.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace KInjectiveResolution

end KInjectiveResolution

namespace IsKInjective

end IsKInjective

end CochainComplex
