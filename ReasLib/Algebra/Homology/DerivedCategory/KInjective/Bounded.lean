/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution
public import ReasLib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Below Injective Derived Comparisons

This leaf specializes the generic K-injective quasi-isomorphism transport API
to bounded-below complexes with injective terms.  The specialization removes
the need for downstream callers to install temporary K-injectivity or derived
category instances.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace InjectivePlus

section Derived

variable [HasDerivedCategory.{w} 𝒜]

end Derived

end InjectivePlus

end CochainComplex
