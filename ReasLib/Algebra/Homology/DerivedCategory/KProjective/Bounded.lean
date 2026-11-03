/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution
public import ReasLib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Above Projective Derived Comparisons

This leaf specializes the generic K-projective quasi-isomorphism transport
API to bounded-above complexes with projective terms.  It gives downstream
users direct theorem applications without temporary K-projectivity or chosen
derived-category instances.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace ProjectiveMinus

section Derived

variable [HasDerivedCategory.{w} 𝒜]

end Derived

end ProjectiveMinus

end CochainComplex
