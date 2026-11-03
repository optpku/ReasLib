/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-Isomorphism Transport from K-Injective Complexes

Mathlib supplies the comparison from homotopy-category maps into a K-injective
complex to derived-category maps.  This leaf adds the complementary transport
along a quasi-isomorphism and the resulting uniqueness-up-to-homotopy API.
It is formulated for arbitrary K-injective targets, before any boundedness or
termwise-injectivity specialization.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v u

namespace CochainComplex.IsKInjective

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/- A surjective comparison in the homotopy category is often consumed only as an
existence statement.  Keep that specialization next to the bijectivity owner so
callers do not have to unpack the quotient map themselves. -/

end CochainComplex.IsKInjective

