/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.34.2

Exact countable products are handled by the shape-general product and homology
comparison APIs in `ReasLib`.  In particular, termwise products work for arbitrary
representative complexes; K-injectivity is not part of this lemma.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  [HasDerivedCategory.{w} 𝒜] [HasCountableProducts 𝒜]
  [CountableAB4Star 𝒜]
variable (X : ℕ → DerivedCategory 𝒜) (K : ℕ → CochainComplex 𝒜 ℤ)
  (eK : ∀ i, DerivedCategory.Q.obj (K i) ≅ X i) (p : ℤ)

/- Lemma 13.34.2 (Stacks 07KC) (1): an abelian category with exact countable
products has countable products in its derived category. -/

/- Lemma 13.34.2 (Stacks 07KC) (2): localization preserves exact termwise
products, and the resulting representative-model fan is a product cone. -/

/- The universal-property half of Lemma 13.34.2 (Stacks 07KC) (2), after
transporting the localized representative family to the prescribed derived family. -/

/- Lemma 13.34.2 (Stacks 07KC) (3): the canonical `Pi.lift` comparison from
homology of a termwise product to the product of homology objects is invertible. -/

/- The projection characterization of the canonical comparison in Lemma
13.34.2 (Stacks 07KC) (3). -/

end CategoryTheory
