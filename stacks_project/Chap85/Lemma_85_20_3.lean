/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.DerivedGlobalSections
public import stacks_project.Chap85.Lemma_85_20_2_Adjunction

/-!
# Lemma 85.20.3

Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a
sheaf of rings, and let `K` be a hypercovering of `X`. Then there is a canonical
isomorphism `RΓ(X, E) ≅ RΓ((C / K)_total, La^* E)` in `D(Ab)` for every `E` in
`D(O_C)`. Here `RΓ(X, E)` is derived global sections on `C / X` of the
canonical derived restriction of `E`; augmentation pullback is applied to that
restriction as well.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Hypercovering



variable (U : X) 
variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

/- Lemma 85.20.3: The canonical derived global-sections comparison is invertible
for every ambient derived module, restricted to the localized ringed site. -/

-- The slice comparison is also an isomorphism of functors.

end RingedSite.Hypercovering
