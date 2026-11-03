/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.DerivedGlobalSections

/-!
# Lemma 85.22.3

Let `C` be a site with fibre products and `X` an object of `C`. Let `O_C` be a
sheaf of rings. Let `U` be a hypercovering of `X` in `C`. Then there is a
canonical isomorphism `RΓ(X, E) ≅ RΓ((C / U)_total, La^* E)` in `D(Ab)` for
every ambient `E` in `D(O_C)`, using its canonical derived restriction to
`D(O_X)` before applying the augmentation pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite


open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace CategoryTheory.SimplicialObject.Augmented

variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

/- Lemma 85.22.3: Let `C` be a site with fibre products and `X` an object of
`C`. Let `O_C` be a sheaf of rings. Let `U` be a hypercovering of `X` in `C`.
For every ambient `E ∈ D(O_C)`, the canonical comparison evaluated at its
derived restriction to `D(O_X)` is an isomorphism. -/

/- The comparison is also an isomorphism of functors on the localized
derived category `D(O_X)`. -/

end CategoryTheory.SimplicialObject.Augmented
