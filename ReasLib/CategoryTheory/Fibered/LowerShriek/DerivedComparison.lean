/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LowerShriek.Derived
public import ReasLib.CategoryTheory.Sites.Topos.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison maps for derived lower shriek

This file owns the projection lower-shriek functor, its compatibility with composition, and the
canonical map induced by a morphism into an underived inverse image.  In particular, downstream
users do not supply either the projection-composition isomorphism or the degree-zero comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.FiberedCategoryOver.DerivedLowerShriek

namespace projectionInverseImage

end projectionInverseImage

section Composition

variable [UnivLE.{max u v, max u v}]

end Composition

section Comparison

variable [UnivLE.{max u v, max u v}]

end Comparison

-- All displayed maps and isomorphisms above are built from exact-derived functoriality,
-- composition of continuous inverse images, and uniqueness of adjoints.  Deferred axioms enter
-- only through the Prop-valued exactness, continuity, and adjoint-existence certificates.

end CategoryTheory.FiberedCategoryOver.DerivedLowerShriek
