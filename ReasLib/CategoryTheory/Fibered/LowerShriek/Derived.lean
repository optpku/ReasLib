/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition

/-!
# Derived lower shriek for inherited sites

This file derives the module and abelian inverse-image functors attached to a
morphism of fibred categories, names their left adjoints, and exposes the
canonical mate comparing the two lower-shriek functors after forgetting
module structure.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Hom

noncomputable section

universe u v

namespace CategoryTheory.FiberedCategoryOver.DerivedLowerShriek

section Exact

end Exact

section Derived

variable [UnivLE.{max u v, max u v}]

namespace moduleInverseImage

end moduleInverseImage

namespace abelianInverseImage

end abelianInverseImage

end Derived

section Comparison

variable [UnivLE.{max u v, max u v}]

end Comparison

-- The exact functor stores only `moduleInverseImage_exact`, a Prop-valued proof.  The inverse-image
-- functor, the identity square, and the derived mate are explicit canonical data.

end CategoryTheory.FiberedCategoryOver.DerivedLowerShriek
