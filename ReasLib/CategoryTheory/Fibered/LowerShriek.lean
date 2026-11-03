/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited.Morphism
public import ReasLib.CategoryTheory.Fibered.CategoryOver
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower shriek for inherited sites of fibered categories

This leaf owns the abelian and module inverse-image/lower-shriek functors attached to a morphism
of fibered categories over a ringed site.  It is the reusable counterpart of the Chapter 21
setup; no chapter module is imported here.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Hom
open scoped RingedSite.Hom

noncomputable section

universe u v w vS z

namespace CategoryTheory.FiberedCategoryOver

section Abelian

namespace abelianInverseImage

end abelianInverseImage

end Abelian

section Module

namespace moduleInverseImage

end moduleInverseImage

end Module

-- The comparison isomorphism is the identity on the explicit underlying functors; it does not
-- turn the deferred equality theorem into non-Prop data.

end CategoryTheory.FiberedCategoryOver
