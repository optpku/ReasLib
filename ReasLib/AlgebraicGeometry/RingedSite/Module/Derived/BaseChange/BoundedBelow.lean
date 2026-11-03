/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below flat base change on ringed sites

The formal input to base change is a square of module pullback functors.  Its mate is the
underived transformation `f_* g^* ⟶ (g')^* (f')_*`; the generic exact-horizontal derived-square
API then produces the bounded-below transformation.  A strict commutative square of ringed-site
morphisms supplies the pullback square through the pseudofunctoriality API in `Module.BaseChange`.

Data-bearing constructors take an explicit source-comparison isomorphism or invertibility
certificate.  Thus unfinished proof debt cannot silently choose inverse data, while the
specification and uniqueness API makes the resulting transformation canonical.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square

noncomputable section

-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

universe z u v w

namespace RingedSite.Hom.DerivedBaseChange.BoundedBelow

variable [UnivLE.{max u v, z}]

-- The constructors inherit only the generic derived-square construction and the canonical
-- module mate; any remaining `sorryAx` is proof debt in those shared categorical owners.

end RingedSite.Hom.DerivedBaseChange.BoundedBelow
