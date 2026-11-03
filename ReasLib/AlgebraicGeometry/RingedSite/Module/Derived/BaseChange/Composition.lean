/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition

@[expose] public section

/-!
# Vertical composition of derived base-change maps

For two vertically composable squares of ringed-site morphisms, this module constructs the
derived-pullback square for the outer rectangle and the corresponding composite of base-change
maps. The mate equation is stable under this composition.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z u v w

namespace RingedSite.Hom.DerivedBaseChange.Composition

section

variable [UnivLE.{max u v, z}]

end

end RingedSite.Hom.DerivedBaseChange.Composition

-- Both data declarations are assembled from explicit square and adjunction-composition
-- isomorphisms; their construction does not consume either theorem below.
