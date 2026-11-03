/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

/- Lemma 20.50.5 (1): the closed-monoidal dual of a perfect object of `D(𝒪_X)` is
perfect. -/

/- Lemma 20.50.5 (2): the canonical map from a perfect object to its bidual is an
isomorphism. -/

/- Lemma 20.50.5 (3): tensoring with the dual of a perfect object canonically represents
the internal Hom out of that object. -/

/- Lemma 20.50.5 (4): the canonical map from morphisms out of the tensor unit into
`M ⊗ MonoidalClosed.dual K` to morphisms `K ⟶ M` is bijective. -/

end AlgebraicGeometry.RingedSpace.ModuleDerived
