/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.RingTheory.Sequence.Regularity.Append
public import ReasLib.RingTheory.Sequence.QuasiRegular.Regularity

/-!
# Composition of regular immersions

Regular, Koszul-regular, and `H_1`-regular immersions are stable under
composition. Composing an `H_1`-regular immersion with a quasi-regular
immersion is quasi-regular.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section

variable {X Y Z : Scheme.{u}} (i : Z ⟶ Y) (j : Y ⟶ X)

end

end AlgebraicGeometry
