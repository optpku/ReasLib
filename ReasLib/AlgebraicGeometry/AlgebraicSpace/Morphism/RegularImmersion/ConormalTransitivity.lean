/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion.Implications
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Transitivity.Splitting

/-!
# Conormal transitivity for regular immersions of algebraic spaces

The canonical conormal transitivity sequence for an `H₁`-regular immersion
followed by an immersion is short exact and splits étale locally.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Hom.Conormal.Transitivity

namespace IsH1RegularImmersion

end IsH1RegularImmersion

end AlgebraicGeometry.AlgebraicSpace
