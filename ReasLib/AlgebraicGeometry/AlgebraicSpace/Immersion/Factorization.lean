/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Factorizations of immersions of algebraic spaces

An immersion of algebraic spaces over a scheme factors as a closed immersion
followed by an open immersion. A quasi-compact immersion also factors as an
open immersion followed by a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsImmersion

end IsImmersion

end AlgebraicGeometry.AlgebraicSpace
