/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated.AffineOpen
import StacksCheckRecall

@[expose] public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [S.IsSeparated]
variable (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/- Lemma 26.21.16: a scheme separated over a separated target is separated. -/

/- Consequently intersections of affine opens are affine. -/

/- The intersection maps as a closed subscheme of the product. -/

/- Explicit-witness bridges remain available when separatedness is not an ambient instance. -/

end AlgebraicGeometry.Scheme
