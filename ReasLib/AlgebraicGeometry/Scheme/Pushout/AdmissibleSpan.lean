/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Admissible spans of schemes over a base

For a span `X ← Z → Y` over a fixed scheme, `IsAdmissibleSpan` requires the
map to `X` to be a closed immersion and the map to `Y` to be integral.
It also requires that, for each point of `Y`, the image in `X` of the entire
fiber over that point lie in a single affine open. These are the admissibility
conditions used in the scheme pushout construction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Pushout

/-- The admissibility conditions on a span of schemes over a fixed base used in
the scheme-pushout construction. -/
class IsAdmissibleSpan {S : Scheme.{u}} {Z X Y : Over S}
    (i : Z ⟶ X) (j : Z ⟶ Y) : Prop
    extends IsClosedImmersion i.left, IsIntegralHom j.left where
  /-- Every fibre of `j` maps under `i` into an affine open of `X`. -/
  exists_affineOpen (y : Y.left) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧
      ∀ z : Z.left, j.left z = y → i.left z ∈ U

namespace IsAdmissibleSpan

variable {S : Scheme.{u}} {Z X Y : Over S} {i : Z ⟶ X} {j : Z ⟶ Y}

end IsAdmissibleSpan

end AlgebraicGeometry.Scheme.Pushout
