/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat morphisms of ringed spaces

This file defines flatness for morphisms of ringed spaces, expressed stalkwise, and connects
to mathlib's canonical scheme-theoretic flatness predicate.

- `RingedSpace.Hom.FlatAt f x`: the stalk map at `x` is flat
- `RingedSpace.Hom.IsFlat f`: flat at every point
- `Scheme.Hom.isFlat_iff_flat`: bridge to `AlgebraicGeometry.Flat`
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open AlgebraicGeometry
open CategoryTheory

universe u

namespace RingedSpace.Hom

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- A morphism of ringed spaces is flat at `x` when the induced stalk map is flat. -/
@[stacks 02N3 "(1)"]
abbrev FlatAt (x : X) : Prop :=
  (f.hom.stalkMap x).hom.Flat

/-- A morphism of ringed spaces is flat when it is flat at every point. -/
@[mk_iff, stacks 02N3 "(2)"]
class IsFlat : Prop where
  flatAt (x : X) : FlatAt f x

namespace IsFlat

end IsFlat

end RingedSpace.Hom

namespace Scheme.Hom

open RingedSpace.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

end Scheme.Hom

namespace RingedSpace.Hom

open CategoryTheory CategoryTheory.Limits

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

namespace IsFlat

end IsFlat

section Pullback

variable {X Y Y' : RingedSpace.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)

end Pullback

end RingedSpace.Hom
