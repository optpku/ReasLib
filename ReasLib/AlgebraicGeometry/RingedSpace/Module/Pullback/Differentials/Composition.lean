/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of pullback comparisons for relative differentials

The comparison attached to a pasted pair of commutative squares is the composite of the two
individual comparisons after the canonical identification of pullback along a composite with
iterated pullback.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.Differentials

variable {X X' X'' S S' S'' : RingedSpace.{u}}
variable {f : X' ⟶ X} {f' : X'' ⟶ X'} {s : S' ⟶ S} {s' : S'' ⟶ S'}
variable {h : X ⟶ S} {h' : X' ⟶ S'} {h'' : X'' ⟶ S''}

end AlgebraicGeometry.RingedSpace.Hom.Differentials
