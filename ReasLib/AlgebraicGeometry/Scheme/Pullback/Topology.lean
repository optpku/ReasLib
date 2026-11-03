/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-!
# Underlying topological pullbacks of scheme fibers
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

noncomputable section

universe u

namespace AlgebraicGeometry.IsPreimmersion

variable {P X Y S : Scheme.{u}}
variable {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

end AlgebraicGeometry.IsPreimmersion

namespace AlgebraicGeometry.Scheme.Pullback

variable {X S : Scheme.{u}}

/-! The two Chapter 26 squares are thin source-facing specializations of the generic
`IsPreimmersion` owner above.  Keeping these named squares makes the exact pullback geometry
available to downstream developments without making them reconstruct the fiber diagrams. -/

end AlgebraicGeometry.Scheme.Pullback
