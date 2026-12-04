/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Intersection
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.AssociatedCycle.Variety

/-!
# Imports for associated-cycle intersections and flat pullback

This module brings together associated cycles of coherent sheaves, algebraic cycle
intersection, and Tor on regular schemes. It also reexports the flat pullback modules for
associated cycles of varieties over a field, with their grading by dimension.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
  (X Y : SchemeOverField k) [Variety X] [Variety Y]
  [Scheme.Regular X.left] [Scheme.Regular Y.left]
  (f : X ⟶ Y) [Flat f.left]
  (F G : Y.left.Modules) [F.IsCoherent] [G.IsCoherent]
  (r s : ℤ)

end AlgebraicGeometry.SchemeOverField
