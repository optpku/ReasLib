/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tor.Regular

/-!
# Associated cycles and intersections

This module re-exports associated cycles of coherent sheaves in a fixed dimension and the
framework for proper intersections of algebraic cycles. It also brings in sheaf Tor for coherent
modules on regular varieties over a field.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
  (X : SchemeOverField k) [Variety X] [Scheme.Regular X.left]
  (F G : X.left.Modules) [F.IsCoherent] [G.IsCoherent]
  (r s : ℤ)

end AlgebraicGeometry.SchemeOverField
