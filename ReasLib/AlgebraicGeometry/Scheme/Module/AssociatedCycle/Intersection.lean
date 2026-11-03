/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tor.Regular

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
