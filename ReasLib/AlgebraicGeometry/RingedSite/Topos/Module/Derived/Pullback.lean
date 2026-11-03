/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived module pullback along a morphism of ringed topoi

This file derives the presentation-independent module pullback attached to
`RingedSite.ToposHom`.  The morphism of topoi and its inverse-image structure map remain the
only geometric data exposed to downstream users.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

end RingedSite.ToposHom

namespace RingedSite.ToposHom.NativeDerived

end RingedSite.ToposHom.NativeDerived
