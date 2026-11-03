/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived module pushforward along a morphism of ringed topoi

This file derives the presentation-independent module direct image attached to
`RingedSite.ToposHom`.  It is the right-derived counterpart of the sibling pullback owner and
does not replace the underlying morphism of topoi by a chosen morphism of sites.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

end RingedSite.ToposHom

namespace RingedSite.ToposHom.NativeDerived

end RingedSite.ToposHom.NativeDerived
