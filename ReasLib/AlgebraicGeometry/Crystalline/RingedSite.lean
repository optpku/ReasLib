/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Site
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.UniverseLift

/-!
# Ringed crystalline site imports

This module brings together prime-local divided-power bases and their relative
crystalline sites. It also exposes the universe-lift machinery for associated
module sheaves on scheme sites.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Base

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)

end AlgebraicGeometry.Scheme.Crystalline.Base
