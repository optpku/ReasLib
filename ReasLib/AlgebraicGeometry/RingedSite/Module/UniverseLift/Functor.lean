/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift

/-!
# Universe lifts for modules on a ringed site

This module re-exports the basic theory of modules on a ringed site and the
universe-lift functor for `ModuleCat`, which raises the universe of the
underlying types of modules over a fixed ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace RingedSite.Module

end RingedSite.Module

end

end
