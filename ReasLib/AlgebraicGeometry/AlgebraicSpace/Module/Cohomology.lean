/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SpacesGrothendieck
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.NativeGlobalSections

/-!
# Cohomology of modules on algebraic spaces

This module brings together the Grothendieck category framework for modules on the étale site of
an algebraic space and the derived global sections framework for modules on ringed topoi. The
latter includes the derived pushforward and K-injective constructions used to study cohomology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
