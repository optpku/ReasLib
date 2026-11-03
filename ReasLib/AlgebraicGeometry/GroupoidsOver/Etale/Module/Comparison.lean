/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparison morphisms for small-étale module restrictions

Cartesian evaluation presents restriction to the small étale site. A morphism
of the total category induces a module comparison by scalar compatibility and
the pullback-pushforward adjunction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Limits
open Functor RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
