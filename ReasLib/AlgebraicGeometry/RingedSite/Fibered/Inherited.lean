/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.CategoryTheory.Fibered.InheritedTopology

/-!
# Inherited Ringed Sites

This leaf equips an inherited topology along a continuous functor into a
ringed site with the induced structure sheaf.  Although fibred categories are
the main application, the construction itself uses only the projection
functor and therefore belongs at the functor level.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

namespace Functor

section

variable  {S : Type u} [Category.{v} S]

end

section

variable  {S : Type u} [Category.{v} S]

end

end Functor

end CategoryTheory
