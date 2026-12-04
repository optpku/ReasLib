/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.UniversalQuasiIso
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Category
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic

/-!
# Bounded-below derived functors and adequate module sheaves

This module collects the imports for studying association in the bounded-below
derived setting. It brings together quasicoherent pullback and its behavior
with respect to quasi-isomorphisms, the association–restriction adjunction
for adequate modules, and the functor from the bounded-below homotopy category
to the bounded-below derived category induced by an additive functor.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace SheafOfModules.Adeq.associated

end SheafOfModules.Adeq.associated

namespace SheafOfModules.Adeq

end SheafOfModules.Adeq
