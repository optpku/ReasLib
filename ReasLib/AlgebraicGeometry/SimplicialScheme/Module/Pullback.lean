/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.Zariski
public import ReasLib.Topology.Category.TopCat.DiagramOpens.SimplicialMap
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackMixedUniverse
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-!
# Pullback of modules on simplicial schemes

Componentwise structure-sheaf maps induce inverse image of module sheaves on
the simplicial Zariski sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

end AlgebraicGeometry.SimplicialObject
