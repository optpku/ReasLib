/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback.Module

/-!
# Flatness and module pullback on standard sites

This module re-exports flatness for modules and morphisms of ringed sites,
including the relation between flatness and exactness of module pullback. It also
re-exports module inverse images along pullback morphisms of standard big ringed sites.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big
