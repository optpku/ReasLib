/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.QCoh.Basic
public import ReasLib.AlgebraicGeometry.SimplicialScheme.Module.Pushforward
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Quasi-coherent pushforward along a cartesian morphism of simplicial schemes

Restriction of module pushforward along `structureSheafMap f` to quasi-coherent
modules, under cartesianness, flat cofaces, and quasi-compact quasi-separated
components.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty Opposite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

namespace QCoh

namespace pushforward

end pushforward

end QCoh

end AlgebraicGeometry.SimplicialObject
