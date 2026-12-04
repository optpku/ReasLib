/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat

/-!
# Imports for injectivity and relative associated points

This module gathers relative associated-point imports and the flatness
APIs for morphisms and module sheaves. It also re-exports the constructions
that pull a module and a family of opens back along the projection from
a base-changed scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules.relativeAssassin

end Scheme.Modules.relativeAssassin
end AlgebraicGeometry
