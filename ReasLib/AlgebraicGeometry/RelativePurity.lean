/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Relative purity of scheme modules

This module re-exports purity and universal purity for scheme modules, along a
fibre and over every point of the base. It also brings together finite
generation under pullback, quasi-coherence in module descent, and the theory
of finite type and quasi-finite morphisms.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsUniversallyPureAlong

end AlgebraicGeometry.Scheme.Modules.IsUniversallyPureAlong

namespace AlgebraicGeometry.Scheme.Modules.IsUniversallyPureOver

end AlgebraicGeometry.Scheme.Modules.IsUniversallyPureOver

namespace AlgebraicGeometry.Scheme.Modules.IsPureAlong

end AlgebraicGeometry.Scheme.Modules.IsPureAlong
