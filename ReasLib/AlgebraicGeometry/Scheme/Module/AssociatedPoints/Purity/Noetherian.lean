/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.QuasiFinite

/-!
# Purity in the Noetherian setting

This module gathers the imports for studying purity of module sheaves in the
Noetherian setting. It re-exports the fibrewise purity context together with
the impurity context for quasi-finite morphisms and closed subschemes.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsPureAlong

end AlgebraicGeometry.Scheme.Modules.IsPureAlong
