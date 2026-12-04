/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent

/-!
# Dualizing complexes and coherent modules on schemes

This module re-exports the affine-local approach to the Cohen–Macaulay property,
the restriction tools for dualizing complexes on locally Noetherian schemes,
and the full subcategory of coherent modules on a ringed space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace IsDualizingModule

end IsDualizingModule
end AlgebraicGeometry.Scheme
