/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AssociatedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Locus.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Associated points and relative dualizing sheaves

This module re-exports associated points of schemes and the imports for
studying associated points through sections of quasi-coherent modules. It
also makes available the relative dualizing sheaf construction, flat-locus
results in the locally Noetherian setting, and quasi-finiteness for scheme
morphisms.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
