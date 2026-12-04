/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiCompact

/-!
# Quasi-finite morphisms and locality on the target

This module collects the quasi-finite morphism API alongside target-local
imports for local finite type and quasi-compactness. Local finite type
is part of the quasi-finiteness condition, and quasi-compactness upgrades
local finite type to finite type.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom.FiniteType

end AlgebraicGeometry.Scheme.Hom.FiniteType

namespace AlgebraicGeometry.Scheme.Hom.QuasiFinite

end AlgebraicGeometry.Scheme.Hom.QuasiFinite
