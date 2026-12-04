/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FpqcIntersection
public import Mathlib.CategoryTheory.ObjectProperty.Ind

/-!
# Coherence and quasi-coherent modules on groupoid schemes

This module re-exports equivariant quasi-coherent modules on groupoid schemes and
the scheme-module imports for intersections involving coherent submodules along
fpqc morphisms. It also re-exports the categorical construction of objects that
are filtered colimits of objects satisfying a given property.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

open Scheme.Hom

end AlgebraicGeometry.GroupoidScheme.QCoh
