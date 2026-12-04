/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeFiltration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Basic
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Imports for line bundles in de Rham theory

This module brings together tensor-invertible modules on schemes, the
relative spectrum construction for vector bundle total spaces, and the
Hodge filtration setting. It also re-exports maps of relative de Rham
complexes induced by commutative squares of ringed spaces.
-/

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

end AlgebraicGeometry.Scheme.DeRham
