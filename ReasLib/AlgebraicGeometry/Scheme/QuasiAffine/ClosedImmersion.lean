/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Quasi-affineness and ample modules along closed immersions

This module re-exports quasi-affine schemes and the ample-module imports for
closed immersions. It also brings in monoidal pullback of scheme modules,
which supplies the unit and tensor comparisons for pulling back tensor
powers of line bundles.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
