/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-!
# Global generators and tensor invertibility for scheme modules

This module re-exports global generation of sheaves of modules, including generation by a fixed
finite number of sections. It also re-exports the symmetric tensor product and internal Hom for
scheme modules, together with the characterization of tensor-invertible objects in a monoidal
category by two-sided tensor inverses.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
