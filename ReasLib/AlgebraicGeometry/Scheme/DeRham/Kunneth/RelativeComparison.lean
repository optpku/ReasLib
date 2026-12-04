/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Derived

/-!
# Imports for the relative de Rham Künneth comparison

This module re-exports the derived Künneth setting for two schemes over a
common base. It brings in derived de Rham pushforwards, external cup products
over an affine base, and comparison with the de Rham complex of the fiber
product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

variable {S X Y : Scheme.{u}}

variable (a : X ⟶ S) (b : Y ⟶ S)

end AlgebraicGeometry.Scheme.DeRham.Kunneth
