/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Sites.Over.Adjunction

/-!
# Standard sheaf conditions and slice site adjunctions

This module re-exports the standard topologies on schemes over a base and the sheaf
condition on finite affine standard covers in full subcategories. It also re-exports
the adjunctions on slice sites, where postcomposition is cocontinuous and its
pullback right adjoint is continuous when the required pullbacks exist.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big
