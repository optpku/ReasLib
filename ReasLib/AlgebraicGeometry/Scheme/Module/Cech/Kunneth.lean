/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicTopology.SimplexCategory.FrontBack

/-!
# Čech comparison for external tensor products

Two open covers on schemes over a common base determine a product cover on the fibre product.
The Alexander--Whitney front and back coordinates give a canonical comparison from the tensor
total of the two pushed-forward Čech complexes to the pushed-forward Čech complex of the product
cover with external-tensor coefficients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.OpenCoverCech.Kunneth

end AlgebraicGeometry.Scheme.OpenCoverCech.Kunneth

end
