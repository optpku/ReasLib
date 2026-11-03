/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Finite

/-!
# Degrees under pullback along morphisms of proper curves

Pullback along a dominant morphism of proper curves multiplies the degree of a finite locally
free module by the induced function-field degree.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k]
variable {X Y : Over (Spec (CommRingCat.of k))}

end AlgebraicGeometry.Scheme.Modules
