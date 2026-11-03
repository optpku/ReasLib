/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor powers of module sheaves on ringed spaces

This file specializes the topology-independent tensor-power functor to a ringed space.  The
canonical monoidal structure and tensor-unit comparison are inferred from the opens site.
Standard local-property instances live in the generic `TensorPower.Properties` leaf and are
re-exported by the broad algebra-sheaf entry point.

## Main declarations

- `RingedSpace.TensorPower.functor X n`: the degree-`n` tensor-power endofunctor
- `RingedSpace.TensorPower.sheaf ℱ n`: the `n`th tensor power of `ℱ`
- `RingedSpace.TensorPower.map f n`: the induced morphism on degree-`n` tensor powers
- `RingedSpace.TensorPower.oneIso ℱ`: the canonical identification of the first tensor power
  with `ℱ`
- `RingedSpace.TensorPower.monoidalComparison ℱ n`: the comparison from the ambient monoidal
  tensor power
- `RingedSpace.TensorPower.monoidalComparison.inv ℱ n`: its structural recursive inverse
- `RingedSpace.TensorPower.monoidalComparison.iso ℱ n`: the two maps bundled as an isomorphism
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.TensorPower

variable {X : RingedSpace.{u}}

namespace monoidalComparison

end monoidalComparison

end AlgebraicGeometry.RingedSpace.TensorPower

