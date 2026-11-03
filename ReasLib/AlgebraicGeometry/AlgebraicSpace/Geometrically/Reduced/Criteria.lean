/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.FieldTheory.PurelyInseparable.OnePthRoot
public import ReasLib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Criteria for geometrically reduced algebraic spaces

For an algebraic space over a field of positive characteristic, geometric reducedness
can be tested after finite purely inseparable extensions, the first Frobenius-root
extension, the perfect closure, or an algebraic closure.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CommRingCat
open AlgebraicGeometry.FieldExtension (specMap)
open scoped PerfectClosure

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricallyReduced

end GeometricallyReduced

end AlgebraicGeometry.AlgebraicSpace
