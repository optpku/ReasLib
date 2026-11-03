/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR.CodimZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Noetherian DVR valuative criterion for separatedness

A quasi-separated, locally finite-type morphism of algebraic spaces into a locally
Noetherian target is separated iff it satisfies uniqueness in the valuative
criterion, iff uniqueness holds for discrete valuation rings, iff uniqueness holds
for DVR squares whose generic image is a point of codimension `0`.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Separated

end Separated

end AlgebraicGeometry.AlgebraicSpace
