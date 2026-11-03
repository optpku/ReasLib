/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.Separated

/-!
# Valuative criterion for universal closedness

A quasi-compact morphism of algebraic spaces satisfying the existence part of
the valuative criterion is universally closed. A quasi-separated universally
closed morphism satisfies the existence part. Thus, under quasi-compactness
and quasi-separatedness, universal closedness is equivalent to existence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

namespace UniversallyClosed

end UniversallyClosed

end AlgebraicGeometry.AlgebraicSpace
