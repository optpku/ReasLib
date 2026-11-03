/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.Homology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry
namespace AlgebraicSpace
namespace Hom
namespace NaiveCotangent

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (i : ℤ)

/- Lemma 76.21.4 (1): every homology sheaf of the naive cotangent complex of a
morphism of algebraic spaces is quasi-coherent. -/

variable (hi_zero : i ≠ 0) (hi_negOne : i ≠ -1)

/- Lemma 76.21.4 (2): the homology of the naive cotangent complex of a morphism of
algebraic spaces is zero outside degrees `-1` and `0`. -/

/- Lemma 76.21.4 (3): degree-zero homology of the naive cotangent complex is
canonically isomorphic to the sheaf of relative differentials. -/

end NaiveCotangent
end Hom
end AlgebraicSpace
end AlgebraicGeometry
