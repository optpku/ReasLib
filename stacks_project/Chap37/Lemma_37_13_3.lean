/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Homology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NaiveCotangent

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (i : ℤ)

/- Lemma 37.13.3 (1): every homology sheaf of the naive cotangent complex of a
scheme morphism is quasi-coherent. -/

variable (hi_zero : i ≠ 0) (hi_negOne : i ≠ -1)

/- Lemma 37.13.3 (2): the homology of the naive cotangent complex of a scheme
morphism is zero outside degrees `-1` and `0`. -/

/- Lemma 37.13.3 (3): degree-zero homology of the naive cotangent complex is
canonically isomorphic to the sheaf of relative differentials. -/

end NaiveCotangent
end Hom
end Scheme
end AlgebraicGeometry
