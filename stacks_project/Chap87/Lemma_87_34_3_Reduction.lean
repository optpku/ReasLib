/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.AlgebraicSpace
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Class
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Etale
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType

/-!
# Reduction of a formal algebraic space

This compatibility interface preserves the class-based reduction accessors and
their étale pullback specializations. Shared constructions use explicit reduction data.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}}

/- The algebraic-space reduction of a formal algebraic space, in the sense of
Lemma 87.12.1: a reduced algebraic space, a representable thickening into the
formal algebraic space, and unique factorization of morphisms from reduced
algebraic spaces. -/

/- The algebraic-space reduction of a formal algebraic space. -/

/- The algebraic-space reduction is the `space` field of `Reduction`. -/

/- The canonical morphism from the reduction of a formal algebraic space. -/

/- The reduction morphism is the `ι` field of `Reduction`. -/

/- The reduction of an algebraic space, viewed as a formal algebraic space, is
the reduced induced algebraic space of Definition 66.12.5. -/

/- On an algebraic space, `reduction` recovers `AlgebraicSpace.reduction`. -/

/- On an algebraic space, `reductionι` recovers `AlgebraicSpace.reductionι`. -/

/- Lemma 87.12.1: the reduction is reduced, the structure morphism is a
representable thickening, and maps from reduced algebraic spaces factor
uniquely through it. -/

/- The legacy reduction interface supplies explicit canonical reduction data. -/

end AlgebraicGeometry.FormalAlgebraicSpace
