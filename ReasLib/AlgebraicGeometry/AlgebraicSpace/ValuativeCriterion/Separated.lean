/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion

/-!
# Separated morphisms and the valuative criterion

Separated morphisms of algebraic spaces satisfy the uniqueness part of the
valuative criterion. For such morphisms, the existence part is equivalent to
the existence of a lift over every original valuative square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ValuativeCriterion.Uniqueness

end ValuativeCriterion.Uniqueness

namespace ValuativeCommSq.Extension

end ValuativeCommSq.Extension

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

end AlgebraicGeometry.AlgebraicSpace
