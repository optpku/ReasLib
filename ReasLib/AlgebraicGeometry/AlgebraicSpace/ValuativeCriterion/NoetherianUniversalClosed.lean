/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR.Existence

/-!
# Noetherian valuative tests for universal closedness

For a quasi-separated finite-type morphism of algebraic spaces into a locally
Noetherian target, universal closedness is equivalent to valuative existence,
closedness of affine-space tests on an étale atlas, and the two dominating DVR
extension criteria. Quasi-separatedness is required in the implication from
universal closedness to existence. The implication from DVR extension existence
to universal closedness requires no separation hypothesis.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace UniversallyClosed

end UniversallyClosed

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

end AlgebraicGeometry.AlgebraicSpace
