/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.OpenRestriction.Completion
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v w x

/- Remark 42.35.5 (1): the completion is the product, over source components, of the
finite-support nonnegative graded bivariant classes on the induced component morphisms. -/

/- Remark 42.35.5 (2): compatible disjoint clopen decompositions identify the completion
with global degree families that vanish in almost all degrees on each source component. -/

/- Remark 42.35.5 (3): bivariant composition extends to componentwise completions and
agrees with completion of the ordinary nonnegative composition. -/

/- Remark 42.35.5 (4): multiplication in the completed cohomology ring is completed
bivariant composition for the identity morphism. -/

