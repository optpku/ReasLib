/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.IsWeil

/-!
# Correspondences and classical Weil cohomology

This module brings together the classical scheme cohomology interface and
the imports for motivic realization. The latter include Chow motives,
graded categories of correspondences, and the duality and symmetry of
graded modules used as targets for realization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace WeilCohomology

namespace SchemeClassicalTheory

namespace Object

end Object

end SchemeClassicalTheory

namespace MotivicRealization

namespace Admissible

namespace IsWeil

end IsWeil

end Admissible

end MotivicRealization

end WeilCohomology
