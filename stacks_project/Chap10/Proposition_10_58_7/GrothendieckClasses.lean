/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Graded
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.RestrictScalars
public import ReasLib.RingTheory.GradedAlgebra.DegreeOne
import StacksCheckRecall

@[expose] public section

/-!
# Grothendieck classes for Proposition 10.58.7

Compatibility import surface for the canonical K0 and degree-one generation owners.
-/

/- API design: all former long chapter aliases were definitionally equal to these owners and added
no mathematical content.  This facade therefore exposes canonical checks only. -/

/- Proposition 10.58.7 support: the K0-valued function of homogeneous components. -/

/- Proposition 10.58.7 support: finite type is derived by the canonical Noetherian owner. -/

/- Proposition 10.58.7 support: numerical-polynomiality under the degree-one span hypothesis. -/

/- Proposition 10.58.7 support: restriction of scalars on finite Grothendieck groups. -/

#check @CategoryTheory.ModuleCat.K0.finiteClass_restrictScalars

/- Proposition 10.58.7 support: a finite degree-one spanning witness. -/

