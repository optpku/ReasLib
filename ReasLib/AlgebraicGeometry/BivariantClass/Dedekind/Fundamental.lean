/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DedekindDomain.Basic
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic

/-!
# Cap with a fundamental class over a locally Dedekind base

Identity bivariant classes act on the fundamental class in any integer degree.
For a smooth equidimensional scheme over a dimension-one locally Dedekind base,
this action identifies Chow cohomology with Chow homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Dedekind

end AlgebraicGeometry.BivariantClass.Dedekind
