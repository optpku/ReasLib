/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus

/-!
# Sequences of blowups at singular points

This module re-exports blowups, closed subschemes associated to point closures,
and the regular and singular loci of a scheme. These imports give the
ingredients for choosing a point in the singular locus as the center of
each successive blowup.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace SingularPointBlowupSequence

end SingularPointBlowupSequence

end AlgebraicGeometry.Scheme
