/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Support
public import ReasLib.AlgebraicGeometry.LocalizedChern.Mixed
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Completion
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical

/-!
# Localized total Chern classes on supported-perfect `K₀`

The canonical mixed cutoff series at bound `1` gives a multiplicative map
from the triangulated Grothendieck group of supported perfect complexes
to ambient degree-zero and positive localized bivariant classes.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.BivariantClass.Cutoff
open AlgebraicGeometry.BivariantClass.Cutoff.Family
open AlgebraicGeometry.LocalizedChern

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

end AlgebraicGeometry.Scheme.K0WithSupport
