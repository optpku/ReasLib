/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Compactness.Compact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Quasi-compact algebraic spaces on a chosen big fppf site

A sheaf on `(Sch/S)_fppf` is a quasi-compact algebraic space when it is an
algebraic space and admits a relatively étale locally surjective atlas from a
sheafified representable of a quasi-compact object of the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace IsQuasiCompact

end IsQuasiCompact

end AlgebraicGeometry.ChosenBigFppfSite
