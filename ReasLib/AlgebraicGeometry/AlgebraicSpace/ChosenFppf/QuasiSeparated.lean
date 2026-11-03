/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.QuasiCompactPullback

/-!
# Quasi-separated algebraic spaces on a chosen big fppf site

A sheaf on `(Sch/S)_fppf` is a quasi-separated algebraic space when it is an
algebraic space and fibre products of morphisms from quasi-compact schemes
into it are quasi-compact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace IsQuasiSeparated

end IsQuasiSeparated

end AlgebraicGeometry.ChosenBigFppfSite
