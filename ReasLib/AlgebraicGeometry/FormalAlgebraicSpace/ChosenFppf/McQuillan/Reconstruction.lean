/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.GlobalSections
public import ReasLib.AlgebraicGeometry.FormalSpectrum.ChosenFppf
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reconstruction from inverse limits of affine sections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsAffineFormalAlgebraicSpace

end IsAffineFormalAlgebraicSpace
end AlgebraicGeometry
