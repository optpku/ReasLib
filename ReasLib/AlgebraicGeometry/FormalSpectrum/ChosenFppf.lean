/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.ULift
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PresheafColimit

/-!
# Formal spectra on the full chosen fppf site

The weak-ideal quotient diagram defines a sheaf colimit with canonical quotient-stage maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology IsLocalRing
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace.FppfFormalSpectrum

end AlgebraicGeometry.AffineFormalAlgebraicSpace.FppfFormalSpectrum
