/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Over
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AlgebraMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace.Types
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType

/-!
# Noetherianity and finite type of affine formal spectra

Finite type of the special fiber of a complete algebra over a Noetherian ring
implies local Noetherianity of its formal spectrum and local finite type of the
induced morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicSpace FormalAlgebraicSpace AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace
