/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Algebra.Ring.Ideal
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Morphism
public import ReasLib.RingTheory.Topology.CountablyIndexed

/-!
# Closed immersions into countably indexed affine formal algebraic spaces

Closed immersions into countably indexed affine formal algebraic spaces preserve
countably indexed affineness and admit presentations by quotients by closed ideals.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace IsCountablyIndexedAffine

end IsCountablyIndexedAffine

end AlgebraicGeometry.AffineFormalAlgebraicSpace
