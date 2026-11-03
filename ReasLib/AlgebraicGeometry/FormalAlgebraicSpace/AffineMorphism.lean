/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
public import ReasLib.RingTheory.Topology.Adic.Complete
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ring homomorphisms inducing morphisms of affine formal algebraic spaces

Compatible quotient-ring maps induce morphisms of canonical power-thickening diagrams.
Their Yoneda colimits describe the contravariant ring-to-formal-space correspondence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.AffineFormalAlgebraicSpace
