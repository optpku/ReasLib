/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Colimit
public import ReasLib.RingTheory.Topology.Adic.Weakly

/-!
# Weakly adic rings and affine formal algebraic spaces

This module re-exports directed affine thickening presentations of affine
formal algebraic spaces, the construction of formal spectra as fppf sheaf
colimits of affine quotient spectra, and the theory of weakly adic rings.
In a weakly adic ring, the topology is complete and separated, and the
closures of the powers of some ideal form a neighborhood basis at zero.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace IsWeaklyAdic

end IsWeaklyAdic

end AlgebraicGeometry.AffineFormalAlgebraicSpace
