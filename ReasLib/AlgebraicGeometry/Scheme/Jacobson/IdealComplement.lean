/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Jacobson
public import ReasLib.RingTheory.Jacobson.Localization

/-!
# Jacobson complements of closed subsets in affine schemes

The complement of the zero locus of an ideal contained in the Jacobson radical
of a Noetherian ring is Jacobson, with the punctured spectrum of a local ring
and the complement of the Jacobson radical as canonical specializations.
-/

@[expose] public section

open AlgebraicGeometry PrimeSpectrum
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

end AlgebraicGeometry
