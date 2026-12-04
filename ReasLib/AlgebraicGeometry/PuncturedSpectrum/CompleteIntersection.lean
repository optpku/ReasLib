/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Picard
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.UniqueFactorization
public import ReasLib.RingTheory.UniqueFactorizationDomain.RegularLocal
public import ReasLib.RingTheory.CompleteIntersection.Local

/-!
# Punctured spectra of local complete intersections

This module brings together the Picard theory of punctured spectra and the map on
spectra induced by completion at the maximal ideal. It also re-exports Picard theory
and unique factorization results, including material on regular local rings, along
with the definition of complete-intersection local rings via their completions.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum
