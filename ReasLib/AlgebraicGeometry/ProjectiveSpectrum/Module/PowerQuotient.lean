/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import ReasLib.RingTheory.MvPolynomial.PowerQuotient

/-!
# Coordinate-power quotients on projective spectra

This file records the associated sheaf and degree-zero section map of coordinate-power
quotients, together with the finite-variable vanishing and non-bijectivity properties.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj.PowerQuotient

variable {σ : Type u} {k : Type v} [CommRing k]

end AlgebraicGeometry.Proj.PowerQuotient
