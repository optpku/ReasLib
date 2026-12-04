/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisRealization.Unit

/-!
# Étale schemes over a field and Galois realization

This module re-exports the Galois realization and component APIs for schemes étale
over the spectrum of a field. These provide the vocabulary for comparing such
schemes with discrete actions of the Galois group of a separable closure.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end
