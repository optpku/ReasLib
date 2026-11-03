/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.MittagLeffler.PowerSeries
public import ReasLib.RingTheory.Flatness.MittagLeffler.Projective

/-!
# Projectivity detected by power-series embeddings

This leaf specializes the universally-injective projectivity criterion to the canonical flat
Mittag-Leffler module of finite-variable formal power series over a Noetherian ring.
-/

@[expose] public section

universe u v

namespace LinearMap.UniversallyInjective

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {n : ℕ} {f : M →ₗ[R] MvPowerSeries (Fin n) R}

end LinearMap.UniversallyInjective
