/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PlanarJordan.ClosedInterior
import ReasLib.Geometry.DifferentialGeometry.Topology.PlanarJordan.PeriodicOrbit

open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_invariant_disk_of_periodic_orbit
    (φ : _root_.Flow ℝ ℂ) {x : ℂ}
    (hnon : ∃ s : ℝ, φ s x ≠ x) (hreturn : ∃ t > 0, φ t x = x) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ frontier U = φ.orbit x ∧
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ closure U) ∧ IsInvariant φ (closure U) := by
  obtain ⟨U, _, hU, _, hconn, _, _, _, hfrontier, _, hcompact, _, hinv, _⟩ :=
    exists_invariant_regions_of_periodic_orbit φ hnon hreturn
  obtain ⟨γ, hγ, hclose, hinj, himage⟩ :=
    DifferentialGeometry.Topology.Flow.exists_simple_closed_curve_of_periodic_orbit φ hnon hreturn
  refine ⟨U, hU, hconn, hfrontier,
    nonempty_homeomorph_closedBall_closure hU hconn hcompact hγ.continuousOn
      hclose hinj (hfrontier.trans himage.symm), ?_⟩
  intro t
  exact (hinv t).closure (φ.continuous continuous_const continuous_id)

end DifferentialGeometry.Topology.PlanarJordan
