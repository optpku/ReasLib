/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.Schoenflies.JordanClosed
import Mathlib.Topology.Homeomorph.Lemmas
import ReasLib.Geometry.DifferentialGeometry.Topology.PlanarJordan.Homeomorph

open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem isArcBetween_image (e : Plane ≃ₜ Plane) {A : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) : IsArcBetween (e '' A) (e p) (e q) := by
  obtain ⟨f, hfc, hfi, hf, hp, hq⟩ := hA
  refine ⟨e ∘ f, e.continuous.comp_continuousOn hfc,
    fun _ hx _ hy hxy => hfi hx hy (e.injective hxy), ?_, ?_, ?_⟩
  · rw [image_comp, hf]
  · exact congrArg e hp
  · exact congrArg e hq

theorem isJordanCurve_image (e : Plane ≃ₜ Plane) {C : Set Plane}
    (hC : IsJordanCurve C) : IsJordanCurve (e '' C) := by
  obtain ⟨f, hf, himage⟩ := hC
  refine ⟨e ∘ f, ⟨e.continuous.comp_continuousOn hf.continuousOn,
    congrArg e hf.closes, fun _ hx _ hy hxy => hf.injOn hx hy (e.injective hxy)⟩, ?_⟩
  rw [image_comp, himage]

end DifferentialGeometry.Topology.PlanarJordan
