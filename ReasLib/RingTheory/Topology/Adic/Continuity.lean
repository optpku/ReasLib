/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Topology.Adic.Basic

/-!
# Continuity for adic topologies

@stack 07E9
@stack 07EC
-/

@[expose] public section

open scoped Topology

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace RingHom

section OpenKernel

variable [TopologicalSpace R] [IsTopologicalRing R]
variable [TopologicalSpace S] [IsTopologicalRing S]

end OpenKernel

section DiscreteTarget

variable [TopologicalSpace R] [IsTopologicalRing R]
variable [TopologicalSpace S] [IsTopologicalRing S] [DiscreteTopology S]

end DiscreteTarget

/-- A ring homomorphism is adically continuous from `I` to `J` when some
power of `I` maps into `J`.  This formulation is independent of ambient
topology instances and is the canonical input for completion constructions. -/
@[stacks 07E9 "adic-continuous ring maps"]
def AdicContinuous (φ : R →+* S) (I : Ideal R) (J : Ideal S) : Prop :=
  ∃ n : ℕ, Ideal.map φ (I ^ n) ≤ J

namespace AdicContinuous

/-- Topological continuity between adic topologies gives adic continuity. -/
-- Local instance justification (noncanonical choice): The hypothesis selects the explicitly supplied I-adic and J-adic topologies, not ambient canonical instances.
theorem of_continuous (φ : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : letI : TopologicalSpace R := I.adicTopology
         letI : TopologicalSpace S := J.adicTopology
         Continuous φ) :
    φ.AdicContinuous I J := by
  letI : TopologicalSpace R := I.adicTopology
  letI : TopologicalSpace S := J.adicTopology
  have h0c : ContinuousAt φ (0 : R) := h.continuousAt
  have h0' := h0c
  change Filter.Tendsto φ (𝓝 (0 : R)) (𝓝 (φ 0)) at h0'
  rw [map_zero φ] at h0'
  have hJmem : (J : Set S) ∈ 𝓝 (0 : S) := by
    rw [J.hasBasis_nhds_zero_adic.mem_iff]
    exact ⟨1, trivial, by simpa⟩
  have hpre : φ ⁻¹' (J : Set S) ∈ 𝓝 (0 : R) := h0' hJmem
  rcases I.hasBasis_nhds_zero_adic.mem_iff.mp hpre with ⟨n, -, hn⟩
  refine ⟨n, ?_⟩
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact hn hx

/-- A chosen exponent witnessing adic continuity. -/
@[stacks 07E9 "chosen exponent witnessing adic continuity"]
noncomputable def exponent {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : φ.AdicContinuous I J) : ℕ :=
  Classical.choose h

end AdicContinuous

end RingHom

namespace Ideal

end Ideal
