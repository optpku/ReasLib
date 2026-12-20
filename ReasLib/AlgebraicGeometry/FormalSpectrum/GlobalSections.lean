/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import ReasLib.AlgebraicGeometry.LocallyTopologicallyRingedSpace
public import ReasLib.AlgebraicGeometry.FormalSpectrum.OpenPrime
public import ReasLib.RingTheory.Topology.Adic.Complete
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# A neighborhood basis for formal spectrum global sections

In an admissible topological ring, the ideals of definition form a neighborhood basis
at zero. To refine an open ideal, intersect it with a fixed ideal of definition. The
intersection is open, and its powers lie in the corresponding powers of the fixed ideal.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite Topology TopologicalSpace
open AlgebraicGeometry.Spec (structureSheaf)

namespace AlgebraicGeometry.FormalSpectrum

section

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

end

variable {A : Type u} [CommRing A] [TopologicalSpace A] [TopologicalRing.IsAdmissibleRing A]

private theorem idealOfDefinition_nhds_basis :
    (𝓝 (0 : A)).HasBasis
      (fun _ : {I : Ideal A // TopologicalRing.Ideal.IsIdealOfDefinition I} => True)
      (fun I => (I.val : Set A)) := by
  obtain ⟨I, hI⟩ := TopologicalRing.IsPreadmissibleRing.exists_ideal_isIdealOfDefinition (R := A)
  refine (IsLinearTopology.hasBasis_open_ideal (R := A)).to_hasBasis ?_ ?_
  · intro J hJ
    have hIJ : TopologicalRing.Ideal.IsIdealOfDefinition (I ⊓ J) := by
      refine ⟨hI.1.inter hJ, ?_⟩
      intro U hU
      obtain ⟨n, hn⟩ := hI.2 U hU
      have hpow : (I ⊓ J) ^ n ≤ I ^ n := pow_le_pow_left' inf_le_left n
      exact ⟨n, fun x hx => hn (hpow hx)⟩
    exact ⟨⟨I ⊓ J, hIJ⟩, trivial, inf_le_right⟩
  · intro J _
    exact ⟨J.val, J.property.1, Set.Subset.rfl⟩

end AlgebraicGeometry.FormalSpectrum
