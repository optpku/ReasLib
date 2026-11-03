/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.EtaleCompletion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.RingTheory.Topology.WeaklyAdmissible.FaithfullyFlat
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Over

/-!
# Surjectivity of completed étale formal-spectrum morphisms

The canonical morphism from the formal spectrum of a completed étale algebra
is surjective exactly when the original algebra is faithfully flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalRing
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {S : Scheme.{u}} {B : Type u} [CommRing B] [TopologicalSpace B]
  [TopologicalRing.IsWeaklyAdmissibleRing B] (hB : Spec (.of B) ⟶ S)
  [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]
  (A : Type u) [CommRing A] [Algebra B A]

end AlgebraicGeometry.AffineFormalAlgebraicSpace
