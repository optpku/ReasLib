/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine quasi-finite loci

This leaf connects the ring-theoretic predicate `Algebra.QuasiFiniteAt` with the pointwise
quasi-finite predicate on an affine scheme morphism.  The pointwise bridge is kept independent of
finite type; the open-locus theorem carries the finite-type assumption required by the source.

@stack 00QA
-/

@[expose] public section

open AlgebraicGeometry
open RingHom
open Topology

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S]

end Scheme.Hom
end AlgebraicGeometry
