/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Basic
public import ReasLib.RingTheory.RingHom.FaithfullyFlat.Noetherian
public import ReasLib.Topology.KrullDimension.Equidimensional

@[expose] public section

/-!
# Catenarity along flat local maps

This leaf owns the source and quotient consequences of a flat local ring
homomorphism. The map is kept as an explicit `RingHom`, so the API applies to
algebra maps and to independently bundled ring maps without rebuilding local
algebra instances in downstream proofs.

@stack 033E
@stack 0AW4
-/

universe u v

open TopologicalSpace

namespace RingHom.Flat.Local

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]

-- Proof strategy: a flat local ring homomorphism is faithfully flat; apply canonical
-- Noetherian descent along faithfully flat maps.

variable [IsNoetherianRing B] [IsCatenaryRing B]
variable [EquidimensionalSpace (PrimeSpectrum B)]

-- Proof strategy: use flat going-down and the catenary dimension formula to compare maximal
-- chains in the fiber over `p`; equidimensionality of `PrimeSpectrum B` makes their lengths
-- independent of the chosen maximal prime.

-- Proof strategy: lift comparable prime chains along the faithfully flat local map and use
-- catenarity of `B` together with `equidimensional_quotient` to show all saturated chains in
-- the source interval have the same finite length.

-- Proof strategy: combine source catenarity from `catenarySpace` with the flat local dimension
-- formula and equidimensionality of the target to identify the dimensions of all source
-- irreducible components.

end RingHom.Flat.Local
