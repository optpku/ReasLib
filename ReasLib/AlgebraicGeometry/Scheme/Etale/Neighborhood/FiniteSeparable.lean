/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.RingTheory.RingHom.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.ResidueField
public import ReasLib.RingTheory.Etale.Point.FiniteSeparable

/-!
# Residue fields of étale neighbourhoods and finite separable extensions

This module re-exports the canonical algebra structure of the residue field at a
chosen point of an étale neighbourhood over the residue field of the base point.
It also re-exports the ring-theoretic setup for realizing finite separable residue
field extensions by pointed étale algebras, together with open covers and étale ring maps.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood

end AlgebraicGeometry.Scheme.EtaleNeighborhood
