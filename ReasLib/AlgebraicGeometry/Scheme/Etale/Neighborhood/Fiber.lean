/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

/-!
# Étale neighbourhoods and fibres

This module re-exports the category of pointed étale neighbourhoods and its full
subcategory of elementary neighbourhoods. It also re-exports the theory of fibres
of étale morphisms, which are étale schemes over the residue fields of the base points.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood

end AlgebraicGeometry.Scheme.EtaleNeighborhood
