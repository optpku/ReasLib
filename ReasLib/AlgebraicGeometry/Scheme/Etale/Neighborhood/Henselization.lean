/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Cofiltered
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Sections
public import ReasLib.RingTheory.Henselian.Henselization.Presentation.PointedEtale

/-!
# Étale neighborhood imports for henselization

This module collects elementary étale neighborhoods and their underlying scheme
functor, colimits of rings, and the pointed étale presentation of the henselization
of a localization at a prime. In that presentation the étale algebras are equipped
with a point over the residue field of the prime.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

end AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary
