/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction

/-!
# Chow cohomology imports for excess intersection

This module re-exports the closed-immersion deformation imports together with
restriction in operational Chow cohomology and Chern classes assembled over
clopen rank loci. The latter give classes degree by degree and total classes
in completed Chow cohomology when the ranks are unbounded.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle.ShortExact

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle.ShortExact
