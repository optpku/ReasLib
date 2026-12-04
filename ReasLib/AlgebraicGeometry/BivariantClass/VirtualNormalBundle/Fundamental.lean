/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.TopChern
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Imports for virtual normal bundles and fundamental classes

This module re-exports regular closed immersions and the closed-immersion
module for virtual normal bundles. Its intersection-theory imports cover
top Chern classes defined using the rank decomposition, relative cycles,
and reindexing relative Chow groups by changes of dimension function.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
