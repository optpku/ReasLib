/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.NormalSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf.PerfectClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Perfect

/-!
# Regular immersion imports for localized Chern classes

This module brings together localized Chern classes, virtual normal bundles,
and duality between normal and conormal sheaves. It also re-exports the
interfaces for perfect regular immersions, quasi-compact closed immersions,
and derived pushforward of the structure sheaf along a closed immersion.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.LocalizedChern
