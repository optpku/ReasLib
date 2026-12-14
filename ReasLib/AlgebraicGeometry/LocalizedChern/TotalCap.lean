/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Rational
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental
public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.NormalSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf.PerfectClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Perfect
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.BivariantClass.Nonnegative.Rational

/-!
# Rational Chow group imports for total cap products

This module re-exports the rational Chow and nonnegatively graded bivariant
interfaces alongside the fundamental-cycle setup for localized Chern
classes. Its exports include the finite set of relative dimensions of the
generic points of a quasi-compact scheme locally of finite type over the base.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

open AlgebraicGeometry.BivariantClass.Nonnegative

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
