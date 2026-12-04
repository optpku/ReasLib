/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Inequalities
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.Target
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic

/-!
# Blowups and formal module restriction

This module brings together blowups, including those with center disjoint from a
chosen open subscheme, and the dimensions of scheme-theoretic fibres. It also
re-exports restriction of coherent formal modules, completion and depth
infrastructure, and dualizing complexes over Noetherian rings.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
