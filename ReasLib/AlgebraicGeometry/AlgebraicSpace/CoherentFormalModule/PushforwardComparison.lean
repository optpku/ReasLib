/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.MapAnnihilation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Proper

/-!
# Imports for comparing completion and pushforward

This module gathers the material on completion by ideal-power quotients, pullback of
coherent formal modules, and ideal-power annihilation of kernels and cokernels. It
also re-exports the material on coherent pushforward along proper morphisms and on
morphisms of algebraic spaces that are isomorphisms over an open subspace.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoherentFormalModules

end AlgebraicGeometry.AlgebraicSpace.CoherentFormalModules
