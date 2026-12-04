/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.RingTheory.Flatness.LocalCriterion.ClosedFiber.Noetherian

/-!
# Fibre criteria for flatness of scheme modules

This module gathers coherent and relatively flat module sheaves, flat
morphisms, and the comparison of fibres for composite scheme morphisms.
It also re-exports the setting for the Noetherian local criterion of flatness,
where the closed-fibre module is formed by tensoring over the base with its
residue field.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
