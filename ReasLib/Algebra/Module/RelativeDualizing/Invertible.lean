/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Presentation
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange.Bijective
public import ReasLib.RingTheory.PicardGroup.Invertible
public import ReasLib.RingTheory.RingHom.Fiber.Module

/-!
# Relative dualizing modules, invertibility, and fibers

This module collects the presentation, flatness, and base-change imports
for relative dualizing modules. It also re-exports the theory of invertible
modules and finite locally free modules of rank one, together with the
comparison between tensoring a module with a fiber algebra and extending
scalars to the corresponding residue field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Algebra.DualModule

universe u

namespace Algebra.RelativeDualizingModule.Presentation

end Algebra.RelativeDualizingModule.Presentation
