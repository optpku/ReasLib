/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Polarized.FormalSystem

/-!
# Polarized formal systems for algebraization

This module re-exports the setting for sequential polarized towers over
inverse limits of rings. It brings together inverse systems of rings,
proper flat schemes of finite presentation and their pullbacks, and the
sheaf and ampleness tools for compatible invertible modules on the tower.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

end AlgebraicGeometry.Polarized
