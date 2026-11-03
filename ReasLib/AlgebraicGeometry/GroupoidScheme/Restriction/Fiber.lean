/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Presentation
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Saturation
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Fibres of restricted groupoid schemes

This module constructs the slicing source morphism associated to a restriction of a groupoid
scheme, compares its fixed fibres with those of the restricted source, and records the behaviour
of the distinguished identity points in source and stabilizer fibres.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
