/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Reduced.Curve
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Normalization.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Model

/-!
# Imports for smooth models of curves

This module brings together the setup for nonsingular projective models,
regularity of smooth morphisms, and perfect fields. It reexports the
interfaces for reduced curves after base change, normalization after a
field extension, geometric normality, and global sections of proper
schemes over fields.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.NonsingularProjectiveModel.WithIso

end AlgebraicGeometry.NonsingularProjectiveModel.WithIso
