/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Bertini theorem for projective hyperplane sections

A smooth irreducible scheme of dimension at least two over an algebraically closed field has a
smooth irreducible hyperplane section in any chosen projective presentation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectivePresentation

end AlgebraicGeometry.ProjectivePresentation
