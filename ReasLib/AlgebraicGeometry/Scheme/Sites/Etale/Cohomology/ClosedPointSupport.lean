/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.JacobsonSpace

/-!
# Global generation and closed-point support in étale cohomology

This module re-exports sheaf cohomology, geometric-stalk support and section
support for abelian étale sheaves. It also exposes global generation as the
condition that the counit from the constant sheaf of global sections is an
epimorphism. The scheme-theoretic setting comes from the imports on schemes
of finite type over a field, Jacobson spaces, and separably closed fields.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end
