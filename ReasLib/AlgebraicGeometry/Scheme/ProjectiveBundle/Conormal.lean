/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Section
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.Conormal

/-!
# Conormal sheaves of projective-bundle sections

This leaf identifies the conormal sheaf of a section classified by an invertible quotient with
the kernel of that quotient tensored with the chosen tensor inverse of its target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]

end AlgebraicGeometry.Scheme.ProjectiveBundle
