/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.InvertibleQuotient.Conormal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Open trivializations of invertible quotients

An open trivialization records only an isomorphism between the restricted
invertible target and the structure module.  Its sectionwise quotient and the
corresponding kernel--tensor-inverse comparison are derived from that
isomorphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.InvertibleQuotient

variable {X : Scheme.{u}} {E : X.Modules}

namespace OpenTrivialization

end OpenTrivialization

end CategoryTheory.InvertibleQuotient
