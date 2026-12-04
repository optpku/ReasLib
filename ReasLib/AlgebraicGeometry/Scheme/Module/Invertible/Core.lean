/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Core
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Invertible scheme modules and sections

This module re-exports the tensor-invertibility property for modules on a scheme and the
category-theoretic API for isomorphisms. It also re-exports evaluation of module sheaves
on opens of a ringed space, including the module structure over the ring of sections
and restriction of scalars along maps of section rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Invertible

end AlgebraicGeometry.Scheme.Modules.Invertible

end
