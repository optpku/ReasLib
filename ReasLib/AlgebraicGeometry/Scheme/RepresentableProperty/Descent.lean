/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.RepresentableProperty.BaseChange

/-!
# Imports for descent of representable morphism properties

This module re-exports the Grothendieck topology on an over category, whose
covering sieves correspond to covering sieves on the underlying objects. It
also re-exports representable morphism properties for presheaves on schemes
over a base, the fpqc topology, and the framework for local morphism properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.Scheme.representableMorphismProperty

end AlgebraicGeometry.Scheme.representableMorphismProperty
