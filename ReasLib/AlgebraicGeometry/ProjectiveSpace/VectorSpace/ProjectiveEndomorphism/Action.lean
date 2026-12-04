/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.ProjFromSections

/-!
# Imports for projective endomorphism actions

This module re-exports the symmetric-algebra construction of the projective
scheme of a vector space and the interface for morphisms to projective spectra
from sections of an invertible module.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism

variable (k : Type u) [Field k]
variable (V : Type u) [AddCommGroup V] [Module k V]

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism
