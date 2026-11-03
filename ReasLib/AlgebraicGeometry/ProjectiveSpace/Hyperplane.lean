/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme

/-!
# Hyperplanes in projective space

A hyperplane in a chosen projective-space model is the zero scheme of a nonzero section of its
tautological sheaf. Such a hyperplane is itself a projective space of one lower dimension, and
the identification preserves the tautological sheaf.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ProjectiveSpaceOver

variable {S : Scheme.{u}} {n : ℕ} 

end ProjectiveSpaceOver

section

variable {k : Type u} [Field k] {n : ℕ}

namespace ProjectiveSpaceHyperplane

variable {H : Scheme.{u}} 

end ProjectiveSpaceHyperplane

end

end AlgebraicGeometry
