/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ProjectiveSpace
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Tensor
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.Power
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Comparison
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Constructors
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Cover
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Factorization

/-!
# Projective and quasi-projective morphisms with ample modules

This module relates proper morphisms carrying relatively ample modules to local projectivity and
compares projective and quasi-projective morphisms over bases admitting ample invertible modules
with their H-projective variants, geometric ampleness criteria, and relative-Proj presentations.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace QuasiProjective

end QuasiProjective

namespace Projective

end Projective

end AlgebraicGeometry
