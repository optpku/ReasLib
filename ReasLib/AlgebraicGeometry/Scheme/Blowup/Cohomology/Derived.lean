/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineDerived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor

/-!
# Derived cohomology of affine blowups

Above a cohomological cutoff for the blowup twists, twisted derived pullback followed by
derived global sections is computed by tensoring with the corresponding ideal power.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
