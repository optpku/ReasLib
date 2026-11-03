/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.DerivedComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback.Truncation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction.Opens
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange

/-! # Canonical higher-direct-image base change

The comparison is built in every degree from ordinary/derived comparison,
functorial upper truncation, the derived base-change mate, and the coefficient
counit. Arbitrary base change is retained throughout.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

end AlgebraicGeometry.RingedSpace.Hom
