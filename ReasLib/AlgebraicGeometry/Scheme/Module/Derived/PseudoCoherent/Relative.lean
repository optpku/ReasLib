/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.AffineSpace
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact

/-!
# Relative pseudo-coherence on schemes

Relative pseudo-coherence is tested on compatible affine covers by embedding each affine
piece into a finite-dimensional affine space over the corresponding affine base.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived
