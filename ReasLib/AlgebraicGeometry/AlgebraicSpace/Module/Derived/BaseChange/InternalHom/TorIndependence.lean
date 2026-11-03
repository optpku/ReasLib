/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.AffineSpectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.InternalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent
public import ReasLib.RingTheory.RingHom.TorDimension

/-! # Affine Tor-independent internal-Hom base change -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits CategoryTheory.MonoidalClosed CategoryTheory.DerivedCategory
open DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange.InternalHom

end AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange.InternalHom
