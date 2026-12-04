/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Relative pseudo-coherence on affine schemes

This module combines relative pseudo-coherence and restriction to affine charts with
the associated sheaf construction and the derived category of modules with quasi-coherent
cohomology. It reexports derived sections on opens and the algebra on global functions
induced by a morphism to an affine base.
-/

@[expose] public section

open CategoryTheory RingedSpace.Hom.IsFlat
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver

end AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver
