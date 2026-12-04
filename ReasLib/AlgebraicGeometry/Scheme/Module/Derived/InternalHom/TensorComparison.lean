/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InjectiveDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TorDimension.Affine

/-!
# Finiteness and tensor comparisons for derived internal Hom

This module gathers perfectness criteria for derived internal-Hom comparisons with
coherence and finiteness conditions on the resulting complexes. It also re-exports
affine criteria for perfectness, pseudo-coherence, and Tor-dimension, together
with injective amplitude and quasi-coherent cohomology.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure
open AlgebraicGeometry.RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.InternalHom.TensorLeft

end AlgebraicGeometry.Scheme.ModuleDerived.InternalHom.TensorLeft

namespace AlgebraicGeometry.Scheme.ModuleDerived.InternalHom.TensorRight

end AlgebraicGeometry.Scheme.ModuleDerived.InternalHom.TensorRight
