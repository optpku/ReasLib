/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Cancellation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.NoetherNormalization
public import ReasLib.FieldTheory.Transcendence.PurelyTranscendental

/-!
# Imports for smooth factorization of finite-type morphisms

This module re-exports finite and smooth morphisms, residue fields of schemes,
and cancellation for finite presentation. It also brings together the modules on
quasi-finite morphisms in étale neighborhoods, Noether normalization, and purely
transcendental field extensions.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
