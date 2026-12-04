/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Biproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Section
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Realization
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Imports for projective bundle compactification

This module brings together projective bundle sections, vector bundles of
quasi-coherent modules, and relative spectra. It also gathers the universal
maps from symmetric algebras and the theory of relative dimension, flatness,
affineness, and separatedness of morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle.Compactification

variable {X E : Scheme.{u}} (C : X.Modules)

variable [C.IsQuasicoherent]

end AlgebraicGeometry.Scheme.ProjectiveBundle.Compactification
