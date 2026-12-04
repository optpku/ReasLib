/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.FiniteEtaleExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Properties
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Realization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism

/-!
# Algebra sheaves and relative spectra for finite étale extensions

This module re-exports the structure-sheaf algebra on `X` obtained by pushing forward the
structure sheaf of `V` along a composite `V ⟶ U ⟶ X`. It brings together relative-spectrum
constructions and base-change comparisons, along with coherence, stalkwise depth, finite locally
free rank, and reflexivity for module sheaves. The imports also provide étale morphisms of schemes
and stalkwise flatness for morphisms of ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open RingedSpace
open scoped AlgebraicGeometry ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
