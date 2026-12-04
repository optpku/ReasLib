/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.AffineComparison.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TorDimension.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.TorAmplitude
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Tor amplitude of the naive cotangent complex on schemes

This module re-exports the ring-level theory of Tor amplitude for naive cotangent complexes
alongside the affine comparison and the tools for perfection and finite Tor dimension on
affine schemes. It brings these together with the theories of perfect ring maps and of
flat, finitely presented, local complete intersection, and syntomic morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
