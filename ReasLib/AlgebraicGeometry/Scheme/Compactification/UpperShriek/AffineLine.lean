/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.AffineLine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback.Flat

/-!
# Upper shriek and the affine line

This module re-exports the compactification-based upper shriek functor, the
theory of separated finite type schemes over the affine line, and derived
pullback for flat morphisms on complexes with quasi-coherent cohomology.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.StructuredArrow
open DerivedCategory.Plus.CohomologyIn
open RingedSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification
open AlgebraicGeometry.Scheme.Compactification.Of
open AlgebraicGeometry.Scheme.DerivedQCoh.Flat
open AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

end AlgebraicGeometry.Scheme.Compactification.Of
