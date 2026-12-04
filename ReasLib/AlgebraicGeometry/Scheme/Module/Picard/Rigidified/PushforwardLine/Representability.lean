/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.RepresentedBy
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Rigidified.PushforwardLine
public import ReasLib.AlgebraicGeometry.Hilbert.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus

/-!
# Representability prerequisites for rigidified line bundles

This module re-exports infrastructure for rigidified line bundles and loci where
perfect derived pushforwards are vector bundles. It also brings together
presheaf representability, Hilbert functor methods, and cohomological
prerequisites for the genus of a smooth projective curve.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RigidifiedPicard

end AlgebraicGeometry.RigidifiedPicard
