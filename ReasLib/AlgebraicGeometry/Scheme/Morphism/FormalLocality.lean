/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale.Restriction
public import Mathlib.Data.List.TFAE

/-!
# Locality of formal properties of scheme morphisms

This module re-exports the local theory of formally unramified morphisms, which can
be checked on the ring maps for affine opens in the source and target. It also
includes the formally étale restriction module and the list-based API for stating
that several conditions are equivalent.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

open AlgebraicGeometry

