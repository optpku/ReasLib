/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Excellent
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Imports for permanence properties of excellent schemes

This module re-exports excellence and quasi-excellence, defined by the
corresponding ring properties on affine neighbourhoods, alongside the theory of
Japanese and Nagata schemes. It also brings together finite-type morphisms,
adic completions, and Dedekind domains.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
