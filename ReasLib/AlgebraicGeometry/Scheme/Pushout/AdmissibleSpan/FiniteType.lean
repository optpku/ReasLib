/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.StructureMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.Pullback.FiniteType

/-!
# Admissible pushout tools for finite-type questions

This module re-exports the admissible-span pushout API, Mathlib's theory of
Noetherian schemes, and the finite-type ring pullback module. The ring-theoretic
setting is the pullback of algebras over a common quotient, the affine
counterpart of a scheme pushout.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan

end AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan
