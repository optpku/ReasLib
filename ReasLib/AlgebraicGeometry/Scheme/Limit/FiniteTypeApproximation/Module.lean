/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent

/-!
# Coherent modules and finite-type approximation

This module re-exports the affine finite-type approximation interface and the
theory of coherent sheaves of modules on schemes. On a locally Noetherian
scheme, a quasi-coherent module is coherent precisely when its sections on
affine opens are finitely generated over their coordinate rings.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
