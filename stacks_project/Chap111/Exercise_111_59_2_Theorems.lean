/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Properties
public import ReasLib.AlgebraicGeometry.Curve.RiemannHurwitz
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

/- Exercise 111.59.2 (Theorems) (1): pushforward along a quasi-compact quasi-separated
morphism preserves quasi-coherent modules. -/

/- Exercise 111.59.2 (Theorems) (2): cohomology of a coherent sheaf on a projective variety
over a field is finite over the base; the owner is finiteness of coherent cohomology for a
proper morphism to Spec of a Noetherian ring. -/

/- Exercise 111.59.2 (Theorems) (3): Serre duality for a projective scheme over a field:
morphisms into the dualizing module are identified with the ground-field dual of top-degree
cohomology; the owner applies to proper schemes over a field. -/

/- Exercise 111.59.2 (Theorems) (4): Riemann–Hurwitz for a finite separable morphism of
smooth proper curves: `2 * gX - 2 = (2 * gY - 2) * deg(f) + deg(R)`, where `R` is the
effective Cartier divisor defined by the Kähler different. -/

