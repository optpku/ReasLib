/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Automorphism.SurfaceCounterexample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.SurfaceCounterexample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme
open Scheme.DerivedQCoh.ProperDualizingComplex
open Scheme.IdealSheafData
open Scheme.Modules
open scoped AlgebraicGeometry

universe u

/- Remark 109.5.2 (1): the boundedness argument for automorphisms of curves fails for
moduli of surfaces: K3 surfaces over fields can have infinite discrete automorphism groups. -/

/- Remark 109.5.2 (2): on a projective surface over a field, the Hilbert polynomials of
two ample invertible sheaves do not give an a priori bound on that of their tensor product. -/

/- Remark 109.5.2 (3): the intersection number of two ample effective Cartier divisors
on a projective surface has no upper bound in terms of their self-intersection numbers. -/

