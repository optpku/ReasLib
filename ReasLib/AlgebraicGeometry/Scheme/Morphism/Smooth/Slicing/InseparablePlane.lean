/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Fiber
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# An inseparable point of the affine plane

This file constructs a closed point on a positive-dimensional fibre of the
smooth affine-plane projection which admits no compatible lift from a scheme
étale over the affine line.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.InseparablePlanePoint

variable (p : ℕ) [Fact p.Prime]

/-- The ideal `(x, y ^ p - a)` defining the distinguished affine-plane point. -/
def pointIdeal (k : Type u) [Field k] (a : k) :
    Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2),
    MvPolynomial.X (1 : Fin 2) ^ p - MvPolynomial.C a}

/-- The coordinate-ring map `k[x] → k[x, y]` sending `x` to the first coordinate. -/
def projectionRingHom (k : Type u) [Field k] :
    Polynomial k →+* MvPolynomial (Fin 2) k :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 2))

/-- The affine-plane projection induced by `k[x] → k[x, y]`. -/
def projection (k : Type u) [Field k] :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶
      Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (projectionRingHom k))

end AlgebraicGeometry.InseparablePlanePoint
