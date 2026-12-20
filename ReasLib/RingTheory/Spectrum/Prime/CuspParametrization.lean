/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# A localized parametrization of the plane cusp

Over a commutative ring `k`, `Cusp.cuspAway k` is the polynomial ring
`k[t]` with `t - 1` inverted. The algebra map `Cusp.cuspHom` sends the
coordinate functions `x` and `y` to `t ^ 2` and `t ^ 3`, respectively,
so their images satisfy the cusp equation `y ^ 2 = x ^ 3`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Localization PrimeSpectrum

universe u

namespace Cusp

/-- The localization `k[t, 1 / (t - 1)]`. -/
abbrev cuspAway (k : Type u) [CommRing k] : Type u :=
  Away (Polynomial.X - 1 : Polynomial k)

/-- The `k`-algebra structure on `k[t, 1 / (t - 1)]`. -/
instance instAlgebra {k : Type u} [CommRing k] : Algebra k (cuspAway k) :=
  ((algebraMap (Polynomial k) (cuspAway k)).comp (algebraMap k (Polynomial k))).toAlgebra

/-- The localized parametrization sending `x` to `t²` and `y` to `t³`. -/
def cuspHom (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k →ₐ[k] cuspAway k :=
  aeval ![algebraMap (Polynomial k) (cuspAway k) (Polynomial.X ^ 2),
    algebraMap (Polynomial k) (cuspAway k) (Polynomial.X ^ 3)]

end Cusp

