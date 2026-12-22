/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.ProperSupport
public import ReasLib.AlgebraicGeometry.NonseparatedAlgebraization.Scheme

/-!
# The coherent formal module on the non-separated algebraization example

The inverse system `(F_n)` is the pushforward of `tilde(A[x] / (x, t^n))` along the first
chart, equivalently `A_n[x]/(x)` on the first chart and `0` on the second.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.NonseparatedAlgebraization

/-- The ideal `(x, t^n)` in `A[x]`, presenting the chartwise module `A_n[x]/(x)`. -/
def chartStageIdeal (k : Type u) [Field k] (n : ℕ) :
    Ideal (Polynomial (PowerSeries k)) :=
  Ideal.span {Polynomial.X} ⊔ ((Ideal.span {(PowerSeries.X : PowerSeries k)}) ^ n).map Polynomial.C

/-- The `A[x]`-module `A[x] / (x, t^n)`. -/
def chartStageModule (k : Type u) [Field k] (n : ℕ) :
    ModuleCat (CommRingCat.of (Polynomial (PowerSeries k))) :=
  ModuleCat.of _ (Polynomial (PowerSeries k) ⧸ chartStageIdeal k n)

/-- The quasi-coherent sheaf on `Spec(A[x])` associated to `A[x] / (x, t^n)`. -/
def chartStage (k : Type u) [Field k] (n : ℕ) : (Scheme.polynomialLine (PowerSeries k)).Modules :=
  (tilde.functor (CommRingCat.of (Polynomial (PowerSeries k)))).obj
    (chartStageModule k n)

/-- The `A[x]`-linear successor map `A[x]/(x, t^{n+1}) → A[x]/(x, t^n)`. -/
def chartStageFactor (k : Type u) [Field k] (n : ℕ) :
    Polynomial (PowerSeries k) ⧸ chartStageIdeal k (n + 1) →ₗ[Polynomial (PowerSeries k)]
      Polynomial (PowerSeries k) ⧸ chartStageIdeal k n :=
  (Ideal.Quotient.factorₐ (Polynomial (PowerSeries k))
    (sup_le_sup le_rfl
      (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ n))))).toLinearMap

/-- The sheaf morphism on `Spec(A[x])` induced by the successor quotient. -/
def chartStageHom (k : Type u) [Field k] (n : ℕ) :
    chartStage k (n + 1) ⟶ chartStage k n :=
  (tilde.functor (CommRingCat.of (Polynomial (PowerSeries k)))).map
    (ModuleCat.ofHom (chartStageFactor k n))

end AlgebraicGeometry.NonseparatedAlgebraization
