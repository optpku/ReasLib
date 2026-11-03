/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.QuotientPullback.Dual
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open CategoryTheory.MonoidalClosed
open CategoryTheory.Functor
open CategoryTheory.Functor.LaxMonoidal
open AlgebraicGeometry
open Scheme.Modules

noncomputable section

universe u

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of A))
variable  {n : ℕ}
variable (M : ModuleCat.{u} (A ⧸ I ^ n)) [Module.Finite (A ⧸ I ^ n) M]
variable (N : ModuleCat.{u} (A ⧸ I ^ n)) [Module.Finite (A ⧸ I ^ n) N]
variable (f : M ⟶ N)

/- Remark 51.22.5 (1): the canonical morphism from the pullback of the quotient-module dual to
the internal-Hom dual of the pullback. -/

/- Remark 51.22.5 (2): the canonical pullback-dual comparison is contravariantly natural in the
quotient module. -/

variable {c : ℕ} (hcn : c ≤ n)

/- Remark 51.22.5 (3): for an `(A, n, c)`-module, the kernel of the canonical comparison is
annihilated by the `c`-th power of the pulled-back ideal. -/

/- Remark 51.22.5 (4): for an `(A, n, c)`-module, the cokernel of the canonical comparison is
annihilated by the `c`-th power of the pulled-back ideal. -/

end
