/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Adjunction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

variable {S : Scheme.{u}} [IsNoetherian S]
variable {X Y : Scheme.FiniteTypeSeparatedOver S}

/- Proposition 48.32.2: in Situation 48.16.1, for a morphism f : X ⟶ Y of FTS_S, the
functors Rf_! and f^! are adjoint in the sense that for K in Dᵇ_Coh(O_X) and
L in D⁺_Coh(O_Y) one has Hom_X(K, f^! L) = Hom_{Pro D⁺_Coh(O_Y)}(Rf_! K, L)
bifunctorially in K and L. -/

