/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Devissage.FinitePresentation
import StacksCheckRecall

@[expose] public section

universe u

variable {R : Type u} [CommRing R] {S : FGAlgCat.{u} R}
variable {N : FGModuleCat.{u} S.obj} {r : PrimeSpectrum R}
variable (D : Module.Devissage.Complete R S N r)
variable [Algebra.FinitePresentation R S.obj]

/- Remark 38.6.3: assuming `S` is finitely presented over `R`, finite presentation of the
source module over `S`, of the initial module over `A₀`, of its restriction to `B₀`, and of
every stage module over both `Aᵢ` and `Bᵢ` are equivalent. -/

