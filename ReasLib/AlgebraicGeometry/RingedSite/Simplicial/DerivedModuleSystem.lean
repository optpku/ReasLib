/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.ModulePullback

/-!
# Simplicial systems in the derived category of modules

A system `(K_n, K_φ)` with `K_n` in `D(O_n)` and transition maps
`K_φ : Lf_φ^* K_m ⟶ K_n` in `D(O_n)`, compatible with composition of simplex operators under the
canonical derived-pullback comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open CategoryTheory.SimplicialSites

noncomputable section

universe u v w

namespace RingedSite.Simplicial

namespace DerivedModuleSystem


variable [UnivLE.{max u v, w}]

end DerivedModuleSystem

open CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]

end RingedSite.Simplicial
