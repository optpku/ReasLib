/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.DerivedModuleSystem
public import stacks_project.Chap85.Definition_85_14_1_System
import StacksCheckRecall

/-!
# Definition 85.14.1

In Situation 85.3.3, with a sheaf of rings `O` on `C_total`, a simplicial system
of the derived category of modules consists of objects `K_n` of `D(O_n)` and maps
`K_φ : Lf_φ^* K_m ⟶ K_n` in `D(O_n)` for `φ : m ⟶ n`, subject to
`K_{φ ∘ ψ} = K_φ ∘ Lf_φ^* K_ψ` after `Lf_{φ ∘ ψ}^* = Lf_φ^* ∘ Lf_ψ^*`.
The system is cartesian when every `K_φ` is an isomorphism. Morphisms are the
obvious stagewise natural maps.
-/

@[expose] public section

open CategoryTheory


noncomputable section

universe u v w

section


variable [UnivLE.{max u v, w}]

/- Definition 85.14.1
A simplicial derived-module system consists of component objects and transitions
satisfying composition compatibility under the canonical derived-pullback comparison. -/

end

open CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]

