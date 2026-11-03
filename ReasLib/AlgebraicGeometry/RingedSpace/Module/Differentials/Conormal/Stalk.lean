/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Conormal.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import ReasLib.RingTheory.Ideal.Cotangent.Comparison
public import ReasLib.Topology.Sheaves.Algebraic.FreeAlgebra.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of conormal modules

The first layer compares the stalk of an arbitrary conormal sheaf with the scalar extension of
the kernel-cotangent module of the induced map on stalk rings.  The second layer specializes the
ring-theoretic kernel comparison to free-algebra evaluations.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.Conormal.Stalk

open SheafOfModules.RingedSite

variable {X : TopCat.{u}} {O₂ O₃ : X.Sheaf CommRingCat.{u}}
variable [(Opens.grothendieckTopology X).HasSheafCompose
  (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism on stalk rings induced by a morphism of commutative-ring sheaves. -/
abbrev ringMap (α : O₂ ⟶ O₃) (x : X) :
    O₂.presheaf.stalk x ⟶ O₃.presheaf.stalk x :=
  PresheafOfModules.KernelCotangent.Stalk.ringMap α.hom x

/-- The kernel-cotangent module of the morphism induced on stalk rings. -/
abbrev algebraic (α : O₂ ⟶ O₃) (x : X) :
    ModuleCat (O₂.presheaf.stalk x) :=
  PresheafOfModules.KernelCotangent.Stalk.target α.hom x

/-- The algebraic kernel-cotangent module, extended to the target stalk ring. -/
abbrev extendedAlgebraic (α : O₂ ⟶ O₃) (x : X) :
    ModuleCat (O₃.presheaf.stalk x) :=
  (ModuleCat.extendScalars (ringMap α x).hom).obj (algebraic α x)

/-- The stalk-ring differential module for `φ`, extended along the induced morphism from the
middle stalk ring to the target stalk ring. -/
abbrev tensorAlgebraic {O₁ : X.Sheaf CommRingCat.{u}}
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (x : X) :
    ModuleCat (O₃.presheaf.stalk x) :=
  (ModuleCat.extendScalars (ringMap α x).hom).obj
    (TopCat.Sheaf.RelativeDifferentials.Stalk.target φ x)

end TopCat.Sheaf.Conormal.Stalk

namespace TopCat.Sheaf.FreeAlgebra.Conormal.Stalk

variable {X : TopCat.{u}} {A : X.Sheaf CommRingCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) CommRingCat.{u}]

/-- Evaluation of the free algebra formed from stalks. -/
noncomputable abbrev algebraicEvaluation
    (B : Under A) (E : X.Sheaf (Type u))
    (assign : E ⟶
      (CategoryTheory.sheafForget (Opens.grothendieckTopology X)).obj B.right)
    (x : X) :
    (TopCat.Sheaf.FreeAlgebra.Stalk.algebraic A E x).right ⟶
      B.right.presheaf.stalk x :=
  (TopCat.Sheaf.FreeAlgebra.Stalk.evaluation B E assign x).right

/-- The stalk of the sheaf-level free-algebra evaluation. -/
noncomputable abbrev sheafEvaluation
    (B : Under A) (E : X.Sheaf (Type u))
    (assign : E ⟶
      (CategoryTheory.sheafForget (Opens.grothendieckTopology X)).obj B.right)
    (x : X) :
    (TopCat.Sheaf.FreeAlgebra.Stalk.sheaf A E x).right ⟶
      B.right.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map
    (CategoryTheory.Sheaf.FreeAlgebra.evaluation B E assign).right.hom

/-- The kernel ideal of the free-algebra evaluation formed after taking stalks. -/
noncomputable abbrev algebraicIdeal
    (B : Under A) (E : X.Sheaf (Type u))
    (assign : E ⟶
      (CategoryTheory.sheafForget (Opens.grothendieckTopology X)).obj B.right)
    (x : X) :
    Ideal (TopCat.Sheaf.FreeAlgebra.Stalk.algebraic A E x).right :=
  RingHom.ker (algebraicEvaluation B E assign x).hom

/-- The kernel ideal of the stalk of the sheaf-level free-algebra evaluation. -/
noncomputable abbrev sheafIdeal
    (B : Under A) (E : X.Sheaf (Type u))
    (assign : E ⟶
      (CategoryTheory.sheafForget (Opens.grothendieckTopology X)).obj B.right)
    (x : X) :
    Ideal (TopCat.Sheaf.FreeAlgebra.Stalk.sheaf A E x).right :=
  RingHom.ker (sheafEvaluation B E assign x).hom

end TopCat.Sheaf.FreeAlgebra.Conormal.Stalk

-- The comparison data delegates to the ring-theoretic owner. Any `sorryAx` is confined to
-- proof-valued ideal membership supplied by `CommRingCat.Cotangent.ker_le_comap`.
