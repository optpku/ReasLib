/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximationLimitSystem :
  ∀ {I : Type u} [Preorder I]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S) (c : Cone D) (i : I)
    (Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S) (xCone : Cone Xsys)
    (toS : xCone.pt ⟶ c.pt),
    Type (u + 1))

namespace FiniteTypeApproximationLimitSystem

#check (AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximationLimitSystem.ofDiagram :
  ∀ {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) (c : Cone D) (i : I)
    (Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S) (xCone : Cone Xsys)
    (toS : xCone.pt ⟶ c.pt)
    (approximation : FiniteTypeApproximationDiagram toS (c.π.app i))
    (finiteType_toBi : FiniteType approximation.toBi)
    (closedImmersion_toLimitBaseChange :
      IsClosedImmersion (pullback.lift toS approximation.toW approximation.comm.w.symm))
    (toImage : Xsys ⟶
      baseChangeOverDiagram D (OrderDual.toDual i) approximation.toBi)
    (image : ∀ j : Over (OrderDual.toDual i),
      IsSchemeTheoreticImage
        ((approximation.baseChangeCone D c).π.app j) (xCone.π.app j) (toImage.app j))
    (isLimit : IsLimit xCone),
    FiniteTypeApproximationLimitSystem D c i Xsys xCone toS)

#check (AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximationLimitSystem.toBase :
  ∀ {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {c : Cone D} {i : I}
    {Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S} {xCone : Cone Xsys}
    {toS : xCone.pt ⟶ c.pt}
    (sys : FiniteTypeApproximationLimitSystem D c i Xsys xCone toS),
    Xsys ⟶ tailBaseDiagram D i)

end FiniteTypeApproximationLimitSystem

namespace InverseSystemMorphismOverBase

end InverseSystemMorphismOverBase

end AlgebraicGeometry.AlgebraicSpace
