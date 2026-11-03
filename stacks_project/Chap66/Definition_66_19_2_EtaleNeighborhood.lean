/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood

/-! # Étale neighborhoods of geometric points and their morphisms -/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

#check (etaleLiftFunctor : ∀ (xbar : GeometricPoint X),
    spacesEtaleSite X ⥤ Type (u + 1))

#check (EtaleNeighborhood : (xbar : GeometricPoint X) → Type (u + 1))

namespace EtaleNeighborhood

variable {xbar : GeometricPoint X}

#check (toSpacesEtale : ∀ (U : EtaleNeighborhood xbar),
    spacesEtaleSite X)

#check (space : ∀ (U : EtaleNeighborhood xbar),
    AlgebraicSpace S)

#check (hom : ∀ (U : EtaleNeighborhood xbar),
    U.space ⟶ X)

#check (lift : ∀ (U : EtaleNeighborhood xbar),
    ofOver xbar.overObj ⟶ U.space)

#check (geometricPoint : ∀ (U : EtaleNeighborhood xbar),
    GeometricPoint U.space)

#check (of : ∀ (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom),
    EtaleNeighborhood xbar)

#check (Hom : (V U : EtaleNeighborhood xbar) → Type (u + 1))

namespace Hom

#check (toSpacesEtaleHom : ∀ {V U : EtaleNeighborhood xbar} (f : Hom V U),
    V.toSpacesEtale ⟶ U.toSpacesEtale)

#check (spaceHom : ∀ {V U : EtaleNeighborhood xbar} (f : Hom V U),
    V.space ⟶ U.space)

#check (of : ∀ {V U : EtaleNeighborhood xbar} (f : V.toSpacesEtale ⟶ U.toSpacesEtale)
    (hf : V.lift ≫ f.left = U.lift),
    Hom V U)

end Hom

end EtaleNeighborhood

end GeometricPoint

end AlgebraicGeometry.AlgebraicSpace
