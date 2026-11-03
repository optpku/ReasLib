/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Locality
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/- Lemma 29.36.2 (1): affine-open criterion for étaleness. -/
@[stacks 02GJ] #check
  (AlgebraicGeometry.etale_iff :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    Etale f ↔
      ∀ ⦃V : S.Opens⦄, IsAffineOpen V →
        ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ e : U ≤ f ⁻¹ᵁ V,
          RingHom.Etale ((f.appLE V U e).hom))

/- Open-cover criterion for étaleness. -/

/- Affine-open-cover criterion for étaleness. -/

/- Restriction to compatible open subschemes preserves étaleness. -/
variable [Etale f]
variable {U : X.Opens} {V : S.Opens} (e : U ≤ f ⁻¹ᵁ V)

#check (inferInstance : Etale (f.resLE V U e))

end

end Scheme.Hom

end AlgebraicGeometry
