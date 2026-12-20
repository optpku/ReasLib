/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.Resolution.Basic

@[expose] public section

/-!
# Fine-grained computation API for resolution Ext equivalences

The bundled `extAddEquiv` declarations are deliberately decomposed here into four canonical
transports: the derived shift comparison, the resolution quasi-isomorphism, the
homotopy-to-derived comparison, and the homotopy shift comparison.  Downstream code can use one
stage without unfolding the complete computation equivalence.
-/

open CategoryTheory ComplexShape DerivedCategory HomotopyCategory
open scoped DerivedExt

noncomputable section

universe w v u

namespace CochainComplex

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

local notation "KQ" => HomotopyCategory.quotient 𝒜 (up ℤ)

namespace IsKInjective

/-- The additive homotopy-to-derived equivalence for a K-injective target.  This is the
resolution-independent owner; the injective-resolution specialization below uses its inverse. -/
@[stacks 070I]
noncomputable def homAddEquiv
    (M : HomotopyCategory 𝒜 (up ℤ)) (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    (M ⟶ (KQ).obj I) ≃+
      (DerivedCategory.Qh.obj M ⟶ DerivedCategory.Qh.obj ((KQ).obj I)) :=
  AddEquiv.ofBijective
    (DerivedCategory.Qh.mapAddHom :
      (M ⟶ (KQ).obj I) →+ (DerivedCategory.Qh.obj M ⟶ DerivedCategory.Qh.obj ((KQ).obj I)))
    (CochainComplex.IsKInjective.Qh_map_bijective M I)

end IsKInjective

namespace IsKProjective

/-- The additive homotopy-to-derived equivalence for a K-projective source. -/
@[stacks 064B]
noncomputable def homAddEquiv
    (P : CochainComplex 𝒜 ℤ) (K : HomotopyCategory 𝒜 (up ℤ)) [P.IsKProjective] :
    ((KQ).obj P ⟶ K) ≃+
      (DerivedCategory.Qh.obj ((KQ).obj P) ⟶ DerivedCategory.Qh.obj K) :=
  AddEquiv.ofBijective
    (DerivedCategory.Qh.mapAddHom :
      ((KQ).obj P ⟶ K) →+ (DerivedCategory.Qh.obj ((KQ).obj P) ⟶ DerivedCategory.Qh.obj K))
    (CochainComplex.IsKProjective.Qh_map_bijective P K)

end IsKProjective

namespace Resolution

end Resolution

namespace InjectiveResolution

variable {Y : CochainComplex 𝒜 ℤ}

end InjectiveResolution

namespace ProjectiveResolution

variable {X : CochainComplex 𝒜 ℤ}

/-- The additive homotopy-to-derived comparison equivalence for a shifted projective resolution. -/
@[stacks 06XR]
noncomputable def homotopyAddEquiv (P : ProjectiveResolution X) (Y : CochainComplex 𝒜 ℤ)
    (i : ℤ) :
    (Q.obj P ⟶ Q.obj (Y⟦i⟧)) ≃+ ((KQ).obj P ⟶ (KQ).obj (Y⟦i⟧)) :=
  by
    let comparison := (DerivedCategory.quotientCompQhIso 𝒜).symm
    let transport : (Q.obj P ⟶ Q.obj (Y⟦i⟧)) ≃+
        (DerivedCategory.Qh.obj ((KQ).obj P) ⟶ DerivedCategory.Qh.obj ((KQ).obj (Y⟦i⟧))) :=
      { toEquiv := Iso.homCongr (comparison.app (P : CochainComplex 𝒜 ℤ))
          (comparison.app (Y⟦i⟧))
        map_add' := by
          intro f g
          simp only [Iso.homCongr, Preadditive.comp_add, Preadditive.add_comp] }
    exact transport.trans
      (IsKProjective.homAddEquiv (P : CochainComplex 𝒜 ℤ) ((KQ).obj (Y⟦i⟧))).symm

end ProjectiveResolution

end

end CochainComplex
