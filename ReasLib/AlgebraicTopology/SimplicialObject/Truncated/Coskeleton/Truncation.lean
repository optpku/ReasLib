/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Between.Restriction
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Coskeletal
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018A

# Coskeletons between truncation levels

For `n ≤ m`, further truncation from `m` to `n` has right adjoint
`Truncated.cosk n ⋙ truncation m`. The construction is compared with the generic right Kan
extension along `Δ≤n ⥤ Δ≤m`, and the comparison data is exposed independently of the adjunction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace trunc

namespace cosk

/-- The right Kan extension functor from `n`-truncated to `m`-truncated simplicial objects, for
`n ≤ m`. This is the canonical extension functor for the truncation tower. -/
@[stacks 018A "right Kan extension between truncation levels"]
noncomputable abbrev functor (n m : ℕ) (h : n ≤ m)
    [SimplicialObject.Truncated.Between.HasCoskeletons C n m h] :
    SimplicialObject.Truncated C n ⥤ SimplicialObject.Truncated C m :=
  (SimplexCategory.Truncated.incl n m h).op.ran

/-- The universal adjunction for right Kan extension along a truncation inclusion. -/
@[stacks 018A "truncation-level right Kan extension adjunction"]
noncomputable abbrev adj (n m : ℕ) (h : n ≤ m)
    [SimplicialObject.Truncated.Between.HasCoskeletons C n m h] :
    Truncated.trunc C m n h ⊣ functor n m h :=
  (SimplexCategory.Truncated.incl n m h).op.ranAdjunction C

/-- The Hom-equivalence induced by the right Kan extension adjunction between truncation levels. -/
@[stacks 018A "truncation-level right Kan extension Hom equivalence"]
noncomputable def homEquiv (n m : ℕ) (h : n ≤ m)
    [SimplicialObject.Truncated.Between.HasCoskeletons C n m h]
    (U : SimplicialObject.Truncated C n) (V : SimplicialObject.Truncated C m) :
    ((Truncated.trunc C m n h).obj V ⟶ U) ≃ (V ⟶ (functor n m h).obj U) :=
  (adj n m h).homEquiv V U

/-- Composing right Kan extension from level `n` to level `m` with the `m`-coskeleton gives the
`n`-coskeleton. -/
@[stacks 018B "composition of truncated right Kan extension and coskeleton"]
noncomputable def ranCompIso (n m : ℕ) (h : n ≤ m)
    [SimplicialObject.Truncated.HasCoskeletons C n]
    [SimplicialObject.Truncated.HasCoskeletons C m]
    [SimplicialObject.Truncated.Between.HasCoskeletons C n m h] :
    (functor (C := C) n m h ⋙
      Truncated.cosk (C := C) m) ≅
    Truncated.cosk (C := C) n :=
  Adjunction.rightAdjointUniq
    (((coskAdj (C := C) m).comp (adj (C := C) n m h)).ofNatIsoLeft
        (truncationCompTrunc (C := C) h))
    (coskAdj (C := C) n)

end cosk

end trunc

namespace coskeleton

namespace ofLE

/-- The universal map from a chosen `n`-coskeleton to the chosen coskeleton of its
`m`-truncation. This objectwise construction requires chosen coskeletons only for the two
truncated objects that occur in the statement. -/
@[stacks 018B "objectwise higher-coskeleton comparison"]
noncomputable def hom {n m : ℕ} (U : SimplicialObject.Truncated C n)
    [U.HasCoskeleton]
    [((truncation m).obj U.coskeleton).HasCoskeleton] :
    U.coskeleton ⟶ ((truncation m).obj U.coskeleton).coskeleton :=
  CategoryTheory.SimplicialObject.Truncated.coskeleton.lift
    ((truncation m).obj U.coskeleton) U.coskeleton (𝟙 _)

/-- The explicit inverse obtained by restricting the higher coskeleton counit to level `n` and
lifting along the chosen `n`-coskeleton. -/
@[stacks 018B "explicit inverse of the objectwise higher-coskeleton comparison"]
noncomputable def inv {n m : ℕ} (U : SimplicialObject.Truncated C n)
    [U.HasPointwiseCoskeleton] (h : n ≤ m)
    [((truncation m).obj U.coskeleton).HasCoskeleton] :
    ((truncation m).obj U.coskeleton).coskeleton ⟶ U.coskeleton :=
  CategoryTheory.SimplicialObject.Truncated.coskeleton.lift U
    ((truncation m).obj U.coskeleton).coskeleton
    (((SimplexCategory.Truncated.incl n m h).op.whiskerLeft
      (CategoryTheory.SimplicialObject.Truncated.coskeleton.counit
        ((truncation m).obj U.coskeleton))) ≫
      Between.coskeleton.restriction.counit U m h)

end ofLE

end coskeleton

namespace cosk

namespace ofLE

/-- The canonical inverse to the higher-coskeleton unit on an `n`-coskeleton. -/
@[stacks 018B "inverse to the higher-coskeleton unit"]
noncomputable def inv (n m : ℕ) (h : n ≤ m)
    [SimplicialObject.Truncated.HasPointwiseCoskeletons C n]
    [SimplicialObject.Truncated.HasCoskeletons C m]
    (U : SimplicialObject.Truncated C n) :
    (Truncated.cosk m).obj ((truncation m).obj ((Truncated.cosk n).obj U)) ⟶
      (Truncated.cosk n).obj U :=
  coskeleton.ofLE.inv U h

end ofLE

end cosk

namespace trunc

namespace cosk

namespace ranIso

end ranIso

end cosk

end trunc

end CategoryTheory.SimplicialObject.Truncated
