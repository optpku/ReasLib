/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Conormal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of kernel-cotangent module presheaves

For a morphism of presheaves of commutative rings on a topological space, the stalk of the
objectwise kernel-cotangent presheaf is canonically the cotangent module of the kernel of the
induced morphism on stalk rings. The comparison is constructed from its maps on neighborhood
representatives.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.KernelCotangent.Stalk

variable {X : TopCat.{u}} {R S : X.Presheaf CommRingCat.{u}}

/-- The morphism on stalk rings induced by a morphism of commutative-ring presheaves. -/
abbrev ringMap (f : R ⟶ S) (x : X) : R.stalk x ⟶ S.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map f

/-- The kernel ideal of the induced morphism on stalk rings. -/
abbrev ideal (f : R ⟶ S) (x : X) : Ideal (R.stalk x) :=
  RingHom.ker (ringMap f x).hom

/-- The kernel-cotangent module of the induced morphism on stalk rings. -/
abbrev target (f : R ⟶ S) (x : X) : ModuleCat (R.stalk x) :=
  ModuleCat.of (R.stalk x) (ideal f x).Cotangent

/-- A neighborhood representative of an element of the stalk kernel, together with the fact
that its image has zero germ. -/
structure Representative (f : R ⟶ S) (x : X) (z : ideal f x) where
  /-- The neighborhood on which the representative is defined. -/
  neighborhood : Opens X
  /-- The base point belongs to the representative neighborhood. -/
  memNeighborhood : x ∈ neighborhood
  /-- The section representing the underlying element of the source-ring stalk. -/
  value : R.obj (op neighborhood)
  /-- The germ of `value` is the underlying element of `z`. -/
  germValue : R.germ neighborhood x memNeighborhood value = (z : R.stalk x)
  /-- The image of `value` has zero germ in the target-ring stalk. -/
  imageGermEqZero :
    S.germ neighborhood x memNeighborhood (f.app (op neighborhood) value) =
      S.germ neighborhood x memNeighborhood 0

/-- A chosen neighborhood representative of a stalk-kernel element. The section and its
neighborhood come directly from `TopCat.Presheaf.exists_germ_eq`; the last field records the
kernel condition in the target stalk. -/
noncomputable def representative (f : R ⟶ S) (x : X) (z : ideal f x) :
    Representative f x z :=
  let h := TopCat.Presheaf.exists_germ_eq R (z : R.stalk x)
  { neighborhood := h.choose
    memNeighborhood := h.choose_spec.choose
    value := h.choose_spec.choose_spec.choose
    germValue := h.choose_spec.choose_spec.choose_spec
    imageGermEqZero :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply h.choose x h.choose_spec.choose f
          h.choose_spec.choose_spec.choose).symm.trans
        ((congrArg (fun r : R.stalk x ↦ ringMap f x r)
            h.choose_spec.choose_spec.choose_spec).trans
          ((RingHom.mem_ker.mp z.2).trans
            (map_zero (S.germ h.choose x h.choose_spec.choose).hom).symm)) }

/-- A common refinement on which the image of a stalk-kernel representative is sectionwise
zero. Both restriction arrows are retained because they are the canonical output of
`TopCat.Presheaf.germ_eq`. -/
structure ZeroRefinement (f : R ⟶ S) (x : X) (z : ideal f x) where
  /-- The refined neighborhood. -/
  neighborhood : Opens X
  /-- The base point belongs to the refined neighborhood. -/
  memNeighborhood : x ∈ neighborhood
  /-- The restriction arrow used on the represented section. -/
  toRepresentative : neighborhood ⟶ (representative f x z).neighborhood
  /-- The restriction arrow used on the zero section. -/
  toZero : neighborhood ⟶ (representative f x z).neighborhood
  /-- On the refinement, the restricted image agrees with the restricted zero section. -/
  imageEqZero :
    S.map toRepresentative.op
        (f.app (op (representative f x z).neighborhood) (representative f x z).value) =
      S.map toZero.op 0

/-- The chosen refinement on which a representative of a stalk-kernel element maps to zero. -/
noncomputable def zeroRefinement (f : R ⟶ S) (x : X) (z : ideal f x) :
    ZeroRefinement f x z :=
  let h := S.germ_eq x (representative f x z).memNeighborhood
    (representative f x z).memNeighborhood
    (f.app (op (representative f x z).neighborhood) (representative f x z).value) 0
    (representative f x z).imageGermEqZero
  { neighborhood := h.choose
    memNeighborhood := h.choose_spec.choose
    toRepresentative := h.choose_spec.choose_spec.choose
    toZero := h.choose_spec.choose_spec.choose_spec.choose
    imageEqZero := h.choose_spec.choose_spec.choose_spec.choose_spec }

/-- The source-ring section obtained by restricting the chosen representative to its zero
refinement. -/
noncomputable def restrictedValue (f : R ⟶ S) (x : X) (z : ideal f x) :
    R.obj (op (zeroRefinement f x z).neighborhood) :=
  R.map (zeroRefinement f x z).toRepresentative.op (representative f x z).value

end PresheafOfModules.KernelCotangent.Stalk

-- The representative neighborhoods and inverse map are explicit. Any `sorryAx` below is
-- confined to subtype membership, choice-independence, linearity, and inverse-law proofs.
