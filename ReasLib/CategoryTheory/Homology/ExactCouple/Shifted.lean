/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Shifted
public import ReasLib.CategoryTheory.Homology.ShortComplex.Cycles
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifted Exact Couples

This module develops exact couples for a pair of shift autoequivalences. It constructs the
derived couple explicitly and packages its iterates as a spectral sequence with page-dependent
shift.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section Definition

variable [HasZeroMorphisms C]

/-- 0AMJ (Remark 12.21.5, Variant): for shift autoequivalences `S` and `T`, a shifted exact couple
is the exact complex `T E ⟶ T A ⟶ A ⟶ S E ⟶ S A`, recorded by its two objects and three
generating maps. The adjoint form `α : A ⟶ T⁻¹ A` is recovered from `tAlpha : T A ⟶ A`. -/
@[stacks 0AMJ]
structure ShiftedExactCouple (S T : C ≌ C) where
  /-- The outer object. -/
  A : C
  /-- The page object. -/
  E : C
  /-- The translated outer map `T A ⟶ A`. -/
  tAlpha : T.functor.obj A ⟶ A
  /-- The map from the page object to the outer object. -/
  f : E ⟶ A
  /-- The connecting map from the outer object to the shifted page object. -/
  g : A ⟶ S.functor.obj E
  /-- The composite `T f ≫ tAlpha` vanishes. -/
  Tf_comp_tAlpha : T.functor.map f ≫ tAlpha = 0
  /-- The composite `tAlpha ≫ g` vanishes. -/
  tAlpha_comp_g : tAlpha ≫ g = 0
  /-- The composite `g ≫ S f` vanishes. -/
  g_comp_Sf : g ≫ S.functor.map f = 0
  /-- Exactness at `T A`. -/
  exact_Tf_tAlpha :
    (ShortComplex.mk (T.functor.map f) tAlpha Tf_comp_tAlpha).Exact
  /-- Exactness at `A`. -/
  exact_tAlpha_g :
    (ShortComplex.mk tAlpha g tAlpha_comp_g).Exact
  /-- Exactness at `S E`. -/
  exact_g_Sf :
    (ShortComplex.mk g (S.functor.map f) g_comp_Sf).Exact

end Definition

section Basic

variable [HasZeroMorphisms C]

namespace ShiftedExactCouple

variable {S T : C ≌ C} (X : ShiftedExactCouple S T)

/-- The page-one differential `E ⟶ S E`. -/
@[stacks 0AMJ "shifted exact-couple page differential"]
abbrev d : X.E ⟶ S.functor.obj X.E :=
  X.f ≫ X.g

/-- The adjoint form `A ⟶ T⁻¹ A` of the translated outer map. -/
@[stacks 0AMJ "shifted exact-couple adjoint outer map"]
abbrev α : X.A ⟶ T.inverse.obj X.A :=
  (T.toAdjunction.homEquiv X.A X.A) X.tAlpha

/-- The explicit page differential object associated to a supplied square-zero witness. -/
@[stacks 0AMJ "page differential object with square-zero witness"]
abbrev pageOf (X : ShiftedExactCouple S T) (dSquared : X.d ≫ S.functor.map X.d = 0) :
    ShiftedDifferentialObject S.functor where
  obj := X.E
  d := X.d
  d_squared := dSquared

/-- The explicit page short complex associated to a supplied zero-composite witness for the
translated previous differential and the page differential. -/
@[stacks 0AMJ "page short complex with zero-composite witness"]
noncomputable abbrev pageShortComplexOf (X : ShiftedExactCouple S T)
    (previousCompD : ShiftedDifferentialObject.Differential.previous S.functor X.d ≫ X.d = 0) :
    ShortComplex C :=
  ShiftedDifferentialObject.Differential.shortComplexOfZero S.functor X.d previousCompD

/-- A morphism between shifted exact couples with fixed source and target shifts. -/
@[ext, stacks 0AMJ "shifted exact-couple morphism"]
structure Hom (X Y : ShiftedExactCouple S T) where
  /-- The component on the outer objects. -/
  a : X.A ⟶ Y.A
  /-- The component on the page objects. -/
  e : X.E ⟶ Y.E
  /-- Compatibility with the translated outer maps. -/
  comm_tAlpha : T.functor.map a ≫ Y.tAlpha = X.tAlpha ≫ a
  /-- Compatibility with the maps from the page objects. -/
  comm_f : X.f ≫ a = e ≫ Y.f
  /-- Compatibility with the maps to the shifted page objects. -/
  comm_g : X.g ≫ S.functor.map e = a ≫ Y.g

namespace Hom

end Hom

namespace PageMap

end PageMap

namespace PageFunctor

end PageFunctor

end ShiftedExactCouple

end Basic

section Derived

variable [Abelian C]

namespace ShiftedExactCouple

variable {S T : C ≌ C} (X : ShiftedExactCouple S T)

/-! ## Derived-couple data -/

namespace Derived

/-- The outer object of a derived shifted exact couple. -/
@[stacks 0AMJ "derived outer object"]
abbrev outer : C :=
  image X.tAlpha

/-- The translated outer map `T A' ⟶ A'` on the image of `tAlpha`. -/
@[stacks 0AMJ "derived translated outer map"]
noncomputable def tAlpha : T.functor.obj (outer X) ⟶ outer X :=
  (PreservesImage.iso T.functor X.tAlpha).inv ≫
    image.map (Arrow.homMk' _ _)

/-- Concrete data needed to construct the maps of one derived shifted exact couple.

The fields that are maps or objects are supplied explicitly.  `Laws` records the source-level
comparison and exactness statements separately, so no concrete map is constructed from an
unproved universal-property side condition. -/
@[stacks 0AMJ "derived shifted exact-couple data"]
structure Data (X : ShiftedExactCouple S T) where
  /-- A square-zero witness retained by the page differential object. -/
  dSquared : X.d ≫ S.functor.map X.d = 0
  /-- The translated previous differential composes with the page differential to zero. -/
  previousCompD :
    ShiftedDifferentialObject.Differential.previous S.functor X.d ≫ X.d = 0
  /-- The map from page cycles to the derived outer object. -/
  fCycles : (X.pageShortComplexOf previousCompD).cycles ⟶ outer X
  /-- The cycle map vanishes on page boundaries. -/
  fCycles_zero : (X.pageShortComplexOf previousCompD).toCycles ≫ fCycles = 0
  /-- The source-level representative of the derived connecting map. -/
  gFromOuter : T.functor.obj X.A ⟶
    (S.trans T).functor.obj (X.pageShortComplexOf previousCompD).homology
  /-- The source representative vanishes after the translated map `f`. -/
  map_f_gFromOuter_zero : T.functor.map X.f ≫ gFromOuter = 0

namespace Data

variable {S T : C ≌ C} {X : ShiftedExactCouple S T}

/-- The page differential object retained by a package of derived-couple data. -/
@[stacks 0AMJ "derived shifted page differential object"]
abbrev page (D : Data X) : ShiftedDifferentialObject S.functor :=
  X.pageOf D.dSquared

/-- The explicitly retained page short complex. -/
@[stacks 0AMJ "derived shifted page short complex"]
noncomputable abbrev shortComplex (D : Data X) : ShortComplex C :=
  X.pageShortComplexOf D.previousCompD

/-- The homology object used as the page object of the derived shifted exact couple. -/
@[stacks 0AMJ "derived shifted page object"]
noncomputable abbrev homology (D : Data X) : C :=
  D.shortComplex.homology

/-- The mapped short complex whose homology receives the source-level connecting representative. -/
noncomputable abbrev mappedShortComplex (D : Data X) : ShortComplex C :=
  (S.trans T).functor.mapShortComplex.obj D.shortComplex

end Data

variable {S T : C ≌ C} {X : ShiftedExactCouple S T}

/-- The map from the retained page homology to the derived outer object. -/
@[stacks 0AMJ "derived shifted f map"]
noncomputable def f (D : Data X) : D.homology ⟶ outer X :=
  D.shortComplex.descHomology D.fCycles D.fCycles_zero

/-- The map from the derived outer object to the shifted retained page homology. -/
@[stacks 0AMJ "derived shifted g map"]
noncomputable def g (D : Data X) :
    outer X ⟶ (S.trans T).functor.obj D.homology :=
  X.exact_Tf_tAlpha.isColimitImage.desc
    (CokernelCofork.ofπ D.gFromOuter D.map_f_gFromOuter_zero)

/-- Proposition-valued laws certifying that `Data` has the standard derived shifted-exact-couple
meaning for the input exact couple. -/
@[stacks 0AMJ "derived shifted exact-couple laws"]
structure Laws (D : Data X) : Prop where
  /-- The cycle representative for the derived `f` agrees with the original `f` after inclusion
  into `A`. -/
  fCycles_comp_ι : D.fCycles ≫ image.ι X.tAlpha = D.shortComplex.iCycles ≫ X.f
  /-- The translated map `T g` is a cycle in the mapped page short complex. -/
  map_g_cycles : T.functor.map X.g ≫ D.mappedShortComplex.g = 0
  /-- The selected source representative is the homology class of `T g`. -/
  gFromOuter_eq_lift : D.gFromOuter =
    D.mappedShortComplex.liftToHomology (T.functor.map X.g) map_g_cycles ≫
      (D.shortComplex.mapHomologyIso (S.trans T).functor).hom
  /-- The derived maps satisfy the first zero-composite relation. -/
  map_f_comp_tAlpha : T.functor.map (f D) ≫ tAlpha X = 0
  /-- The derived maps satisfy the second zero-composite relation. -/
  tAlpha_comp_g : tAlpha X ≫ g D = 0
  /-- The derived maps satisfy the third zero-composite relation. -/
  g_comp_map_f : g D ≫ (S.trans T).functor.map (f D) = 0
  /-- Exactness at the translated derived outer object. -/
  exact_map_f_tAlpha :
    (ShortComplex.mk (T.functor.map (f D)) (tAlpha X) map_f_comp_tAlpha).Exact
  /-- Exactness at the derived outer object. -/
  exact_tAlpha_g :
    (ShortComplex.mk (tAlpha X) (g D) tAlpha_comp_g).Exact
  /-- Exactness at the shifted derived page object. -/
  exact_g_map_f :
    (ShortComplex.mk (g D) ((S.trans T).functor.map (f D)) g_comp_map_f).Exact

/-- Assemble a derived shifted exact couple from explicit data and its certified laws. -/
@[stacks 0AMJ]
noncomputable def ofData (D : Data X) (hD : Laws D) :
    ShiftedExactCouple (S.trans T) T where
  A := outer X
  E := D.homology
  tAlpha := tAlpha X
  f := f D
  g := g D
  Tf_comp_tAlpha := hD.map_f_comp_tAlpha
  tAlpha_comp_g := hD.tAlpha_comp_g
  g_comp_Sf := hD.g_comp_map_f
  exact_Tf_tAlpha := hD.exact_map_f_tAlpha
  exact_tAlpha_g := hD.exact_tAlpha_g
  exact_g_Sf := hD.exact_g_map_f

/-- A coherent source of derived shifted-couple data for every first shift with fixed second
shift `T`. -/
@[stacks 0AMJ "iterable derived shifted exact-couple construction"]
structure Construction (T : C ≌ C) where
  /-- Concrete data for one derivation step. -/
  data : {S : C ≌ C} → (X : ShiftedExactCouple S T) → Data X
  /-- Proposition-valued certification of the data for one derivation step. -/
  laws : {S : C ≌ C} → (X : ShiftedExactCouple S T) → Laws (data X)

namespace Construction

/-- Derive a shifted exact couple using the data selected by a coherent construction. -/
@[stacks 0AMJ "derived shifted exact couple"]
noncomputable def derived (K : Construction T) (X : ShiftedExactCouple S T) :
    ShiftedExactCouple (S.trans T) T :=
  ofData (K.data X) (K.laws X)

/-- Iterate a coherent derived shifted-exact-couple construction. -/
@[stacks 0AMJ "iterated derived shifted couple"]
noncomputable def iterate (K : Construction T) (X : ShiftedExactCouple S T) :
    (n : ℕ) → ShiftedExactCouple (ShiftedSpectralSequence.pageShift S T ⟨n + 1, Nat.succ_pos _⟩) T
  | 0 => X
  | n + 1 => K.derived (K.iterate X n)

namespace Iteration

end Iteration

/-- The shifted spectral sequence associated to a coherently iterable derived shifted-exact-couple
construction. -/
@[stacks 0AMJ "associated shifted spectral sequence"]
noncomputable def associatedSpectralSequence
    (K : Construction T) (X : ShiftedExactCouple S T) :
    ShiftedSpectralSequence (ShiftedSpectralSequence.pageShift S T) :=
  { page := fun
      | ⟨n + 1, _⟩ => (K.data (K.iterate X n)).page
    iso := fun
      | ⟨n + 1, _⟩ => Iso.refl (K.iterate X (n + 1)).E }

end Construction

namespace Page

end Page

end Derived

end ShiftedExactCouple

end Derived

end CategoryTheory
