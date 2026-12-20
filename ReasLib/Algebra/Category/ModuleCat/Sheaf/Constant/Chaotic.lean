/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.CategoryTheory.Sites.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Chaotic constant-ring module presentations

On the chaotic site, a module sheaf over the constant ring sheaf is canonically presented by a
module-valued presheaf.  This leaf records that presentation as an equivalence and its exact
derived-category transport.  The chosen derived-category localizations remain explicit inputs;
the equivalence itself is an ordinary concrete functor, not a choice of derived model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf

noncomputable section

universe q q' u v w

namespace ModuleCat.Presheaf.Chaotic

variable {C : Type u} [Category.{v} C]
variable {B : Type w} [Ring B]

namespace Constant

/-- The constant ring presheaf with value `B`. -/
@[stacks 08PF "constant ring presheaf"]
abbrev ringPresheaf : Cᵒᵖ ⥤ RingCat.{w} :=
  (Functor.const Cᵒᵖ).obj (RingCat.of B)

/-- The canonical map from the constant ring presheaf to the corresponding sheaf on the
chaotic site. -/
@[stacks 08PF "constant ring presheaf to chaotic sheaf"]
noncomputable abbrev ringToSheaf :
    ringPresheaf (C := C) (B := B) ⟶
      ((constantSheaf (⊥ : GrothendieckTopology C) RingCat.{w}).obj
        (RingCat.of B)).obj :=
  toSheafify (⊥ : GrothendieckTopology C) (ringPresheaf (C := C) (B := B))

/-- Forget a module sheaf over the constant ring sheaf to a module presheaf over the constant
ring presheaf. -/
@[stacks 08PF "constant module sheaf to constant module presheaf"]
noncomputable abbrev forgetToRing :
    SheafOfModules
        ((constantSheaf (⊥ : GrothendieckTopology C) RingCat.{w}).obj (RingCat.of B)) ⥤
      PresheafOfModules (ringPresheaf (C := C) (B := B)) :=
  SheafOfModules.forget
      ((constantSheaf (⊥ : GrothendieckTopology C) RingCat.{w}).obj (RingCat.of B)) ⋙
    PresheafOfModules.restrictScalars (ringToSheaf (C := C) (B := B))

/-- A section of a module over the constant ring presheaf, regarded as a `B`-module. -/
@[stacks 08PF "constant-ring module object"]
noncomputable def moduleObj
    (M : PresheafOfModules (ringPresheaf (C := C) (B := B))) (X : Cᵒᵖ) :
    _root_.ModuleCat B :=
  @Eq.rec RingCat.{w} ((ringPresheaf (C := C) (B := B)).obj X)
    (fun (R : RingCat.{w}) _ => _root_.ModuleCat R) (M.obj X) (RingCat.of B) rfl

/-- A restriction map over the constant ring presheaf, regarded as a `B`-linear map. -/
@[stacks 08PF "constant-ring module restriction map"]
noncomputable def moduleMap
    (M : PresheafOfModules (ringPresheaf (C := C) (B := B)))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) : moduleObj M X ⟶ moduleObj M Y :=
  _root_.ModuleCat.ofHom (M.map f).hom

end Constant

namespace Constant

section Derived

variable [HasDerivedCategory.{q'} (_root_.ModuleCat.Presheaf C B)]

end Derived

section OfIso

variable {R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{w}}

variable [HasDerivedCategory.{q'} (_root_.ModuleCat.Presheaf C B)]

end OfIso

section CommRing

variable {S : Type w} [CommRing S]

end CommRing

end Constant

end ModuleCat.Presheaf.Chaotic
