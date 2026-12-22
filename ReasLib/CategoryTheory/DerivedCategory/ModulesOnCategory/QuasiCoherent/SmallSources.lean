/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Complex.Cardinal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Closure
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.Bounded
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.SmallSet
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cardinal-bounded sources for quasi-coherent derived modules

This file specializes the cardinal-bounded Brown criterion to the canonical quasi-coherent
subcategory of derived modules on a category with the chaotic topology.
-/

@[expose] public section

noncomputable section

-- Local instance justification (defeq pin): the cardinal function uses the actual
-- ring-sheaf presentation of the existing standard derived localization.

open CategoryTheory Limits Opposite
open SheafOfModules.RingedSite

universe u v w

namespace CategoryTheory.ModulesOnCategory.Chaotic

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

/-- The explicit cardinal of Lemma 21.43.8 (0GYZ): `ℵ₀ + |Arrows(C)| + |∐_U 𝒪(U)|`.

It dominates the three cardinals listed in the source proof: the sizes
`|∐_V j_{U!}𝒪_U(V)|`, the cardinals `max(|𝒪(V)|, |𝒪(U)|, ℵ₀)` of More on Algebra,
`lemma-enlarge`, for all `U ⟶ V`, and the cardinal
`max(ℵ₀, |𝒪(U)|, |Arrows(C)|)` of the subcomplex-generation lemma used by
`lemma-qis-small`. -/
@[stacks 0GYZ "explicit cardinal"]
def sizeBound : Cardinal.{max (max u v) w} :=
  Cardinal.aleph0 + Cardinal.lift.{max (max u v) w} (Cardinal.mk (Σ U V : C, U ⟶ V)) +
    Cardinal.lift.{max (max u v) w} (Cardinal.mk (Σ U : C, 𝒪.obj.obj (op U)))

/-- Raw data of a cochain complex of `𝒪`-modules on the chaotic site whose sections in degree
`i` over `U` form a subset `carrier i U` of a fixed type `X`.  Every field is either data of
the complex (sections, module structures, restrictions, differentials) or one of its laws.
Since `X` and `C` are small, so is the type of all such data; this is how the representatives
of cardinal-bounded objects form a set. -/
structure SectionComplexData (X : Type (max (max u v) w)) where
  /-- The sections in degree `i` over `U`, as a subset of `X`. -/
  carrier : ℤ → C → Set X
  /-- The additive group structure on the sections. -/
  addCommGroup (i : ℤ) (U : C) : AddCommGroup (carrier i U)
  /-- The `𝒪(U)`-module structure on the sections over `U`. -/
  module (i : ℤ) (U : C) :
    letI := addCommGroup i U
    Module ((CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪).obj.obj (op U)) (carrier i U)
  /-- Restriction of sections along `f : U ⟶ V`. -/
  restrict (i : ℤ) {U V : C} (f : U ⟶ V) :
    letI := addCommGroup i V
    letI := addCommGroup i U
    carrier i V →+ carrier i U
  restrict_id (i : ℤ) (U : C) (x : carrier i U) : restrict i (𝟙 U) x = x
  restrict_comp (i : ℤ) {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (x : carrier i W) :
    restrict i (f ≫ g) x = restrict i f (restrict i g x)
  restrict_smul (i : ℤ) {U V : C} (f : U ⟶ V)
      (r : (CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪).obj.obj (op V)) (x : carrier i V) :
    letI := addCommGroup i V
    letI := addCommGroup i U
    letI := module i V
    letI := module i U
    restrict i f (r • x) = (CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪).obj.map f.op r •
      restrict i f x
  /-- The differential in degree `i` over `U`. -/
  diff (i : ℤ) (U : C) :
    letI := addCommGroup i U
    letI := addCommGroup (i + 1) U
    carrier i U →+ carrier (i + 1) U
  diff_smul (i : ℤ) (U : C)
      (r : (CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪).obj.obj (op U)) (x : carrier i U) :
    letI := addCommGroup i U
    letI := addCommGroup (i + 1) U
    letI := module i U
    letI := module (i + 1) U
    diff i U (r • x) = r • diff i U x
  diff_restrict (i : ℤ) {U V : C} (f : U ⟶ V) (x : carrier i V) :
    diff i U (restrict i f x) = restrict (i + 1) f (diff i V x)
  diff_diff (i : ℤ) (U : C) (x : carrier i U) :
    letI := addCommGroup (i + 1 + 1) U
    diff (i + 1) U (diff i U x) = 0

namespace SectionComplexData

variable {𝒪} {X : Type (max (max u v) w)} (d : SectionComplexData 𝒪 X)

/-- The abelian presheaf of degree-`i` sections. -/
def presheaf (i : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{max (max u v) w} where
  obj U := @AddCommGrpCat.of (d.carrier i U.unop) (d.addCommGroup i U.unop)
  map {U V} f := by
    letI := d.addCommGroup i U.unop
    letI := d.addCommGroup i V.unop
    exact AddCommGrpCat.ofHom (d.restrict i f.unop)
  map_id U := AddCommGrpCat.ext (fun x ↦ d.restrict_id i U.unop x)
  map_comp f g := AddCommGrpCat.ext (fun x ↦ d.restrict_comp i g.unop f.unop x)

instance (i : ℤ) (U : Cᵒᵖ) :
    Module ((CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪).obj.obj U) ((d.presheaf i).obj U) :=
  d.module i U.unop

/-- The degree-`i` term, a sheaf of `𝒪`-modules (every presheaf is a sheaf for the chaotic
topology). -/
def term (i : ℤ) : SheafOfModules.{max (max u v) w} (CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪) where
  val := PresheafOfModules.ofPresheaf (d.presheaf i)
    (fun _ _ f r x ↦ d.restrict_smul i f.unop r x)
  isSheaf := Presheaf.isSheaf_bot _

/-- The degree-`i` differential of the complex. -/
def termDiff (i : ℤ) : d.term i ⟶ d.term (i + 1) where
  val := by
    let φ : d.presheaf i ⟶ d.presheaf (i + 1) :=
      { app U := by
          letI := d.addCommGroup i U.unop
          letI := d.addCommGroup (i + 1) U.unop
          exact AddCommGrpCat.ofHom (d.diff i U.unop)
        naturality := fun _ _ f ↦
          AddCommGrpCat.ext (fun x ↦ d.diff_restrict i f.unop x) }
    exact PresheafOfModules.homMk (M₁ := (d.term i).val) (M₂ := (d.term (i + 1)).val)
      φ (fun U r x ↦ d.diff_smul i U.unop r x)

/-- The cochain complex of `𝒪`-modules described by the data. -/
def complex :
    _root_.CochainComplex
      (SheafOfModules.{max (max u v) w} (CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪)) ℤ :=
  CochainComplex.of d.term d.termDiff (fun i ↦ by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro x
    exact d.diff_diff i U.unop x)

end SectionComplexData

end CategoryTheory.ModulesOnCategory.Chaotic
