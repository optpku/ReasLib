/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Directed

/-!
# The category of finite-type approximation systems

Comparison morphisms on common tails, modulo eventual equality, form a category.
Its limit functor takes values in quasi-separated finite-type spaces over the base limit.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximation

variable {I : Type u} [Preorder I] {S : Scheme.{u}}
variable (D : OrderDual I ⥤ AlgebraicSpace S) (c : Cone D)

/-- An admissible approximation system with its chosen limiting cone and good diagram. -/
structure Obj where
  /-- The initial stage. -/
  initial : I
  /-- The inverse system on the initial tail. -/
  diagram : Over (OrderDual.toDual initial) ⥤ AlgebraicSpace S
  /-- The cone with the chosen limiting space as vertex. -/
  cone : Cone diagram
  /-- The structural morphism of the limiting space. -/
  toS : cone.pt ⟶ c.pt
  /-- The structural morphism is quasi-separated. -/
  quasiSeparated : QuasiSeparated toS
  /-- The structural morphism is of finite type. -/
  finiteType : FiniteType toS
  /-- The system arises by scheme-theoretic images from a good diagram. -/
  approximation : FiniteTypeApproximationLimitSystem D c initial diagram cone toS

variable {D c}

/-- The limiting space as an object over the base limit. -/
def Obj.limitObject (X : Obj D c) : Over c.pt := Over.mk X.toS

/-- The structural transformation of an approximation system to its base tail. -/
def Obj.toBase (X : Obj D c) : X.diagram ⟶ tailBaseDiagram D X.initial :=
  X.approximation.toBase

/-- The cone projections commute with the structural morphism to the base limit. -/
theorem Obj.cone_toBase (X : Obj D c) (j : Over (OrderDual.toDual X.initial)) :
    X.cone.π.app j ≫ X.toBase.app j = X.toS ≫ c.π.app j.left :=
  X.approximation.cone_toBase j

/-- A comparison on a common tail together with its compatible morphism of limits. -/
structure Representative (X Y : Obj D c) where
  /-- The starting stage of the common tail. -/
  stage : I
  /-- The common tail lies in the source tail. -/
  source_le : X.initial ≤ stage
  /-- The common tail lies in the target tail. -/
  target_le : Y.initial ≤ stage
  /-- The comparison of the restricted inverse systems over the base. -/
  comparison : InverseSystemMorphismOverBase D stage
    (restrictTail source_le X.diagram) (restrictTail target_le Y.diagram)
    (restrictTailToBase D source_le X.toBase) (restrictTailToBase D target_le Y.toBase)
  /-- The actual morphism of limiting spaces over the base limit. -/
  map : X.limitObject ⟶ Y.limitObject
  /-- The comparison induces the recorded morphism of limits. -/
  compatible : comparison.IsLimitMorphism
    (Cone.whisker (Over.map (homOfLE source_le : OrderDual.toDual stage ⟶ OrderDual.toDual X.initial)) X.cone)
    (Cone.whisker (Over.map (homOfLE target_le : OrderDual.toDual stage ⟶ OrderDual.toDual Y.initial)) Y.cone) map.left

namespace Representative

variable {X Y Z W : Obj D c}

/-- The morphism of limits recorded by a common-tail comparison. -/
def limitHom (f : Representative X Y) : X.limitObject ⟶ Y.limitObject := f.map

/-- The identity comparison starts on the original tail and induces the identity limit map. -/
def id (X : Obj D c) : Representative X X where
  stage := X.initial
  source_le := le_rfl
  target_le := le_rfl
  comparison := InverseSystemMorphismOverBase.id
  map := 𝟙 X.limitObject
  compatible := by
    intro j
    change (𝟙 X.cone.pt) ≫ X.cone.π.app _ = X.cone.π.app _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

variable [directed : IsDirected I (· ≤ ·)]

include directed

/-- Compose comparisons by restricting both to a common later tail. -/
def comp (f : Representative X Y) (g : Representative Y Z) : Representative X Z := by
  let k := Classical.choose (exists_ge_ge f.stage g.stage)
  have hf : f.stage ≤ k := (Classical.choose_spec (exists_ge_ge f.stage g.stage)).1
  have hg : g.stage ≤ k := (Classical.choose_spec (exists_ge_ge f.stage g.stage)).2
  let F := Over.map (homOfLE hf : OrderDual.toDual k ⟶ OrderDual.toDual f.stage)
  let G := Over.map (homOfLE hg : OrderDual.toDual k ⟶ OrderDual.toDual g.stage)
  refine {
    stage := k
    source_le := le_trans f.source_le hf
    target_le := le_trans g.target_le hg
    comparison := Over.homMk
      (Functor.whiskerLeft F f.comparison.hom ≫ Functor.whiskerLeft G g.comparison.hom) ?_
    map := f.map ≫ g.map
    compatible := ?_
  }
  · ext j
    have hff := congrArg (fun η => η.app (F.obj j)) f.comparison.w
    have hgg := congrArg (fun η => η.app (G.obj j)) g.comparison.w
    change (f.comparison.hom.app (F.obj j) ≫ g.comparison.hom.app (G.obj j)) ≫ _ = _
    erw [Category.assoc]
    erw [show g.comparison.hom.app (G.obj j) ≫ _ = _ from hgg]
    exact hff
  · intro j
    change (f.map.left ≫ g.map.left) ≫ _ = _ ≫
      (f.comparison.hom.app (F.obj j) ≫ g.comparison.hom.app (G.obj j))
    erw [Category.assoc, g.compatible (G.obj j), ← Category.assoc,
      f.compatible (F.obj j), Category.assoc]

/-- Two comparisons are equal when their components agree at every sufficiently late stage. -/
def EventuallyEq (f g : Representative X Y) : Prop :=
  ∃ (k : I) (hf : f.stage ≤ k) (hg : g.stage ≤ k),
    ∀ (j : I) (hkj : k ≤ j),
      f.comparison.hom.app (tailObject j (le_trans hf hkj)) =
        g.comparison.hom.app (tailObject j (le_trans hg hkj))

end Representative

/-- Morphisms of approximation systems are common-tail comparisons modulo eventual equality. -/
def Hom (X Y : Obj D c) := Quot (Representative.EventuallyEq (X := X) (Y := Y))

namespace Hom

variable {X Y Z W : Obj D c}

/-- The germ of a common-tail comparison. -/
def mk (f : Representative X Y) : Hom X Y := Quot.mk _ f

variable [directed : IsDirected I (· ≤ ·)]

include directed

/-- The identity comparison germ. -/
def id (X : Obj D c) : Hom X X := mk (Representative.id X)

end Hom

variable [directed : IsDirected I (· ≤ ·)]

include directed

variable (D c)

/-- The full category of quasi-separated finite-type spaces over the base limit. -/
abbrev quasiSeparatedFiniteTypeSpaces :=
  ObjectProperty.FullSubcategory (fun X : Over c.pt => QuasiSeparated X.hom ∧ FiniteType X.hom)

variable {D c}
variable [nonempty : Nonempty I]
variable [affine : ∀ {j j' : I} (hjj' : j ≤ j'), Affine (D.map (homOfLE hjj'))]

end AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximation

namespace AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximation

end AlgebraicGeometry.AlgebraicSpace.FiniteTypeApproximation

namespace AlgebraicGeometry.AlgebraicSpace

namespace FiniteTypeApproximationLimitSystem

end FiniteTypeApproximationLimitSystem

end AlgebraicGeometry.AlgebraicSpace
