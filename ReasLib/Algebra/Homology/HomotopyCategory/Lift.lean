/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.Tactic.CrossRefAttribute

set_option backward.isDefEq.respectTransparency false

/-!
# Descending functors of complexes to homotopy categories

An additive functor on the underlying categories induces a functor on homotopy categories by
mapping complexes degreewise. Some important functors, such as totalization, are already defined
between categories of complexes. For those functors the relevant hypothesis is instead that they
send homotopic maps to homotopic maps.

This file packages that more general quotient construction. It applies to different source and
target complex shapes and exposes the factorization and computation API needed downstream.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

noncomputable section

universe v₁ u₁ v₂ u₂ w₁ w₂ w₃

namespace CategoryTheory.Functor

variable {V : Type u₁} {W : Type u₂} [Category.{v₁} V] [Category.{v₂} W]
  [Preadditive V] [Preadditive W]
  {I : Type w₁} {J : Type w₂} {c : ComplexShape I} {d : ComplexShape J}

/-- A functor between categories of complexes preserves homotopy when it maps the homotopy
relation on every hom-set into the target homotopy relation. -/
def PreservesHomotopy
    (F : HomologicalComplex V c ⥤ HomologicalComplex W d) : Prop :=
  ∀ ⦃K L : HomologicalComplex V c⦄ ⦃f g : K ⟶ L⦄,
    homotopic V c f g → homotopic W d (F.map f) (F.map g)

namespace PreservesHomotopy

end PreservesHomotopy

namespace Homotopy

/-- A homotopy-preserving functor between categories of complexes descends to their homotopy
categories. -/
@[stacks 0G6D "descent of a homotopy-preserving functor"]
noncomputable def lift
    (F : HomologicalComplex V c ⥤ HomologicalComplex W d)
    (hF : F.PreservesHomotopy) :
    HomotopyCategory V c ⥤ HomotopyCategory W d :=
  Quotient.lift (homotopic V c) (F ⋙ HomotopyCategory.quotient W d)
    (fun _ _ _ _ h ↦ Quotient.sound (homotopic W d) (hF h))

/-- The quotient functor followed by the descended functor is canonically isomorphic to the raw
functor followed by the target quotient. -/
noncomputable def liftFactors
    (F : HomologicalComplex V c ⥤ HomologicalComplex W d)
    (hF : F.PreservesHomotopy) :
    HomotopyCategory.quotient V c ⋙ lift F hF ≅
      F ⋙ HomotopyCategory.quotient W d :=
  Quotient.lift.isLift _ _ _

/-- The canonical localization lifting datum for a homotopy-preserving complex functor. -/
@[stacks 0G6D "homotopy-category localization lifting"]
noncomputable instance liftLifting
    (F : HomologicalComplex V c ⥤ HomologicalComplex W d)
    (hF : F.PreservesHomotopy) :
    Localization.Lifting
      (HomotopyCategory.quotient V c)
      (HomologicalComplex.homotopyEquivalences V c)
      (F ⋙ HomotopyCategory.quotient W d)
      (lift F hF) where
  iso := liftFactors F hF

/-- A natural isomorphism between homotopy-preserving functors descends to a natural
isomorphism between their induced functors on homotopy categories. -/
noncomputable def liftIso
    {F G : HomologicalComplex V c ⥤ HomologicalComplex W d}
    (hF : F.PreservesHomotopy) (hG : G.PreservesHomotopy) (e : F ≅ G) :
    lift F hF ≅ lift G hG :=
  Quotient.natIsoLift (homotopic V c)
    (liftFactors F hF ≪≫ Functor.isoWhiskerRight e (HomotopyCategory.quotient W d) ≪≫
      (liftFactors G hG).symm)

section Shift

variable (F : CochainComplex V ℤ ⥤ CochainComplex W ℤ)
  (hF : F.PreservesHomotopy)

/-- A shift-compatible functor of cochain complexes remains shift-compatible after descent to
homotopy categories. -/
noncomputable instance liftCommShift [F.CommShift ℤ] :
    (lift F hF).CommShift ℤ :=
  inferInstanceAs
    ((Quotient.lift (homotopic V (ComplexShape.up ℤ))
      (F ⋙ HomotopyCategory.quotient W (ComplexShape.up ℤ))
      (fun _ _ _ _ h ↦ Quotient.sound (homotopic W (ComplexShape.up ℤ)) (hF h))).CommShift ℤ)

namespace lift

end lift

namespace liftFactors

end liftFactors

namespace liftIso

variable {G : CochainComplex V ℤ ⥤ CochainComplex W ℤ}
  (hG : G.PreservesHomotopy) (e : F ≅ G)

end liftIso

end Shift

end Homotopy

end CategoryTheory.Functor
