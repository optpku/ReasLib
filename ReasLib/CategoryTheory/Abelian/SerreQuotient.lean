/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Serre Quotients of Abelian Categories

This file equips the canonical localization at a Serre class with its coherent abelian-category
instance, bundles the inclusion and quotient as exact functors, and exposes the factorization and
homology interfaces used by downstream consumers.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe uA vA uB vB

namespace CategoryTheory.ObjectProperty.SerreClassLocalization

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]

/-- The canonical Serre localization carries its coherent abelian-category structure. -/
@[stacks 02MS]
noncomputable instance instAbelianLocalization :
    Abelian P.isoModSerre.Localization :=
  abelian P.isoModSerre.Q P

/-- The canonical Serre quotient preserves finite limits.  This is a global owner instance so
downstream derived-category constructions do not need to rebuild the exactness data locally. -/
@[stacks 02MS]
noncomputable instance quotient_preservesFiniteLimits :
    PreservesFiniteLimits P.isoModSerre.Q :=
  preservesFiniteLimits P.isoModSerre.Q P

/-- The canonical Serre quotient preserves finite colimits.  Together with
`quotient_preservesFiniteLimits`, this is the canonical exactness interface for the quotient. -/
@[stacks 02MS]
noncomputable instance quotient_preservesFiniteColimits :
    PreservesFiniteColimits P.isoModSerre.Q :=
  preservesFiniteColimits P.isoModSerre.Q P

/-- The canonical Serre quotient functor is essentially surjective. -/
@[stacks 02MS]
noncomputable instance instEssSurjQuotientFunctor : P.isoModSerre.Q.EssSurj :=
  Localization.essSurj P.isoModSerre.Q P.isoModSerre

/-- The functor induced on the Serre quotient by an exact functor whose kernel contains the
Serre class. -/
@[stacks 06XK]
def inducedFunctor
    {B : Type uB} [Category.{vB} B] [Abelian B]
    (G : A ⥤ₑ B) (hPker : P ≤ G.obj.kernel) :
    P.isoModSerre.Localization ⥤ B :=
  Localization.lift G.obj
    ((P.isoModSerre_isInvertedBy_iff G.obj).2 hPker) P.isoModSerre.Q

/-- The functor induced on a Serre quotient by an exact functor is exact. -/
theorem inducedFunctor_exact
    {B : Type uB} [Category.{vB} B] [Abelian B]
    (G : A ⥤ₑ B) (hPker : P ≤ G.obj.kernel) :
    exactFunctor P.isoModSerre.Localization B (inducedFunctor P G hPker) := by
  rw [← exactFunctor_comp_iff P.isoModSerre.Q P]
  exact ObjectProperty.prop_of_iso _
    (Localization.fac G.obj
      ((P.isoModSerre_isInvertedBy_iff G.obj).2 hPker) P.isoModSerre.Q).symm G.property

/-- The induced functor on the Serre quotient preserves finite limits. -/
noncomputable instance inducedFunctor_preservesFiniteLimits
    {B : Type uB} [Category.{vB} B] [Abelian B]
    (G : A ⥤ₑ B) (hPker : P ≤ G.obj.kernel) :
    PreservesFiniteLimits (inducedFunctor P G hPker) :=
  (exactFunctor_iff (inducedFunctor P G hPker)).1 (inducedFunctor_exact P G hPker) |>.1

/-- The induced functor on the Serre quotient preserves finite colimits. -/
noncomputable instance inducedFunctor_preservesFiniteColimits
    {B : Type uB} [Category.{vB} B] [Abelian B]
    (G : A ⥤ₑ B) (hPker : P ≤ G.obj.kernel) :
    PreservesFiniteColimits (inducedFunctor P G hPker) :=
  (exactFunctor_iff (inducedFunctor P G hPker)).1 (inducedFunctor_exact P G hPker) |>.2

/-- The exact functor induced on the Serre quotient, bundled for downstream composition. -/
@[stacks 06XK]
def inducedExactFunctor
    {B : Type uB} [Category.{vB} B] [Abelian B]
    (G : A ⥤ₑ B) (hPker : P ≤ G.obj.kernel) :
    P.isoModSerre.Localization ⥤ₑ B :=
  ⟨inducedFunctor P G hPker, inducedFunctor_exact P G hPker⟩

end CategoryTheory.ObjectProperty.SerreClassLocalization
