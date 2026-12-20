/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact Adjunctions on Homological Complexes

An exact left adjoint is additive, and hence so is its right adjoint.  This
leaf packages the induced map on homological complexes so that downstream
statements retain only the mathematical hypotheses `adj` and `h_exact` rather
than repeatedly creating proof-local additive instances.
-/

open ComplexShape
open CategoryTheory.Limits

universe uA uB vA vB uI

namespace CategoryTheory.Adjunction.Exact

variable {A : Type uA} {B : Type uB} {ι : Type uI}
  [Category.{vA} A] [Category.{vB} B]
  [Preadditive A] [Preadditive B]
  [HasZeroObject A] [HasZeroObject B] [HasBinaryBiproducts B]
  {u : A ⥤ B} {v : B ⥤ A}

/-- Stacks 08BJ: an exact left adjoint induces the map on homological complexes
of its right adjoint.  The additive structures are derived internally from
the supplied exactness and adjunction, not required as ambient inputs. -/
@[stacks 08BJ]
def mapHomologicalComplex
    (adj : v ⊣ u) (h_exact : exactFunctor B A v) (c : ComplexShape ι) :
    HomologicalComplex A c ⥤ HomologicalComplex B c :=
  -- Local instance justification (proof-local temporary data): `h_exact` is
  -- intentionally explicit, and Mathlib's additive consequences are needed
  -- only while constructing this concrete complex functor; globalizing them
  -- would create competing additive instances for the same adjunction.
  letI : v.Additive := (exactFunctor_le_additiveFunctor B A) v h_exact
  letI : u.Additive := adj.right_adjoint_additive
  u.mapHomologicalComplex c

end CategoryTheory.Adjunction.Exact
