/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.Tensor

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open CategoryTheory.DerivedCategory
open DerivedTensor.Right.Monoidal
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

/- Lemma 36.30.1 (1): for a morphism of finite presentation, the derived pushforward of the
tensor product of a perfect object with a bounded complex of finitely presented modules that
is flat with proper support over the base is perfect. -/

/- Lemma 36.30.1 (2): under the same hypotheses, the tensor-pushforward comparison with the
pushforward formed from ordinary termwise pullback is an isomorphism for every cartesian base
change. -/

