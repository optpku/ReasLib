/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge.StableContraction

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open Scheme.DerivedQCoh.ProperDualizingComplex
open scoped AlgebraicGeometry

universe u

/- Lemma 53.24.6 (1): the dualizing module of a terminal contraction endpoint is ample. -/

/- Lemma 53.24.6 (2): terminal contraction endpoints are independent of the choices, up to an
isomorphism commuting with the two induced contraction morphisms. -/

/- Lemma 53.24.6 (3): after a field extension, the base-changed contraction morphism is
represented by a concrete rational-bridge contraction chain. -/

/- Lemma 53.24.6 (4): rational bridges do not reappear on the endpoint after extending the
ground field. -/

/- Lemma 53.24.6 (5): every terminal base-changed contraction chain has a unique endpoint
isomorphism compatible with the base-changed original contraction morphism. -/

