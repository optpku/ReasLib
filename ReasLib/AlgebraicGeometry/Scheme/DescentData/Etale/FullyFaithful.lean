/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Etale.Faithful
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Morphisms of étale descent data

This module collects the faithfulness interface for the canonical étale
descent functor and the theory of submersive morphisms, whose underlying
maps are topological quotient maps. It also exports flatness,
quasi-compactness, universal closedness, and universal openness for use
in studying when morphisms between the pullbacks descend uniquely.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DescentData.Etale.canonicalFunctor

end AlgebraicGeometry.Scheme.DescentData.Etale.canonicalFunctor
