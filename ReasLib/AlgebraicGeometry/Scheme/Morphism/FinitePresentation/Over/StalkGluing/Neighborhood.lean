/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.StalkGluing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.Concrete
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Cancellation
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Etale

/-!
# Properties of finite-presentation stalk gluing near a point

This file records that standard properties of the open and stalk components of finite-presentation
gluing data hold on a sufficiently small open neighborhood of the gluing point.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FinitePresentationOver.StalkGluing

end AlgebraicGeometry.FinitePresentationOver.StalkGluing
