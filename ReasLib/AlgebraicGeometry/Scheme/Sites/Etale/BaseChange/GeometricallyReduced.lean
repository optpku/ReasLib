/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.GeometricallyConnectedFiber.EtaleCover

/-!
# Étale covers in the geometrically reduced base-change setting

This module re-exports the connected factorization condition on small étale
objects and finite affine refinements of étale covers of affine schemes. It
brings these together with the setup for studying geometrically connected
fibers of finitely presented morphisms over étale neighborhoods.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace BaseChange

variable {X Y S T : Scheme.{u}}

end BaseChange

end AlgebraicGeometry.Scheme.Etale
