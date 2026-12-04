/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.GeometricallyConnectedFiber.EtaleNeighborhood

/-!
# Étale covers and geometrically connected fibers

This module re-exports finite affine refinements of étale covers of affine schemes. In such
a refinement, each new member maps by an open immersion into a member of the original cover.
It also re-exports the setup for studying geometrically connected fibers of finitely presented
morphisms over étale neighborhoods.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyOfFinitePresentation

end AlgebraicGeometry.LocallyOfFinitePresentation
