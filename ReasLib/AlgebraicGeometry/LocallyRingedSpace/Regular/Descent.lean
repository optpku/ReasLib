/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.RegularLocalRing.Flat

/-!
# Regularity and flat descent for locally ringed spaces

This module gathers the ingredients for studying descent of regularity on stalks. It
re-exports locally ringed spaces, flatness of ringed-space morphisms defined on stalks,
essential finite presentation of ring maps, and the ring-theoretic setting for descent of
regularity along flat local homomorphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

end AlgebraicGeometry.LocallyRingedSpace.Hom
