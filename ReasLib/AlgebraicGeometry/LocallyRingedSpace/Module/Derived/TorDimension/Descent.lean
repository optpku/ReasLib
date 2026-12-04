/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor amplitude and flatness for locally ringed spaces

This module re-exports the category of module sheaves on a locally ringed space and the
ringed-space constructions for Tor amplitude under derived pullback and at derived stalks.
It also re-exports results on Tor amplitude under derived extension of scalars along ring
homomorphisms, and the stalkwise flatness predicate for morphisms of ringed spaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

end AlgebraicGeometry.LocallyRingedSpace.Hom
