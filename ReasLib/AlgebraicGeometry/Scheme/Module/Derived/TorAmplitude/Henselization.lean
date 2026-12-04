/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Henselization
public import ReasLib.RingTheory.Henselian.FaithfullyFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-amplitude inputs for henselization

This module collects relative Tor amplitude and its behavior under derived
extension of scalars, together with the flatness and faithful flatness
interfaces for henselization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DerivedTensorWithAlgebra

universe u

namespace IsHenselizationOf

end IsHenselizationOf
