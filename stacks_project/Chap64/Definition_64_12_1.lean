/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.RelativeTensor
import StacksCheckRecall

/-!
# Definition 64.12.1

Finite Tor-dimension for objects of `DerivedCategory (ModuleCat R)` over a possibly
noncommutative ring.
-/

@[expose] public section

open CategoryTheory

universe u

/- Definition 64.12.1 (1): `K : DerivedCategory (ModuleCat R)` has finite Tor-dimension when
some `a, b : ℤ` make `HasTorAmplitudeIn K a b`. -/

/- Definition 64.12.1 (2): finite Tor-dimension is the existence of a Tor-amplitude interval. -/

/- Definition 64.12.1 (3): `HasTorAmplitudeIn K a b` means that for every right module `N` and
every `i ∉ Set.Icc a b`, the homology of `derivedTensorRight N K` vanishes. -/

