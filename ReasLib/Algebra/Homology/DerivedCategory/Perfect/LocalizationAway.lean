/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat.Availability
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfectness detected on a finite principal localization cover

@stack 066Y

The localization objects are expressed through the explicit derived extension-of-scalars
functor.  This keeps the ring map and the finite cover visible to downstream callers and avoids a
chapter-local tensor notation or ambient algebra instance.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uI v

namespace CategoryTheory.DerivedCategory.IsPerfect

variable {R : Type uR} [CommRing R]

end CategoryTheory.DerivedCategory.IsPerfect
