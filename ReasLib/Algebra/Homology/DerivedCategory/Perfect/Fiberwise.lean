/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.ResidueField
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.RingTheory.GlobalDimension.Basic
public import ReasLib.RingTheory.RegularLocalRing.GlobalDimension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfectness from fiberwise homological dimension

@stack 068X
@stack 09PC

Flat maps whose fibers have uniformly bounded global dimension transfer a restricted
Tor-amplitude bound to a perfect complex over the target. The local regular-fiber criterion is
the closed-fiber specialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open IsLocalRing

universe u

-- Local instance justification (search instability): derived restriction and homology use the
-- standard t-structure on derived categories of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

end CategoryTheory
