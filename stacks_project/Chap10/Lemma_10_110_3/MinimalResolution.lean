/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_110_3.ResolutionData
public import ReasLib.Algebra.Homology.ChainComplex.Exact.Biproduct
public import ReasLib.Algebra.Homology.ChainComplex.Exact.ModuleCat
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Concentrated
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.IdentityDisk
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Coordinates
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.LocalRing
public import ReasLib.Algebra.Homology.ChainComplex.ModuleSingle
import StacksCheckRecall

/-!
# Lemma 10.110.3: minimal free resolutions over local rings

@stack 00OA
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing FiniteFreeComplex

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

-- Local declaration justification (source-local notation): this is the degree-zero target used
-- throughout the minimal-resolution comparison; keeping it local avoids a chapter-wide alias.
local notation "moduleSingle[" R "]" M =>
  CategoryTheory.Functor.obj (ChainComplex.single₀ (ModuleCat R)) (ModuleCat.of R M)

/-! Public support API checks for Lemma 10.110.3. -/

@[stacks 00OA "canonical positive-degree rank measure"]
#check @FiniteFreeComplex.positiveRankSum

@[stacks 00OA "identity disk vanishing away from its supported degrees"]
#check @FiniteFreeComplex.identityDiskComplex.isZero_X_of_ne_support

end
