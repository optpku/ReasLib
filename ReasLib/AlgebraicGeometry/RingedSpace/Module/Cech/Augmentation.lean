/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Augmentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import ReasLib.Topology.Opens.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmented free Čech chains on a ringed space

This leaf is the geometric specialization of the site-generic free Čech chain.  The source-facing
cover is kept as an indexed family of opens together with its supremum equation, while the
underlying chain and its degree-zero augmentation are owned by the generic ringed-site layer.
The homology assertions remain here because their proof uses the extension-by-zero description of
open immersions; they are not consequences of an arbitrary site-theoretic covering predicate.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} {ι : Type u}

end AlgebraicGeometry.RingedSpace.ModuleCech

end
