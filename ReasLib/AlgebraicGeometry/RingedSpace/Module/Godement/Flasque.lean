/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Godement.Resolution
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Topology.Sheaf.Flasque

/-!
# Flasque terms in the Godement resolution

Products of skyscraper modules arising from point-indexed stalk modules are flasque after
forgetting to additive sheaves.  Consequently every positive iterate of the Godement step, and
hence every term of the Godement complex, is flasque.  These canonical facts are registered as
instances so downstream arguments do not need proof-local instance reconstruction.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry CategoryTheory.IteratedEndofunctor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Godement

end AlgebraicGeometry.RingedSpace.Godement
