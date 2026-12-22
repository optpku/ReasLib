/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv

open scoped ContinuousMap

namespace DifferentialGeometry.Topology

/-- Discard the contractible radial coordinate in a product, in any dimension. -/
noncomputable def prodHomotopyEquivLeftOfContractible
    (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] [ContractibleSpace B] :
    A × B ≃ₕ A :=
  ((ContinuousMap.HomotopyEquiv.refl A).prodCongr
      (ContractibleSpace.hequiv_unit B).some).trans
    (Homeomorph.prodUnique A Unit).toHomotopyEquiv

end DifferentialGeometry.Topology
