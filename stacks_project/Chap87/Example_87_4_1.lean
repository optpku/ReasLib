/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Topology.Algebra.LinearTopology
import ReasLib.Topology.Algebra.Module.PowerSeriesDirectSum

/-!
# Example 87.4.1

Continuity of addition on a linearly topologized module is automatic. Continuity of
scalar multiplication unpacks as a pointwise absorption condition on open ideals, which
need not upgrade to uniform absorption. Continuous maps of linearly topologized rings
preserve open-ideal containment.
-/

universe u v

open scoped Pointwise

/- Example 87.4.1 (1): If `M` is a linearly topologized `R`-module, then addition is continuous. -/

/- Example 87.4.1 (2): Continuity of scalar multiplication is the coset-neighbourhood
criterion on open ideals and open submodules. -/

/- Example 87.4.1 (3): Continuity of scalar multiplication is equivalent to pointwise ideal
absorption into every open submodule. -/

/- Example 87.4.1 (4): The weighted power-series direct sum is a linearly topologized module
with continuous scalar multiplication. -/

/- Example 87.4.1 (5): Uniform absorption by powers of `X` fails for every weighted index. -/

/- Example 87.4.1 (6): A continuous map of linearly topologized rings has an open ideal whose
image is contained in every prescribed open ideal. -/

