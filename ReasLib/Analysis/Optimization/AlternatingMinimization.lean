/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme

/-!
# Alternating minimization

This module re-exports the cyclic alternating minimization scheme. The scheme
defines the block objective using the updated values of earlier blocks and
the previous values of later blocks, and formalizes exact minimization along
a trajectory. It also gives conditions ensuring that a fixed-base block
subproblem has a minimizer.
-/
