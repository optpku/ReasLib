/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.Basic

/-!
# Continuous-dual subdifferentials

This module re-exports the continuous-dual subdifferential API for real normed
spaces. It includes the supporting inequality for continuous linear functionals,
closedness and convexity of the sets of subgradients, and the dual unit-ball
description of the subdifferential of the norm at zero.
-/

/- The canonical public module supplies the continuous-dual subdifferential,
its notation, support inequalities, and closedness and convexity results. -/
