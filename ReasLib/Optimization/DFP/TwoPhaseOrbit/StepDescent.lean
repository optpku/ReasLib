/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepDescent.QuadraticBridge
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepDescent.StepNorm
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepDescent.PredictedDecrease
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepDescent.CorrectionRatio
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepDescent.StepRatio

/-!
# Uniform step-descent estimates on invariant slow curves

This umbrella exposes the bundled `DFP.TwoLeg.SlowCurve` API together with the
unbundled compatibility statements used by existing consumers.
-/
