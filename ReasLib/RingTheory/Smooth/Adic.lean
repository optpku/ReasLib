/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Adic.Basic
public import ReasLib.RingTheory.Smooth.Adic.Topology
public import ReasLib.RingTheory.Smooth.Adic.BaseChange
public import ReasLib.RingTheory.Smooth.Adic.Descent
public import ReasLib.RingTheory.Smooth.Adic.Lifting
public import ReasLib.RingTheory.Smooth.Adic.LocalLifting
public import ReasLib.RingTheory.Smooth.Adic.Completion
public import ReasLib.RingTheory.Smooth.Adic.Flat
public import ReasLib.RingTheory.Smooth.Adic.ClosedFiber
public import ReasLib.RingTheory.Smooth.Adic.Regularity
public import ReasLib.RingTheory.Smooth.Adic.GeometricRegularity
public import ReasLib.RingTheory.Smooth.Adic.PowerSeries
public import ReasLib.RingTheory.Smooth.Adic.RatFuncPowerSeries

/-!
# Adic formal smoothness

This module collects the theory of formal smoothness for ring maps from a discrete
source to a target with an ideal-adic topology. It re-exports modules on lifting, base
change, descent, and completion, as well as the connections with flatness and geometric
regularity of the closed fiber. The examples use formal power series rings and maps
from rational function fields in positive characteristic.
-/
