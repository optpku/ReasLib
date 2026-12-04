/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Geometry.Euclidean.Angle.Oriented.Perturbation

public section

noncomputable section

universe u

namespace DFP.TwoPhaseOrbit

/-!
# Basic perturbation adapters for planar angle errors

These lemmas package the common positive-radius estimate for oriented angles in
a form that can be applied directly to endpoint and gradient vectors.  The
quantitative orbit files supply the norm lower bound and the perturbation
estimate; this companion only performs the stable analytic transport.
-/

/-- A common positive norm lower bound turns a vector perturbation estimate into
a real oriented-angle bound. -/
theorem abs_oangle_toReal_le_of_norm_perturbation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) (rho K : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hw : rho ≤ ‖w‖)
    (hpert : ‖w - v‖ ≤ K) :
    |(o.oangle v w).toReal| ≤ Real.pi * K / rho :=
  Orientation.abs_toReal_oangle_le_of_norm_perturbation o v w rho K hrho hv hw hpert

/-- If the vector perturbation is fourth order in a positive radius, the
oriented-angle error is bounded cubically in that radius. -/
theorem abs_oangle_toReal_le_of_cubic_perturbation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) (rho K : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hw : rho ≤ ‖w‖)
    (hpert : ‖w - v‖ ≤ K * rho ^ 4) :
    |(o.oangle v w).toReal| ≤ Real.pi * K * rho ^ 3 :=
  Orientation.abs_toReal_oangle_le_of_cubic_perturbation o v w rho K hrho hv hw hpert

/-- The additive form of the cubic adapter applies when the second planar
vector is written as a base vector plus a fourth-order error. -/
theorem abs_oangle_toReal_add_le_of_cubic_perturbation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v e : V) (rho K : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hve : rho ≤ ‖v + e‖)
    (hpert : ‖e‖ ≤ K * rho ^ 4) :
    |(o.oangle v (v + e)).toReal| ≤ Real.pi * K * rho ^ 3 :=
  Orientation.abs_toReal_oangle_add_le_of_cubic_perturbation o v e rho K hrho hv hve hpert

end DFP.TwoPhaseOrbit
