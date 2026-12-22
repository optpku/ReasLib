/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Unit spheres used in the round shrinking model, the calculations of
fundamental groups, polar coordinates, and local degree. -/

set_option autoImplicit false
open Metric
open scoped RealInnerProductSpace

namespace DifferentialGeometry

/-- The unit three-sphere in Euclidean four-space. -/
abbrev Topology.SphereThree := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The equator perpendicular to a pole, also the space of polar directions. -/
abbrev LocalDegree.EquatorialSphere (v : sphere (0 : E) 1) :=
  sphere (0 : (ℝ ∙ (v : E))ᗮ) 1

end DifferentialGeometry
