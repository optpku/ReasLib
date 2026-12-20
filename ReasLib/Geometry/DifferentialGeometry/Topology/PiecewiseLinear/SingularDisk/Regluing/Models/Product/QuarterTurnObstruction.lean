/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.SingularDisk.Regluing.Models.Product.Map
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.SingularDisk.Regluing.QuarterTurnObstruction

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem crossRegluedProductCell_not_nonempty_reading_quarter_turn :
    ¬ Nonempty (PLCrossSeamReading
      (fun p : (ℝ × ℝ) × ℝ => spliceEmbedding ((-p.1.2, p.1.1), p.2))
      crossRegluedProductCell) :=
  crossRegluedProductReading.not_nonempty_quarter_turn spliceEmbedding.injective.injOn

end DifferentialGeometry.Topology.PiecewiseLinear
