/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/RapidForcing/Model.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
/- Adapted from openai/math, lean/OAI/MathematicalPhysics/AlternatingFlow/Model.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/Material/Model.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Encoded samples for three-dimensional flow models

Nested pairs store the three rational coordinates in order. Keep this product
representation so existing encoders and evaluators agree on the codes.
-/

namespace OAI

/-- Three ordered rational coordinates as a nested pair. -/
abbrev RationalTriple := ℚ × ℚ × ℚ

/-- A rational sample time followed by three coordinates. -/
abbrev RationalSpaceTimeTuple := ℚ × RationalTriple

/-- Interpret the encoded spatial coordinates as a Euclidean vector. -/
noncomputable def RationalTriple.toEuclidean (q : RationalTriple) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)]

end OAI
