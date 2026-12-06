/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.StochasticJointPMF

/-!
# The joint law of a rectangular stochastic matrix

In equation (4.60), a column-stochastic matrix `K` and a simplex prior `f`
assign mass `ENNReal.ofReal (K i j * f j)` to hidden state `j` and observation
`i`. The mass sums to one and its observed marginal is given by `Matrix.mulVec K f`.
Varying `f` over the simplex gives a joint family for `DiscreteEM`, with nonzero
observed mass wherever the corresponding matrix-vector entry is positive, as
required by the posterior PMF.
-/

open scoped BigOperators

/- vogel | Chap04.Example_4_5_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Example_4_5_1.JointModel
The joint probability mass function of equation (4.60).
-/
#check (_root_.Matrix.jointPmf :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ),
    K.IsColStochasticRect → f ∈ stdSimplex ℝ (Fin n) → PMF (Fin n × Fin m))

#check (_root_.Matrix.jointPmf_sum_eq_one :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ),
    K.IsColStochasticRect → f ∈ stdSimplex ℝ (Fin n) →
    ∑ p : Fin n × Fin m, ENNReal.ofReal (K p.2 p.1 * f p.1) = 1)

#check (_root_.Matrix.jointPmf_apply :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hf : f ∈ stdSimplex ℝ (Fin n)) (j : Fin n) (i : Fin m),
    Matrix.jointPmf K f hK hf (j, i) = ENNReal.ofReal (K i j * f j))

#check (_root_.Matrix.map_snd_jointPmf_apply :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ)
    (hK : K.IsColStochasticRect) (hf : f ∈ stdSimplex ℝ (Fin n)) (i : Fin m),
    PMF.map Prod.snd (Matrix.jointPmf K f hK hf) i = ENNReal.ofReal (Matrix.mulVec K f i))

#check (_root_.Matrix.jointPmfFamily :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ),
    K.IsColStochasticRect → stdSimplex ℝ (Fin n) → PMF (Fin n × Fin m))

#check (_root_.Matrix.jointPmfFamily_apply :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : K.IsColStochasticRect) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n)),
    Matrix.jointPmfFamily K hK ⟨f, hf⟩ = Matrix.jointPmf K f hK hf)

#check (_root_.Matrix.observedPmf_jointPmfFamily_apply :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : K.IsColStochasticRect) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n)) (i : Fin m),
    DiscreteEM.observedPmf (Matrix.jointPmfFamily K hK) ⟨f, hf⟩ i =
      ENNReal.ofReal (Matrix.mulVec K f i))

#check (_root_.Matrix.observedPmf_jointPmfFamily_ne_zero_of_mulVec_pos :
  ∀ {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : K.IsColStochasticRect) (f : Fin n → ℝ) (hf : f ∈ stdSimplex ℝ (Fin n)) (i : Fin m),
    0 < Matrix.mulVec K f i →
    DiscreteEM.observedPmf (Matrix.jointPmfFamily K hK) ⟨f, hf⟩ i ≠ 0)
