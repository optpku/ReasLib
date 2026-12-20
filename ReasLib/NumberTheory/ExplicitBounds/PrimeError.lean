/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Architect
import ReasLib.Analysis.SpecialFunctions.Exponential
import ReasLib.NumberTheory.LogarithmicIntegral.Basic
import ReasLib.NumberTheory.PrimeInterval

/-!
# Bounds for normalized prime-counting errors

All four normalizations use one pair of predicates for constant and classical
bounds. Every admissible estimate gives a uniform constant beyond its threshold.
-/

open Real
open scoped Chebyshev

attribute [blueprint
  "pi-def"
  (title := "pi")
  (statement := /--
  $\pi(x)$ is the number of primes less than or equal to
  $x$. -/)] _root_.pi

@[blueprint
  "pi-star-def"
  (title := "pi star")
  (statement := /--
  $\pi^*(x) = \sum_{k \geq 1} \pi(x^{1/k}) / k$. -/)]
noncomputable def pi_star (x : ℝ) : ℝ :=
  ∑' (k : ℕ), pi (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ)

attribute [blueprint
  "li-def"
  (title := "li and Li")
  (statement := /--
  $\mathrm{li}(x) = \int_0^x \frac{dt}{\log t}$ (in the
  principal value sense) and
  $\mathrm{Li}(x) = \int_2^x \frac{dt}{\log t}$. -/)] _root_.li

attribute [blueprint "li-def"] _root_.Li

@[blueprint
  "Epsi-def"
  (title := "Equation (2) of FKS2")
  (statement := /-- $E_\psi(x) = |\psi(x) - x| / x$ -/)]
noncomputable def Eψ (x : ℝ) : ℝ := |ψ x - x| / x

@[blueprint
  "Epi-def"
  (title := "Equation (1) of FKS2")
  (statement := /--
  $E_\pi(x) = |\pi(x) - \mathrm{Li}(x)| /
  (x / \log x)$. -/)]
noncomputable def Eπ (x : ℝ) : ℝ :=
  |pi x - Li x| / (x / log x)

noncomputable def Eπ_star (x : ℝ) : ℝ :=
  |pi_star x - Li x| / (x / log x)

@[blueprint
  "Etheta-def"
  (title := "Equation (2) of FKS2")
  (statement := /--
  $E_\theta(x) = |\theta(x) - x| / x$ -/)]
noncomputable def Eθ (x : ℝ) : ℝ := |θ x - x| / x

namespace PrimeError

/-- The right side of a classical estimate for a normalized prime error. -/
noncomputable def admissible (A B C R x : ℝ) :=
  A * (log x / R) ^ B * exp (-C * (log x / R) ^ ((1 : ℝ) / 2))

@[blueprint
  "classical-bound"
  (title := "Classical and numerical prime error bounds")
  (statement := /--
  For each of $E_\theta,E_\psi,E_\pi,E_{\pi^*}$ a classical bound means
  $E(x) \le A (\log x/R)^B \exp(-C \sqrt{\log x/R})$ whenever $x \ge x_0$.
  A numerical bound uses a constant $\varepsilon$ on the same interval. -/)]
def ClassicalBound (E : ℝ → ℝ) (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, E x ≤ admissible A B C R x

def NumericalBound (E : ℝ → ℝ) (ε x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, E x ≤ ε

def VinogradovBound (E : ℝ → ℝ) (A B C x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, E x ≤ A * log x ^ B *
    exp (-C * log x ^ ((3 : ℝ) / 5) / log (log x) ^ ((1 : ℝ) / 5))

theorem numericalBound_div_iff {F : ℝ → ℝ} {ε x₀ : ℝ} (hx₀ : 0 < x₀) :
    NumericalBound (fun x ↦ |F x - x| / x) ε x₀ ↔
      ∀ x ≥ x₀, |F x - x| ≤ ε * x :=
  forall_congr' fun _ ↦ forall_congr' fun hx ↦ div_le_iff₀ (hx₀.trans_le hx)

private theorem threshold_le {x B C R : ℝ} (hR : 0 < R)
    (hx : exp (R * (2 * B / C) ^ 2) ≤ x) :
    (2 * B / C) ^ 2 ≤ log x / R := by
  rw [le_div_iff₀ hR, mul_comm]
  exact (le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx

@[blueprint
  "admissible-bound-monotone"
  (title := "Admissible bounds decrease for large x")
  (statement := /--
  If $A \ge 0$ and $B,C,R > 0$ then the classical bound decreases for
  $x \geq \exp(R(2B/C)^2)$. -/)
  (proof := /-- Apply the tangent inequality for $u^B\exp(-C\sqrt u)$
    with $u=\log(x)/R$. -/)
  (latexEnv := "lemma")
  (discussion := 900)]
theorem admissible_antitone {A B C R : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) :
    AntitoneOn (admissible A B C R) (Set.Ici (exp (R * (2 * B / C) ^ 2))) := by
  intro x hx y _ hxy
  have hu := threshold_le hR hx
  have hp : 0 < log x / R := lt_of_lt_of_le (by positivity) hu
  have hs := sqrt_le_sqrt hu
  rw [sqrt_sq (by positivity), sqrt_eq_rpow] at hs
  have hv := div_le_div_of_nonneg_right (log_le_log ((exp_pos _).trans_le hx) hxy) hR.le
  simp only [admissible, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  exact rpow_mul_exp_neg_rpow_le_of_le hp hv hC.le (by
    linarith only [(div_le_iff₀ hC).mp hs])

@[blueprint
  "classical-to-numeric"
  (title := "Classical bounds imply numerical bounds")
  (statement := /--
  A classical estimate gives the numerical bound with its value at any
  $y \geq \max(x_0,\exp(R(2B/C)^2))$. -/)
  (proof := /-- Apply monotonicity on the tail. -/)
  (latexEnv := "lemma")
  (discussion := 901)]
theorem ClassicalBound.numerical {E : ℝ → ℝ} {A B C R x₀ y : ℝ}
    (h : ClassicalBound E A B C R x₀) (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) (hy : x₀ ≤ y)
    (hy' : exp (R * (2 * B / C) ^ 2) ≤ y) :
    NumericalBound E (admissible A B C R y) y :=
  fun x hx ↦ (h x (hy.trans hx)).trans
    (admissible_antitone hA hB hC hR hy' (hy'.trans hx) hx)

/-- Multiplying by a log power changes only the exponent and its threshold. -/
theorem ClassicalBound.mul_rpow {E : ℝ → ℝ} {A B C R k x₀ y : ℝ}
    (h : ClassicalBound E A B C R x₀) (hA : 0 ≤ A) (hk : 0 < B + k)
    (hC : 0 < C) (hR : 0 < R) (hy : x₀ ≤ y)
    (hy' : exp (R * (2 * (B + k) / C) ^ 2) ≤ y) :
    NumericalBound (fun x ↦ E x * (log x / R) ^ k) (admissible A (B + k) C R y) y := by
  refine ClassicalBound.numerical (x₀ := y) ?_ hA hk hC hR le_rfl hy'
  intro x hx
  have hu : 0 < log x / R := lt_of_lt_of_le (by positivity) (threshold_le hR (hy'.trans hx))
  refine (mul_le_mul_of_nonneg_right (h x (hy.trans hx)) (rpow_pos_of_pos hu k).le).trans_eq ?_
  unfold admissible
  rw [rpow_add hu]
  ring

end PrimeError
