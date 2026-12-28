import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3
import Mathlib

-- Keep the contribution from low zeros as a separate error term.

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3_H3_R1

def H1 : Prop :=
  ((∀ T : ℝ, 2 ≤ T →
    |(∑' z : ℂ, if 0 < z.im ∧ z.im ≤ T then ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588) ∧
  (∀ z : ℂ, riemannZeta z = 0 → z.im ≠ 0 → 14.13 < |z.im|) ∧
  (∀ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ z.im ≠ 0) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / z.im ^ 2) < 0.0463) ∧
  (∀ z : ℂ, riemannZeta z = 0 → 1894438.5122 ≤ |z.im| →
    z.re < 1 - 1 / (9.645908801 * Real.log (|z.im| / 17)))) ∧
  ((∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ 0 → 0 < ρ.re → ρ.re < 1 →
    |ρ.im| ≤ 1894438.5122 → ρ.re ≤ 0.9912) ∧
  (∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ 1894438.5122) →
    (∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) ≤ 48))

def H2 : Prop :=
  ((∀ T : ℝ, 2 ≤ T →
    |(∑' z : ℂ, if 0 < z.im ∧ z.im ≤ T then ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
        0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588) ∧
  (∀ z : ℂ, riemannZeta z = 0 → z.im ≠ 0 → 14.13 < |z.im|) ∧
  (∀ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ z.im ≠ 0) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / z.im ^ 2) < 0.0463) ∧
  (∀ z : ℂ, riemannZeta z = 0 → 1894438.5122 ≤ |z.im| →
    z.re < 1 - 1 / (9.645908801 * Real.log (|z.im| / 17)))) →
  ((∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ 0 → 0 < ρ.re → ρ.re < 1 →
    |ρ.im| ≤ 1894438.5122 → ρ.re ≤ 0.9912) ∧
  (∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ 1894438.5122) →
    (∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) ≤ 48)) →
  ∀ x : ℝ, Real.exp 1737 ≤ x →
    let X := Real.sqrt (Real.log x / 9.645908801)
    |Chebyshev.psi x - x| < x *
      (Real.sqrt (8 / (17 * Real.pi)) * Real.sqrt X * Real.exp (-X)) + 97 * x ^ (0.9912:ℝ)

def H3 : Prop :=
  (∀ x : ℝ, Real.exp 1737 ≤ x →
    let X := Real.sqrt (Real.log x / 9.645908801)
    |Chebyshev.psi x - x| < x *
      (Real.sqrt (8 / (17 * Real.pi)) * Real.sqrt X * Real.exp (-X)) + 97 * x ^ (0.9912:ℝ)) →
  ∀ x : ℝ, Real.exp 2048 ≤ x →
    |Chebyshev.psi x - x| ≤ x * (0.0000022 * (2048 / Real.log x)^6)

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3.H3 := by
  intro data envelope transfer
  exact transfer (envelope data.1 data.2)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3_H3_R1
