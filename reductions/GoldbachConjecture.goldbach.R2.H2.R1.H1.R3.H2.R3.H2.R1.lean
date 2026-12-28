import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3
import Mathlib

-- Certify a finite approximate inverse on a logarithmic grid and bound the smoothing error.

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3_H2_R1

def H1 : Prop :=
  ∃ (p : ℕ → ℕ) (a : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (m : ℕ → ℝ),
    let h : ℝ := 1/163840
    let z (i : ℕ) : ℝ := (if i = 0 then 1 else 0) +
      (∑ n ∈ Finset.Icc 2 608164, if p n ≤ i ∧ i < p n + 16 then v n (i-p n) else 0) +
      (if 2182054 < i then h else if i = 2182054 then h/2 else 0) +
      ((if i = 2182055 then h/24 else 0) - (if i = 2182053 then h/24 else 0))
    |Real.log (608164 + 1/2) - 2182054*h| ≤ 0.00000000003 ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 608164 → p n ≤ 2182054 ∧ 0 ≤ a n ∧ a n ≤ 1 ∧
      |163840*Real.log n - (p n + 7 + a n)| ≤ 0.00000000002 ∧
      ∀ i : ℕ, i < 16 → |v n i -
        (∏ j ∈ (Finset.range 16).erase i, (7 + a n - j) / ((i:ℝ)-j)) / n| ≤ 1/18014398509481984) ∧
    (∀ i : ℕ, 6553600 ≤ i → m i = 0) ∧
    (∀ i : ℕ, 2129920 ≤ i → |m i| ≤ 0.00078125) ∧
    (∀ i : ℕ, 5079040 ≤ i → |m i| ≤ 0.000000239) ∧
    (∑ i ∈ Finset.range 6553601, |m i - if i = 0 then 0 else m (i-1)|) ≤ 18 ∧
    (∀ k : ℕ, |1 - ∑ i ∈ Finset.range (k+1), m i * z (k-i)| ≤
      if k < 8735678 then 0.000000008 else 0)

def H2 : Prop :=
  (∃ (p : ℕ → ℕ) (a : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (m : ℕ → ℝ),
    let h : ℝ := 1/163840
    let z (i : ℕ) : ℝ := (if i = 0 then 1 else 0) +
      (∑ n ∈ Finset.Icc 2 608164, if p n ≤ i ∧ i < p n + 16 then v n (i-p n) else 0) +
      (if 2182054 < i then h else if i = 2182054 then h/2 else 0) +
      ((if i = 2182055 then h/24 else 0) - (if i = 2182053 then h/24 else 0))
    |Real.log (608164 + 1/2) - 2182054*h| ≤ 0.00000000003 ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 608164 → p n ≤ 2182054 ∧ 0 ≤ a n ∧ a n ≤ 1 ∧
      |163840*Real.log n - (p n + 7 + a n)| ≤ 0.00000000002 ∧
      ∀ i : ℕ, i < 16 → |v n i -
        (∏ j ∈ (Finset.range 16).erase i, (7 + a n - j) / ((i:ℝ)-j)) / n| ≤ 1/18014398509481984) ∧
    (∀ i : ℕ, 6553600 ≤ i → m i = 0) ∧
    (∀ i : ℕ, 2129920 ≤ i → |m i| ≤ 0.00078125) ∧
    (∀ i : ℕ, 5079040 ≤ i → |m i| ≤ 0.000000239) ∧
    (∑ i ∈ Finset.range 6553601, |m i - if i = 0 then 0 else m (i-1)|) ≤ 18 ∧
    (∀ k : ℕ, |1 - ∑ i ∈ Finset.range (k+1), m i * z (k-i)| ≤
      if k < 8735678 then 0.000000008 else 0)) →
  ∀ x : ℝ, 600000 ≤ x →
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0009 ∧
    (Real.exp 32 ≤ x → |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0000136)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3.H2 := by
  intro result applyGrid
  exact applyGrid result

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3_H2_R1
