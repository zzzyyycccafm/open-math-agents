import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3
import Mathlib

/-
The cut function, Abel summation and smoothing estimate in the opening
section are adapted from the existing proof for R3.H3. The remaining
argument bounds the contribution of the primes above exp 2048 directly.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R3.lean
-- Credit: @zianyan233
namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def cut (y : ℝ) : ℝ :=
  ∑ k ∈ Ioc 0 ⌊y⌋₊, (1/(k:ℝ) - 1/y)

noncomputable def gap (y : ℝ) : ℝ := Real.log y - cut y

lemma cut_at {y : ℝ} {k : ℕ} (hl : (k:ℝ) ≤ y) (hu : y ≤ k + 1) :
    cut y = ∑ i ∈ Ioc 0 k, (1/(i:ℝ) - 1/y) := by
  rcases hu.eq_or_lt with rfl|hlt
  · unfold cut
    rw [← Nat.cast_add_one, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le _)]
    simp
  · unfold cut
    rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hl)).mpr ⟨hl,hlt⟩]

lemma gap_cell {a b : ℝ} {k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hl : (k:ℝ) ≤ a) (hu : b ≤ k+1) :
    0 ≤ gap b - gap a ∧ gap b - gap a ≤ 1/a-1/b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
  have h' := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne', inv_div] at h
  rw [Real.log_div hb0.ne' ha0.ne'] at h'
  have e : cut b - cut a = k * (1/a-1/b) := by
    rw [cut_at (hl.trans hab) hu, cut_at hl (hab.trans hu), ← sum_sub_distrib]
    simp only [sub_sub_sub_cancel_left, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  unfold gap
  have l : k * (1/a-1/b) ≤ 1 - a/b := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hab)]
  have u : b/a-1 ≤ (k+1) * (1/a-1/b) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hab)]
  constructor <;> linarith only [h,h',e,l,u]

lemma gap_bound {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ gap b - gap a ∧ gap b - gap a ≤ 1/a-1/b := by
  suffices h : ∀ (k : ℕ) (b : ℝ), a ≤ b → b ≤ k+1 →
        0 ≤ gap b - gap a ∧ gap b - gap a ≤ 1/a-1/b from
    h ⌊b⌋₊ b hab (Nat.lt_floor_add_one b).le
  intro k
  induction k with
  | zero =>
    intro x hx hx'
    exact gap_cell (k:=0) ha hx (by norm_num; linarith) hx'
  | succ k ih =>
    intro x hx hx'
    by_cases h1 : x ≤ k+1
    · exact ih x hx h1
    by_cases h2 : ((k+1 : ℕ):ℝ) ≤ a
    · exact gap_cell ha hx h2 hx'
    have h3 : a ≤ (k:ℝ)+1 := by push_cast at h2; linarith
    obtain ⟨l,u⟩ := ih (k+1) h3 le_rfl
    obtain ⟨l',u'⟩ := gap_cell (a:=(k:ℝ)+1) (k:=k+1) (ha.trans h3) (not_le.mp h1).le
      (by push_cast; exact le_rfl) hx'
    constructor <;> linarith only [l,l',u,u']

noncomputable def sample (y : ℝ) (j : ℕ) : ℝ := if (j:ℝ) ≤ y then gap (y / j) else 0

lemma sample_delta {y : ℝ} {j : ℕ} (hj : 0 < j) (hjy : (j:ℝ) ≤ y) :
    |sample y j - sample y (j+1)| ≤ 1/y := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hy : 0 < y := hj'.trans_le hjy
  have h1 := (one_le_div hj').mpr hjy
  unfold sample
  rw [if_pos hjy, Nat.cast_add_one]
  split_ifs with he
  · obtain ⟨hl,hu⟩ := gap_bound ((one_le_div (by positivity : (0:ℝ) < j+1)).mpr he)
      (div_le_div_of_nonneg_left hy.le hj' (by linarith : (j:ℝ) ≤ j+1))
    rw [abs_of_nonneg hl]
    refine hu.trans_eq ?_
    field_simp
    ring
  · obtain ⟨hl,hu⟩ := gap_bound (le_refl 1) h1
    have hz : gap 1 = 0 := by
      unfold gap cut
      norm_num
    rw [hz] at hl hu
    rw [abs_of_nonneg hl]
    refine hu.trans ?_
    field_simp
    linarith
end MainWeight

namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta


noncomputable def g (n : ℕ) : ℝ := (μ n : ℝ) / n
noncomputable def M (y : ℝ) : ℝ := ∑ j ∈ Ioc 0 ⌊y⌋₊, g j
noncomputable def V (y : ℝ) : ℝ := ∑ j ∈ Ioc 0 ⌊y⌋₊, g j * Real.log (y/j)

theorem divide_convolution (u v U V : ArithmeticFunction ℝ)
    (hu : ∀ a, U a = u a / (a : ℝ)) (hv : ∀ b, V b = v b / (b : ℝ)) (n : ℕ) :
    (U * V) n = (u * v) n / (n : ℝ) := by
  simp only [mul_apply, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun ⟨a,b⟩ hp => ?_
  have hh : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp only [hu, hv, ← hh, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

lemma sum_over {s : Finset ℕ} {f : ℕ → ℝ} {y : ℝ} :
    (∑ i ∈ s, f i) / y = ∑ i ∈ s, f i / y := by
  simp only [div_eq_mul_inv, sum_mul]

lemma cut_convolution {y : ℝ} (hy : 1 ≤ y) :
    ∑ j ∈ Ioc 0 ⌊y⌋₊, g j * cut (y/j) = 1 - 1/y := by
  let u : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ)
  let v : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℝ)
  let U : ArithmeticFunction ℝ := ⟨fun j => u j / j, by simp⟩
  let W : ArithmeticFunction ℝ := ⟨fun j => v j / j, by simp⟩
  have huv : u*v = 1 := coe_moebius_mul_coe_zeta
  have hw : U*W = 1 := by
    ext j
    rw [divide_convolution u v U W (fun _ => rfl) (fun _ => rfl),huv]
    by_cases hj : j = 1 <;> simp [hj]
  have h1 : ∑ j ∈ Ioc 0 ⌊y⌋₊, (1:ArithmeticFunction ℝ) j = 1 := by
    simp [ArithmeticFunction.one_apply, hy]
  have h2 (n : ℕ) (h : 0 < n) : v n = 1 := by
    change ((ζ n : ℕ):ℝ) = 1
    rw [zeta_apply_ne h.ne', Nat.cast_one]
  calc
    _ = (∑ j ∈ Ioc 0 ⌊y⌋₊, (U*W) j) - (∑ j ∈ Ioc 0 ⌊y⌋₊, (u*v) j)/y := by
      rw [sum_Ioc_mul_eq_sum_sum,sum_Ioc_mul_eq_sum_sum,sum_over,← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
      unfold cut
      rw [Nat.floor_div_natCast, mul_sum, mul_sum, mul_sum, sum_over, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      change (u j / j) * _ = (u j / j) * (v i / i) - u j * v i / y
      rw [h2 _ (mem_Ioc.mp hi).1]
      have hy' : 0 < y := by linarith
      field_simp
    _ = _ := by rw [huv,hw,h1]

lemma abel (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, a i * b i) =
      (∑ i ∈ Ioc 0 n, (∑ j ∈ Ioc 0 i, a j) * (b i - b (i+1))) +
        (∑ i ∈ Ioc 0 n, a i) * b (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,sum_Ioc_succ_top (Nat.zero_le n) (fun i =>
      (∑ j ∈ Ioc 0 i, a j) * (b i - b (i+1))),sum_Ioc_succ_top (Nat.zero_le n) a]
    ring

theorem smooth_identity {y : ℝ} (hy : 1 ≤ y) :
    V y - 1 = (∑ j ∈ Ioc 0 ⌊y⌋₊, M j * (sample y j - sample y (j+1))) - 1/y := by
  have hz : sample y (⌊y⌋₊+1) = 0 := by
    unfold sample
    rw [Nat.cast_add_one,if_neg (not_le.mpr (Nat.lt_floor_add_one y))]
  have he : V y - (1-1/y) = ∑ j ∈ Ioc 0 ⌊y⌋₊, g j * sample y j := by
    unfold V
    rw [← cut_convolution hy,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h : (j:ℝ) ≤ y :=
      (Nat.cast_le.mpr (mem_Ioc.mp hj).2).trans (Nat.floor_le (by linarith))
    rw [sample, if_pos h, gap, mul_sub]
  rw [abel,hz,mul_zero,add_zero] at he
  simp only [M,Nat.floor_natCast]
  linarith only [he]

lemma smooth_bound {y : ℝ} (hy : 1 ≤ y) :
    |V y - 1| ≤ ((∑ j ∈ Ioc 0 ⌊y⌋₊, |M j|) + 1)/y := by
  rw [smooth_identity hy, add_div, sum_over]
  refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_)
    (abs_of_pos (one_div_pos.mpr (by linarith))).le)
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_Ioc.mp hj
  rw [abs_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (sample_delta hj'.1 ((Nat.cast_le.mpr hj'.2).trans (Nat.floor_le (by linarith)))) (abs_nonneg _)
end MainWeight

namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma abs_g (d : ℕ) : |g d| ≤ 1/(d:ℝ) := by
  rw [g,abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (abs_moebius_le_one (n := d))

lemma convolution_zeta (u : ArithmeticFunction ℝ) (x : ℝ) :
    ∑ j ∈ Ioc 0 ⌊x⌋₊, (u * ζ) j =
      ∑ j ∈ Ioc 0 ⌊x⌋₊, u j * (⌊x / j⌋₊ : ℝ) := by
  rw [sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.floor_div_natCast]
  congr 1
  have eq : ∀ i ∈ Ioc 0 (⌊x⌋₊ / j), (ζ : ArithmeticFunction ℝ) i = 1 := by
    intro i hi
    change ((ζ i : ℕ):ℝ) = 1
    rw [zeta_apply_ne (mem_Ioc.mp hi).1.ne', Nat.cast_one]
  rw [sum_congr rfl eq]
  simp

lemma total_mobius {y : ℝ} (hy : 1 ≤ y) :
    ∑ j ∈ Ioc 0 ⌊y⌋₊, (μ j : ℝ) * (⌊y / j⌋₊ : ℝ) = 1 := by
  have h := convolution_zeta (μ : ArithmeticFunction ℝ) y
  rw [coe_moebius_mul_coe_zeta] at h
  change ∑ j ∈ Ioc 0 ⌊y⌋₊, ((μ : ArithmeticFunction ℝ) j) * _ = _
  rw [← h]
  simp [ArithmeticFunction.one_apply, hy]

lemma abs_M_nat (n : ℕ) (hn : 0 < n) : |M n| ≤ 1 := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm := total_mobius hn'
  rw [Nat.floor_natCast] at hm
  let s := Ioc 0 n
  let part := fun j : ℕ => (μ j : ℝ) * ((n:ℝ)/j - (⌊(n:ℝ)/j⌋₊:ℝ))
  have id1 : M n * n = 1 + ∑ j ∈ s, part j := by
    unfold M g s part
    rw [Nat.floor_natCast, sum_mul, ← hm, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have id2 : (∑ j ∈ s, |part j|) ≤ (n:ℝ)-1 := by
    have h : 1 ∈ s := mem_Ioc.mpr ⟨by norm_num, hn⟩
    calc
      _ = ∑ j ∈ s.erase 1, |part j| := by
          rw [← add_sum_erase _ _ h]
          simp [part]
      _ ≤ ∑ _j ∈ s.erase 1, (1:ℝ) := by
          apply sum_le_sum
          intro j _
          unfold part
          rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/j)))]
          have hzero := sub_nonneg.mpr (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/j))
          exact mul_le_one₀ (by exact_mod_cast (abs_moebius_le_one (n := j))) hzero
            (by linarith [Nat.lt_floor_add_one ((n:ℝ)/j)])
      _ = _ := by
          rw [sum_const,card_erase_of_mem h]
          simp [s,Nat.cast_sub hn]
  have h1 := abs_add_le (1:ℝ) (∑ j ∈ s, part j)
  rw [← id1,abs_mul,abs_of_pos hp,abs_one] at h1
  exact (mul_le_mul_iff_of_pos_right hp).mp (by linarith [abs_sum_le_sum_abs part s])

lemma abs_M (y : ℝ) : |M y| ≤ 1 := by
  rcases eq_zero_or_pos ⌊y⌋₊ with h | h
  · simp [M,h]
  · simpa only [M,Nat.floor_natCast] using abs_M_nat ⌊y⌋₊ h

noncomputable def ll (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k / (k:ℝ)
lemma ll_pos (k : ℕ) : 0 ≤ ll k := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

lemma lambda_convolution (x : ℝ) :
    ∑ j ∈ Ioc 0 ⌊x⌋₊, Real.log j =
      ∑ j ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt j * (⌊x/j⌋₊ : ℝ) := by
  simpa only [vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    convolution_zeta ArithmeticFunction.vonMangoldt x

lemma psi_eq (x : ℝ) : Chebyshev.psi x = ∑ j ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt j := by
  rfl

lemma lambda_le {x : ℝ} (hx : 1 ≤ x) (hs : Chebyshev.psi x ≤ x*2) :
    ∑ j ∈ Ioc 0 ⌊x⌋₊, ll j ≤ Real.log x + 2 := by
  have xp : 0 < x := by linarith
  apply (mul_le_mul_iff_of_pos_right xp).mp
  have h₁ : (∑ j ∈ Ioc 0 ⌊x⌋₊, Real.log j) ≤ x * Real.log x := by
    calc
      _ ≤ ∑ _j ∈ Ioc 0 ⌊x⌋₊, Real.log x := by
        refine sum_le_sum fun j hj => Real.log_le_log ?_ ?_
        · exact_mod_cast (mem_Ioc.mp hj).1
        · exact (Nat.cast_le.mpr (mem_Ioc.mp hj).2).trans (Nat.floor_le xp.le)
      _ ≤ _ := by
        simp only [sum_const, Nat.card_Ioc, Nat.sub_zero,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) (Real.log_nonneg hx)
  have h₂ : (∑ j ∈ Ioc 0 ⌊x⌋₊, ll j) * x ≤
      (∑ j ∈ Ioc 0 ⌊x⌋₊, Real.log j) + Chebyshev.psi x := by
    rw [sum_mul,lambda_convolution, psi_eq, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x / j)).le
      (vonMangoldt_nonneg (n := j))
    unfold ll
    convert h using 1 <;> ring
  linarith

lemma lambda_mobius (x : ℝ) :
    M x * Real.log x = V x - ∑ j ∈ Ioc 0 ⌊x⌋₊, ll j * M (x/j) := by
  let u : ArithmeticFunction ℝ := ⟨fun j => (μ j : ℝ)*Real.log j, by simp⟩
  let L : ArithmeticFunction ℝ := ⟨ll, by simp [ll]⟩
  let G : ArithmeticFunction ℝ := ⟨g, by simp [g]⟩
  have hu : u * (ζ : ArithmeticFunction ℝ) = -ArithmeticFunction.vonMangoldt := by
    ext j
    rw [coe_mul_zeta_apply]
    exact sum_moebius_mul_log_eq
  have hb : ArithmeticFunction.vonMangoldt * (μ : ArithmeticFunction ℝ) = -u := by
    rw [← neg_neg ArithmeticFunction.vonMangoldt, ← hu, neg_mul, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  have h (j : ℕ) : (L*G) j = - (g j * Real.log j) := by
    rw [divide_convolution ArithmeticFunction.vonMangoldt μ L G (fun _ => rfl) (fun _ => rfl),hb]
    change - ((μ j : ℝ) * Real.log j) / j = _
    unfold g
    ring
  have he : (∑ j ∈ Ioc 0 ⌊x⌋₊, ll j * M (x/j)) = ∑ j ∈ Ioc 0 ⌊x⌋₊, (L*G) j := by
    rw [sum_Ioc_mul_eq_sum_sum]
    simp only [M, Nat.floor_div_natCast]
    rfl
  rw [he]
  unfold M V
  simp only [h,sum_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j hj
  have hjpos : 0 < (j:ℝ) := by exact_mod_cast (mem_Ioc.mp hj).1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one (Nat.floor_pos.mp (lt_of_lt_of_le
    (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2))
  rw [Real.log_div hx.ne' hjpos.ne']
  ring

end MainWeight


namespace MainWeight
open Real MeasureTheory Finset

noncomputable def H := Real.exp 2048
noncomputable def C : ℝ := 0.0000022
noncomputable def E (t : ℝ) := C * (2048 / Real.log t)^6
noncomputable def P (t : ℝ) := C * 2048^6 / 5 / (Real.log t)^5

lemma H1 : 1 < H := one_lt_exp_iff.mpr (by norm_num)
lemma H0 : 0 < H := exp_pos _
lemma logH : Real.log H = 2048 := Real.log_exp _
lemma E_at_H : E H = C := by rw [E, logH]; norm_num
lemma P_at_H : P H = 0.00090112 := by rw [P, logH,C]; norm_num
lemma Epos (t : ℝ) : 0 ≤ E t := by unfold E C; positivity
lemma Hlog {t : ℝ} (ht : H ≤ t) : 0 < log t := log_pos (H1.trans_le ht)
lemma Ppos {t : ℝ} (ht : H ≤ t) : 0 ≤ P t := by
  have := Hlog ht
  unfold P C
  positivity

lemma Eanti {x y : ℝ} (hx : H ≤ x) (hxy : x ≤ y) : E y ≤ E x := by
  have hx0 := H0.trans_le hx
  have h := Hlog hx
  have h' := Hlog (hx.trans hxy)
  unfold E C
  gcongr
lemma EC {t : ℝ} (h : H ≤ t) : E t ≤ C := (Eanti le_rfl h).trans_eq E_at_H

lemma Panti {x y : ℝ} (hx : H ≤ x) (hxy : x ≤ y) : P y ≤ P x := by
  have hx0 := H0.trans_le hx
  have h := Hlog hx
  unfold P C
  gcongr

lemma Pderiv {t : ℝ} (ht : H ≤ t) :
    HasDerivAt (fun u => -P u) (E t / t) t := by
  have h := Hlog ht
  have h0 := H0.trans_le ht
  have he := ((hasDerivAt_const t (C*2048^6/5)).div ((Real.hasDerivAt_log h0.ne').pow 5)
    (by exact pow_ne_zero 5 h.ne')).neg
  unfold P E
  convert! he using 1
  all_goals try rfl
  all_goals try dsimp
  all_goals try field_simp
  all_goals ring

lemma Eint {x y : ℝ} (hx : H ≤ x) :
    IntegrableOn (fun t => E t / t) (Set.Icc x y) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h := Hlog (hx.trans ht.1)
  have h0 := H0.trans_le (hx.trans ht.1)
  unfold E
  exact (show ContinuousAt (fun t => C * (2048 / Real.log t)^6 / t) t by
    fun_prop (disch := positivity)).continuousWithinAt

lemma Eprimitive {x y : ℝ} (hx : H ≤ x) (hxy : x ≤ y) :
    (∫ t in Set.Ioc x y, E t / t) = P x - P y := by
  rw [← intervalIntegral.integral_of_le hxy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -P t) (fun t ht => Pderiv (hx.trans (show x ≤ t from
      (Set.uIcc_of_le hxy ▸ ht : t ∈ Set.Icc x y).1)))]
  · ring
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact (Eint hx).mono_set Set.Ioc_subset_Icc_self

lemma stepE {a b : ℝ} (ha : H ≤ a) (hab : a ≤ b) :
    E b / b * (b-a) ≤ P a - P b := by
  have ha0 := H0.trans_le ha
  rw [← Eprimitive ha hab]
  have h : (∫ _t in Set.Ioc a b, E b / b) ≤ ∫ t in Set.Ioc a b, E t / t := by
    refine setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top.ne))
      ((Eint ha).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
    intro t ht
    have ht0 := ha0.trans ht.1
    exact div_le_div₀ (Epos _) (Eanti (ha.trans ht.1.le) ht.2) ht0 ht.2
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul,mul_comm] at h
  exact h

lemma stepN {x : ℝ} {n : ℕ} (hn : 0 < n) (h : H ≤ x / (n+1 : ℝ)) :
    E (x/n)/(n+1:ℝ) ≤ P (x/(n+1:ℝ)) - P (x/n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < x := by simpa using (lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (H0.trans_le h)
  have hab : x/((n:ℝ)+1) ≤ x/n := by gcongr; linarith
  refine le_trans (le_of_eq ?_) (stepE h hab)
  field_simp
  <;> ring

lemma sampleE {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 0 < n) (h : H ≤ x/n) :
    ∑ j ∈ Ioc 0 n, E (x/j) / j ≤ P (x/n) + C*(1-1/n) + E (x/n)/n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, div_one, sub_self, mul_zero,add_zero] at h ⊢
    simpa using Ppos h
  | succ n hn ih =>
    rw [Nat.cast_add,Nat.cast_one] at h
    have hprev : H ≤ x/n := h.trans (by gcongr; linarith)
    have hp := ih hprev
    have ht := stepN hn h
    have hb := EC hprev
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    have hd : 0 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := sub_nonneg.mpr
      (one_div_le_one_div_of_le hpos (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hb hd
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ]
    simp only [div_eq_mul_inv] at hp ht hmul ⊢
    linarith only [hp, ht, hmul]

lemma totalE {x : ℝ} (hx : H ≤ x) :
    ∑ j ∈ Ioc 0 ⌊x/H⌋₊, E (x/j) / j ≤ 0.00090332 := by
  have h := (one_le_div H0).mpr hx
  have hn := Nat.floor_pos.mpr h
  have hn' : 0 < (⌊x/H⌋₊:ℝ) := by exact_mod_cast hn
  have hfloor : H ≤ x/⌊x/H⌋₊ :=
    (le_div_iff₀ hn').mpr (by rw [mul_comm]; exact (le_div_iff₀ H0).mp (Nat.floor_le (by linarith : 0 ≤ x/H)))
  have hs := sampleE (H0.trans_le hx) _ hn hfloor
  have hp := Panti le_rfl hfloor
  rw [P_at_H] at hp
  have he := div_le_div_of_nonneg_right (EC hfloor) hn'.le
  simp only [div_eq_mul_inv] at hs he hp ⊢
  rw [C] at hs he
  linarith only [hs,hp,he]
end MainWeight

namespace MainWeight
open Finset Real MeasureTheory
noncomputable def ep (x : ℝ) := (Chebyshev.psi x - x) / x
noncomputable def remK (x : ℝ) := ep x / x
def GoodPsi : Prop := ∀ x : ℝ, H ≤ x → |Chebyshev.psi x - x| ≤ x * E x

lemma ep_bound (p : GoodPsi) {x : ℝ} (h : H ≤ x) : |ep x| ≤ E x := by
  have hx := H0.trans_le h
  rw [ep,abs_div,abs_of_pos hx,div_le_iff₀ hx,mul_comm]
  exact p x h

lemma inv_deriv {t : ℝ} (ht : H ≤ t) :
    deriv (fun u : ℝ => u⁻¹) t = -(t^2)⁻¹ := by
  simpa [inv_pow] using (hasDerivAt_inv (H0.trans_le ht).ne').deriv

lemma inv_deriv_int (y : ℝ) :
    IntegrableOn (deriv (fun u : ℝ => u⁻¹)) (Set.Icc H y) := by
  have c : ContinuousOn (fun t => -(t^2)⁻¹) (Set.Icc H y) := by
    intro t ht
    have h := H0.trans_le ht.1
    fun_prop (disch := positivity)
  exact (c.congr fun _ ht => inv_deriv ht.1).integrableOn_Icc

lemma psiInt (y : ℝ) :
    IntegrableOn (fun t => deriv (fun u : ℝ => u⁻¹) t * Chebyshev.psi t) (Set.Ioc H y) := by
  simp_rw [Chebyshev.psi_eq_sum_Icc]
  exact (integrableOn_mul_sum_Icc ArithmeticFunction.vonMangoldt H0.le (inv_deriv_int y)).mono_set
    Set.Ioc_subset_Icc_self

lemma invInt (y : ℝ) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc H y) := by
  have c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc H y) := by
    exact continuousOn_id.inv₀ (fun t ht => (H0.trans_le ht.1).ne')
  exact c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma remK_eq {t : ℝ} (ht : H ≤ t) :
    remK t = -(deriv (fun u : ℝ => u⁻¹) t * Chebyshev.psi t) - t⁻¹ := by
  rw [remK,ep,inv_deriv ht]
  have := H0.trans_le ht
  field_simp
  <;> ring

lemma remKInt (y : ℝ) : IntegrableOn remK (Set.Ioc H y) := by
  exact ((psiInt y).neg.sub (invInt y)).congr_fun
    (fun _ ht => (remK_eq ht.1.le).symm) measurableSet_Ioc

lemma psiPart {y : ℝ} (hy : H ≤ y) :
    (∑ k ∈ Ioc ⌊H⌋₊ ⌊y⌋₊, ll k) = Real.log (y/H) + ep y - ep H +
      ∫ t in Set.Ioc H y, remK t := by
  have h := sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt H0.le hy
    (f := fun u : ℝ => u⁻¹)
    (fun t ht => (hasDerivAt_inv (H0.trans_le ht.1).ne').differentiableAt) (inv_deriv_int y)
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at h
  have he : (∫ t in Set.Ioc H y, remK t) =
      (∫ t in Set.Ioc H y, -(deriv (fun u : ℝ => u⁻¹) t * Chebyshev.psi t) - t⁻¹) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact remK_eq ht.1.le
  have hlog : (∫ t in Set.Ioc H y, t⁻¹) = Real.log (y/H) := by
    rw [← intervalIntegral.integral_of_le hy, integral_inv]
    rw [Set.uIcc_of_le hy]
    exact fun h => H0.not_ge h.1
  have hS : (∑ k ∈ Ioc ⌊H⌋₊ ⌊y⌋₊, ll k) =
      (∑ k ∈ Ioc ⌊H⌋₊ ⌊y⌋₊, (k:ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k) := by
    apply sum_congr rfl
    intro k _
    unfold ll
    ring
  have ih : IntegrableOn (fun t => -(deriv (fun u : ℝ => u⁻¹) t * Chebyshev.psi t))
      (Set.Ioc H y) := (psiInt y).neg
  rw [he, integral_sub ih (invInt y),integral_neg,hlog,hS,h]
  have he' (v : ℝ) (hv : 0 < v) : ep v = v⁻¹ * Chebyshev.psi v - 1 := by
    unfold ep
    field_simp
    <;> ring
  rw [he' y (H0.trans_le hy), he' H H0]
  ring

lemma shift_H {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    u ≤ x / v ↔ v ≤ x / u := by
  rw [le_div_iff₀ hv,le_div_iff₀ hu,mul_comm]

lemma integralWeight {x : ℝ} (hx : H ≤ x) :
    (∑ j ∈ Ioc 0 ⌊x/H⌋₊, g j * (∫ t in Set.Ioc H (x/j), remK t)) =
      ∫ t in Set.Ioc H x, M (x/t) * remK t := by
  let S := Ioc 0 ⌊x/H⌋₊
  let f := fun (j : ℕ) (t : ℝ) => g j * (Set.Ioc H (x/j)).indicator remK t
  have hx0 := H0.trans_le hx
  have hi : ∀ j ∈ S, IntegrableOn (f j) (Set.Ioc H x) := by
    intro j _
    exact ((remKInt x).indicator measurableSet_Ioc).const_mul _
  have hf (j : ℕ) (hj : j ∈ S) :
      g j * (∫ t in Set.Ioc H (x/j), remK t) = ∫ t in Set.Ioc H x, f j t := by
    unfold f
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc]
    have hs : Set.Ioc H (x/j) ⊆ Set.Ioc H x :=
      Set.Ioc_subset_Ioc_right (div_le_self hx0.le (show 1 ≤ (j:ℝ) by exact_mod_cast (mem_Ioc.mp hj).1))
    rw [Set.inter_eq_self_of_subset_right hs]
  rw [sum_congr (s₁ := S) rfl hf, ← integral_finsetSum S hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht0 := H0.trans ht.1
  have ht' : x/t ≤ x/H := by gcongr; exact H0; exact ht.1.le
  have eq : S.filter (fun j : ℕ => t ≤ x/j) = Ioc 0 ⌊x/t⌋₊ := by
    ext j
    rw [mem_filter,mem_Ioc,mem_Ioc]
    by_cases hj : 0 < j
    · have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
      rw [shift_H ht0 hj', ← Nat.le_floor_iff (div_nonneg hx0.le ht0.le)]
      exact ⟨fun e => ⟨hj,e.2⟩,fun e => ⟨⟨hj,e.2.trans (Nat.floor_mono ht')⟩,e.2⟩⟩
    · simp [hj]
  change (∑ j ∈ S, f j t) = (∑ j ∈ Ioc 0 ⌊x/t⌋₊, g j) * remK t
  rw [← eq,sum_mul,sum_filter]
  apply sum_congr rfl
  intro j hj
  simp only [f,Set.indicator,Set.mem_Ioc,ht.1,true_and]
  split_ifs <;> simp

lemma integral_bound (p : GoodPsi) {x : ℝ} (hx : H ≤ x) :
    |∑ j ∈ Ioc 0 ⌊x/H⌋₊, g j * (∫ t in Set.Ioc H (x/j), remK t)| ≤ 0.00090112 := by
  rw [integralWeight hx,← Real.norm_eq_abs]
  have hin : IntegrableOn (fun t => E t / t) (Set.Ioc H x) :=
    (Eint le_rfl).mono_set Set.Ioc_subset_Icc_self
  refine (norm_integral_le_of_norm_le hin ?_).trans ?_
  swap
  · rw [Eprimitive le_rfl hx,P_at_H]
    linarith [Ppos hx]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_mul,remK,abs_div,abs_of_pos (H0.trans ht.1)]
  exact (mul_le_mul_of_nonneg_right (abs_M (x/t)) (div_nonneg (abs_nonneg (ep t)) (H0.trans ht.1).le)).trans
    ((one_mul _).le.trans (div_le_div_of_nonneg_right (ep_bound p ht.1.le) (H0.trans ht.1).le))

end MainWeight

namespace MainWeight
open Finset Real MeasureTheory

lemma part_le {x : ℝ} (hx : H ≤ x) {j : ℕ} (hj : j ∈ Ioc 0 ⌊x/H⌋₊) :
    H ≤ x / j := by
  have h0 := H0.trans_le hx
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (mem_Ioc.mp hj).1
  exact (shift_H H0 hj0 x).mpr ((Nat.cast_le.mpr (mem_Ioc.mp hj).2).trans
    (Nat.floor_le (div_nonneg h0.le H0.le)))

lemma tail_switch {x : ℝ} (hx : H ≤ x) :
    (∑ j ∈ Ioc ⌊H⌋₊ ⌊x⌋₊, ll j * M (x/j)) =
      ∑ d ∈ Ioc 0 ⌊x/H⌋₊, g d * ∑ j ∈ Ioc ⌊H⌋₊ ⌊x/d⌋₊, ll j := by
  let L : ArithmeticFunction ℝ := ⟨fun j => if ⌊H⌋₊ < j then ll j else 0, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨g, by simp [g]⟩
  have ht (n : ℕ) : (Ioc 0 n).filter (fun j => ⌊H⌋₊ < j) = Ioc ⌊H⌋₊ n := by
    ext j
    simp
    omega
  have hv (n : ℕ) : ∑ j ∈ Ioc 0 n, L j = ∑ j ∈ Ioc ⌊H⌋₊ n, ll j := by
    rw [← ht,sum_filter]; rfl
  have h' : (∑ j ∈ Ioc ⌊H⌋₊ ⌊x⌋₊, ll j * M (x/j)) =
      ∑ j ∈ Ioc 0 ⌊x⌋₊, (L*G) j := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum,← ht, sum_filter]
    apply sum_congr rfl
    intro j _
    change _ = (if ⌊H⌋₊ < j then ll j else 0) * _
    rw [ite_mul,zero_mul,M,Nat.floor_div_natCast]
    rfl
  rw [h',mul_comm L,ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  simp_rw [hv,← Nat.floor_div_natCast]
  change (∑ d ∈ Ioc 0 ⌊x⌋₊, g d * ∑ j ∈ Ioc ⌊H⌋₊ ⌊x/d⌋₊, ll j) = _
  symm
  have hx0 := H0.trans_le hx
  refine sum_subset (Ioc_subset_Ioc le_rfl (Nat.floor_mono (div_le_self hx0.le H1.le))) ?_
  intro d hd hd'
  have hd0 := (mem_Ioc.mp hd).1
  have hdx : ⌊x/H⌋₊ < d := lt_of_not_ge fun v => hd' (mem_Ioc.mpr ⟨hd0,v⟩)
  have hd1 : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hlt : x/d < H := lt_of_not_ge fun h =>
    (not_le.mpr hdx) (Nat.le_floor ((shift_H H0 hd1 x).mp h))
  rw [Ioc_eq_empty_of_le (Nat.floor_mono hlt.le),sum_empty,mul_zero]

lemma tail_identity {x : ℝ} (hx : H ≤ x) :
    (∑ j ∈ Ioc ⌊H⌋₊ ⌊x⌋₊, ll j * M (x/j)) =
      V (x/H) + (∑ d ∈ Ioc 0 ⌊x/H⌋₊, g d * ep (x/d)) - M (x/H)*ep H +
        ∑ d ∈ Ioc 0 ⌊x/H⌋₊, g d * (∫ t in Set.Ioc H (x/d), remK t) := by
  rw [tail_switch hx,V,M,sum_mul,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [psiPart (part_le hx hd), div_right_comm x d H]
  ring

lemma ep_sum_le (p : GoodPsi) {x : ℝ} (hx : H ≤ x) :
    |∑ d ∈ Ioc 0 ⌊x/H⌋₊, g d * ep (x/d)| ≤ 0.00090332 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (totalE hx))
  refine sum_le_sum ?_
  intro d hd
  rw [abs_mul]
  refine (mul_le_mul (abs_g d) (ep_bound p (part_le hx hd)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma tail_le (p : GoodPsi) {x : ℝ} (hx : H ≤ x) :
    |(∑ j ∈ Ioc ⌊H⌋₊ ⌊x⌋₊, ll j * M (x/j)) - V (x/H)| ≤ 0.00181 := by
  have h0 : |M (x/H)*ep H| ≤ 0.0000022 := by
    rw [abs_mul]
    have ht : |ep H| ≤ C := (ep_bound p le_rfl).trans_eq E_at_H
    exact (mul_le_mul (abs_M _) ht (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
  rw [tail_identity hx]
  have h1 := ep_sum_le p hx
  have h2 := integral_bound p hx
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith only [h0,h1,h2]

noncomputable def delta : ℝ := 0.0000136
def UniformM : Prop := ∀ x : ℝ, Real.exp 32 ≤ x → |M x| ≤ delta

lemma psitop (p : GoodPsi) : Chebyshev.psi H ≤ H*2 := by
  have h := (le_abs_self _).trans (p H le_rfl)
  rw [E_at_H, C] at h
  linarith only [h,H0]

lemma short_le (p : GoodPsi) (m : UniformM) {x : ℝ} (hx : Real.exp 2100 ≤ x) :
    |∑ j ∈ Ioc 0 ⌊H⌋₊, ll j * M (x/j)| ≤ 0.02788 := by
  have h1 := lambda_le H1.le (psitop p)
  rw [logH] at h1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Ioc 0 ⌊H⌋₊, ll j * delta := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (ll_pos _)]
      apply mul_le_mul_of_nonneg_left _ (ll_pos _)
      apply m
      have hj0 : 0 < (j:ℝ) := by exact_mod_cast (mem_Ioc.mp hj).1
      rw [le_div_iff₀ hj0]
      have hj' := (Nat.cast_le.mpr (mem_Ioc.mp hj).2).trans (Nat.floor_le H0.le)
      refine (mul_le_mul_of_nonneg_left hj' (Real.exp_pos _).le).trans (le_trans ?_ hx)
      rw [H,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num)
    _ ≤ _ := by
      rw [← sum_mul,delta]
      linarith only [h1]

lemma weighted_near (m : UniformM) {x : ℝ} (hx : Real.exp 52 ≤ x) :
    |V x - 1| ≤ 0.000014 := by
  have hx1 := le_trans (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 52)).le hx
  have xp : 0 < x := (Real.exp_pos _).trans_le hx
  have h0 : (∑ j ∈ Ioc 0 ⌊x⌋₊, |M j|) ≤
      ∑ j ∈ Ioc 0 ⌊x⌋₊, ((if j ≤ ⌊Real.exp 32⌋₊ then 1 else 0) + delta) := by
    refine sum_le_sum fun j _ => ?_
    split_ifs with h
    · unfold delta
      linarith [abs_M j]
    · rw [zero_add]
      exact m j (Nat.lt_of_floor_lt (lt_of_not_ge h)).le
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Ioc,Nat.sub_zero,mul_one] at h0
  have hc : (((Ioc 0 ⌊x⌋₊).filter (fun j => j ≤ ⌊Real.exp 32⌋₊)).card:ℝ) ≤ Real.exp 32 := by
    refine le_trans ?_ (Nat.floor_le (Real.exp_pos 32).le)
    apply Nat.cast_le.mpr
    rw [← Nat.sub_zero ⌊Real.exp 32⌋₊, ← Nat.card_Ioc]
    apply card_le_card
    intro j hj
    have hj' := mem_filter.mp hj
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hj'.1).1,by simpa using hj'.2⟩
  have hr : 10000000 * Real.exp 32 ≤ x := by
    have h2 : (2:ℝ)^24 ≤ Real.exp 20 := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    calc
      _ ≤ Real.exp 20 * Real.exp 32 := by gcongr; linarith
      _ = Real.exp 52 := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := hx
  apply (smooth_bound hx1).trans
  rw [div_le_iff₀ xp]
  unfold delta at h0
  linarith only [h0,hc,hr,Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 32),Nat.floor_le xp.le]

lemma transfer (m : UniformM) (p : GoodPsi) {x : ℝ} (hx : Real.exp 2100 ≤ x) :
    |M x| * Real.log x ≤ 0.03 := by
  have hxH : H ≤ x := (Real.exp_le_exp.mpr (by norm_num : (2048:ℝ) ≤ 2100)).trans hx
  have hu : Real.exp 52 ≤ x/H := by
    rw [le_div_iff₀ H0, H, ← Real.exp_add]
    exact (by norm_num; exact hx)
  have hv := weighted_near m hu
  have hw := weighted_near m ((Real.exp_le_exp.mpr (by norm_num : (52:ℝ) ≤ 2100)).trans hx)
  have hsum : (∑ j ∈ Ioc 0 ⌊x⌋₊, ll j * M (x/j)) =
      (∑ j ∈ Ioc 0 ⌊H⌋₊, ll j * M (x/j)) + ∑ j ∈ Ioc ⌊H⌋₊ ⌊x⌋₊, ll j * M (x/j) := by
    have hd : Disjoint (Ioc 0 ⌊H⌋₊) (Ioc ⌊H⌋₊ ⌊x⌋₊) := by
      simp only [Finset.disjoint_left,mem_Ioc]
      intros; omega
    have he : Ioc 0 ⌊H⌋₊ ∪ Ioc ⌊H⌋₊ ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
      have := Nat.floor_mono hxH
      ext
      simp only [mem_union,mem_Ioc]
      omega
    rw [← sum_union hd, he]
  have h1 := short_le p m hx
  have h2 := tail_le p hxH
  have hl := Real.log_pos (H1.trans_le hxH)
  rw [← abs_of_pos hl, ← abs_mul,lambda_mobius,hsum]
  rw [abs_le] at h1 h2 hv hw ⊢
  constructor <;> linarith only [h1,h2,hv,hw]
end MainWeight

open MainWeight

theorem Application :
    (∀ x : ℝ, 600000 ≤ x →
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0009 ∧
      (Real.exp 32 ≤ x →
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0000136)) →
    (∀ x : ℝ, Real.exp 2048 ≤ x →
      |Chebyshev.psi x - x| ≤ x * (0.0000022 * (2048 / Real.log x)^6)) →
    ∀ x : ℝ, Real.exp 2100 ≤ x →
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| *
        Real.log x ≤ 0.03 := by
  intro scalar primes x hx
  have hu : UniformM := by
    intro y hy
    have h : 600000 ≤ y := by
      refine le_trans ?_ hy
      have ht : (2:ℝ)^20 ≤ Real.exp 32 := by
        rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      exact le_trans (by norm_num) ht
    have hm := (scalar _ h).2 hy
    rw [show Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ by ext; simp; omega] at hm
    exact hm
  rw [show Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ by ext; simp; omega]
  exact transfer hu primes hx


theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3.H4 := Application
