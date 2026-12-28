import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3
import Mathlib

/-
A joint proof of both the finite and transfer steps.
The exact finite minimum is obtained at n = 185074, and every other value
is at least 1.104. The extension to all even n > 50000 assumes precisely
the intermediate scalar estimate R3.H2. Every interval is checked here.
Adapted for the R3 reduction by @weishuyue. The interval certificates,
Abel summation and quantitative estimates are specialized to this minimum.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R3.lean
-- Credit: @zianyan233
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R3.H3.R1.lean
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H1.lean
-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R3.H3.R1.lean
-- Credit: @mattdax (bit bracketing, adapted to primitive Nat operations)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R3.H4.lean
-- Credit: @PhantasticUniverse

-- Interval
section
namespace Precise
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def scale : ℕ := 10^26

def price (p q i : ℕ) : ℕ :=
  (2*scale*(p-q)^(2*i+1)) / ((p+q)^(2*i+1)*(2*i+1))

def approx (p q : ℕ) := ∑ i ∈ range 32, price p q i

lemma per_term (p q i : ℕ) (hq : 0 < q) (hl : q ≤ p) :
    let x := ((p:ℝ)-q)/(p+q)
    (price p q i:ℝ) ≤ 2*scale*(x^(2*i+1)/(2*i+1)) ∧
    2*scale*(x^(2*i+1)/(2*i+1)) ≤ (price p q i:ℝ)+1 := by
  intro x
  let a := 2*scale*(p-q)^(2*i+1)
  let b := (p+q)^(2*i+1)*(2*i+1)
  have hb : 0 < b := by unfold b; positivity
  have e : 2*scale*(x^(2*i+1)/(2*i+1)) = (a:ℝ) / b := by
    unfold x a b
    rw [div_pow]
    push_cast [Nat.cast_sub hl]
    field_simp
  rw [e,le_div_iff₀ (Nat.cast_pos.mpr hb),div_le_iff₀ (Nat.cast_pos.mpr hb)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · have h : a ≤ (a/b+1)*b := by simpa [mul_comm] using (Nat.lt_mul_div_succ a hb).le
    exact_mod_cast h

lemma approx_bounds {p q : ℕ} (hq : 0 < q) (hl : q ≤ p) (hu : p ≤ 2*q) :
    (approx p q:ℝ) ≤ scale*Real.log ((p:ℝ)/q) ∧
    scale*Real.log ((p:ℝ)/q) ≤ (approx p q:ℝ)+33 := by
  let x := ((p:ℝ)-q)/(p+q)
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have ll : (q:ℝ) ≤ p := by exact_mod_cast hl
  have uu : (p:ℝ) ≤ 2*q := by exact_mod_cast hu
  have x0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ll) (by positivity)
  have xu : x ≤ 1/3 := (div_le_iff₀ (by positivity : 0 < (p:ℝ)+q)).mpr (by linarith)
  have x1 : x < 1 := by linarith
  have xeq : (1+x)/(1-x) = (p:ℝ)/q := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) qp.ne']
    unfold x
    field_simp
    ring
  let F := fun i : ℕ => x^(2*i+1)/(2*(i:ℝ)+1)
  have h1 : (approx p q:ℝ) ≤ 2*scale*(∑ i ∈ range 32, F i) := by
    unfold approx
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i _ => (per_term p q i hq hl).1
  have h2 : 2*scale*(∑ i ∈ range 32, F i) ≤ (approx p q:ℝ)+32 := by
    unfold approx
    rw [Nat.cast_sum, mul_sum]
    refine le_trans (b:=∑ i ∈ range 32, ((price p q i:ℝ)+1))
      (sum_le_sum fun i _ => (per_term p q i hq hl).2) ?_
    simp [sum_add_distrib]
  have l : (∑ i ∈ range 32, F i) ≤ 1/2*Real.log ((p:ℝ)/q) := by
    rw [← xeq]
    exact Real.sum_range_le_log_div x0 x1 32
  have h : 1/2*Real.log ((p:ℝ)/q) ≤ (∑ i ∈ range 32, F i)+x^65/(1-x^2) := by
    rw [← xeq]
    exact Real.log_div_le_sum_range_add x0 x1 32
  have rem : 2*scale*(x^65/(1-x^2)) ≤ 1 := by
    have hh : 0 < 1-x^2 := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ hh]
    have hpow := pow_le_pow_left₀ x0 xu 65
    have hs := pow_le_pow_left₀ x0 xu 2
    norm_num [scale] at hs hpow ⊢
    linarith only [hs,hpow]
  have hp : (0:ℝ) ≤ 2 * scale := by positivity
  exact ⟨by linarith only [h1,mul_le_mul_of_nonneg_left l hp],
    by linarith only [h2,mul_le_mul_of_nonneg_left h hp,rem]⟩

def lowLog (d : ℕ) : ℕ := approx d (2^d.log2) + d.log2 * approx 2 1
def highLog (d : ℕ) : ℕ := lowLog d + 33*(d.log2+1)

lemma enclose_log {d : ℕ} (hd : 0 < d) :
    (lowLog d:ℝ) ≤ scale*Real.log d ∧ scale*Real.log d ≤ (highLog d:ℝ) := by
  have lo : 2^d.log2 ≤ d := (Nat.le_log2 hd.ne').mp le_rfl
  have hi : d ≤ 2*2^d.log2 := by
    rw [← pow_succ']
    exact ((Nat.log2_lt hd.ne').mp (Nat.lt_succ_self _)).le
  have hs := approx_bounds (by positivity) lo hi
  have h2 := approx_bounds (p:=2) (q:=1) (by decide) (by decide) (by decide)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_div (by positivity) (by positivity),Real.log_pow] at hs
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at h2
  unfold highLog lowLog
  push_cast
  exact ⟨by linarith only [hs.1,mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α:=ℝ) d.log2)],
    by linarith only [hs.2,mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α:=ℝ) d.log2)]⟩

def weight (upper : Bool) (d : ℕ) : ℤ :=
  let m := -μ d
  let z := if (decide (0 ≤ m)) == upper then highLog d else lowLog d
  (m * (z:ℤ)) / (d.totient:ℤ) + (if upper then 1 else 0)

lemma rounded (a : ℤ) (n : ℕ) (hn : 0 < n) :
    ((a / (n:ℤ) : ℤ):ℝ) ≤ (a:ℝ)/n ∧ (a:ℝ)/n ≤ ((a / (n:ℤ) : ℤ):ℝ)+1 := by
  have hp : (0:ℤ) < n := by exact_mod_cast hn
  have hp' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Int.emod_add_mul_ediv a (n:ℤ)
  have h2 := Int.emod_lt_of_pos a hp
  rw [le_div_iff₀ hp',div_le_iff₀ hp']
  constructor
  · exact_mod_cast Int.ediv_mul_le a hp.ne'
  · exact_mod_cast (show a ≤ (a / (n:ℤ) + 1) * n by nlinarith only [h1,h2])

noncomputable def term (d : ℕ) : ℝ := -((μ d:ℝ)*Real.log d / d.totient)

lemma weight_spec {d : ℕ} (hd : 0 < d) :
    (weight false d:ℝ) ≤ scale*term d ∧ scale*term d ≤ (weight true d:ℝ) := by
  obtain ⟨hl,hu⟩ := enclose_log hd
  have hp := Nat.totient_pos.mpr hd
  have l := rounded (-μ d * (lowLog d:ℤ)) d.totient hp
  have h := rounded (-μ d * (highLog d:ℤ)) d.totient hp
  rw [show (scale:ℝ)*term d = (-(μ d:ℝ)*(scale*Real.log d))/d.totient by unfold term;ring]
  have hl' : ((-μ d * (lowLog d:ℤ):ℤ):ℝ) = -(μ d:ℝ)*(lowLog d:ℝ) := by simp
  have hu' : ((-μ d * (highLog d:ℤ):ℤ):ℝ) = -(μ d:ℝ)*(highLog d:ℝ) := by simp
  rw [hl'] at l
  rw [hu'] at h
  by_cases hm : 0 ≤ -μ d
  · have hn : 0 ≤ -(μ d:ℝ) := by exact_mod_cast hm
    simp only [weight,decide_eq_true hm,show (true == false) = false by rfl,
      show (true == true) = true by rfl, Bool.false_eq_true, if_true, if_false, add_zero, Int.cast_add,Int.cast_one]
    exact ⟨l.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hn) (by positivity)),
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hn) (by positivity)).trans h.2⟩
  · have hn : -(μ d:ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hm).le
    simp only [weight,decide_eq_false hm,show (false == false) = true by rfl,
      show (false == true) = false by rfl, Bool.false_eq_true, if_true, if_false, add_zero, Int.cast_add,Int.cast_one]
    exact ⟨h.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hu hn) (by positivity)),
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hl hn) (by positivity)).trans l.2⟩

end Precise
end

-- AtPoint
section
namespace Precise
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
noncomputable def atCut (n x : ℕ) : ℝ :=
  -(∑ d ∈ (Icc 1 x).filter (fun d => Nat.Coprime d n), (μ d:ℝ) * Real.log d / d.totient)
noncomputable def value (n : ℕ) := atCut n (cutoff n)
def tally (u : Bool) (n x : ℕ) : ℤ :=
  ∑ d ∈ (Icc 1 x).filter (fun d => Nat.Coprime d n), weight u d

lemma enclosure (n x : ℕ) :
    (tally false n x:ℝ) ≤ scale * atCut n x ∧ scale * atCut n x ≤ (tally true n x:ℝ) := by
  unfold atCut tally
  rw [← sum_neg_distrib,mul_sum,Int.cast_sum,Int.cast_sum]
  exact ⟨sum_le_sum fun d hd => (weight_spec (mem_Icc.mp (mem_filter.mp hd).1).1).1,
         sum_le_sum fun d hd => (weight_spec (mem_Icc.mp (mem_filter.mp hd).1).1).2⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
lemma at_point :
    cutoff 185074 = 96 ∧ 185074 = 2 * 37 * 41 * 61 ∧
    (110304671613581984720000000 : ℤ) < tally false 185074 96 ∧
    tally true 185074 96 < 110304671613581984722000000 := by
  decide +kernel

theorem location :
    1.10304671613581984720 < value 185074 ∧ value 185074 < 1.10304671613581984722 := by
  obtain ⟨he,_,hl,hu⟩ := at_point
  have l : (110304671613581984720000000:ℝ) < tally false 185074 96 := by exact_mod_cast hl
  have h : (tally true 185074 96:ℝ) < 110304671613581984722000000 := by exact_mod_cast hu
  unfold value
  rw [he]
  obtain ⟨l1,l2⟩ := enclosure 185074 96
  norm_num [scale] at l1 l2
  constructor <;> linarith only [l,h,l1,l2]
end Precise
end

-- FastSmall
section
namespace Precise
open Finset ArithmeticFunction

def pairs : List (ℕ × ℤ) := [
  (1,-33),
  (3,54930614433405484569762252),
  (5,40235947810852509365018976),
  (7,32431835817588555085089206),
  (11,23978952727983705440619431),
  (13,21374577978846139467112391),
  (15,-33850627513777625824950068),
  (17,17707583400351350501559588),
  (19,16357994328702447000050149),
  (21,-25371020314361858304171660),
  (23,14252246436041589503667055),
  (29,12026056535665978668511683),
  (31,11446624014950487486430545),
  (33,-17482537807332401177285952),
  (35,-14813950256205890332108807),
  (37,10030327535122845678800264),
  (39,-15264840192206860114369726),
  (41,9283930166760769509666906),
  (43,8955238370698958151125813),
  (47,8369886090674040406132500),
  (51,-12286955102263518036389942),
  (53,7635176756831003527200900),
  (55,-10018332963081177296656761),
  (57,-11230697966207083753900762),
  (59,7030236972251240432096637),
  (61,6851456440288852081252314),
  (65,-8696640145615910647196351),
  (67,6370746393016615241924350),
  (69,-9622969328630134959550000),
  (71,6089542681487593459042076),
  (73,5958971446039432123739039),
  (77,-7239675703089473081945497),
  (79,5601856221111566018170442),
  (83,5388830009508046248140818),
  (85,-6941642588266119460703587),
  (87,-7974835926168899497461641),
  (89,5100723147422886179906607),
  (91,-6265082647940069501609503),
  (93,-7554332488588759895540686),
  (95,-6324829016111862270291373),
  (97,4765323935941023773038250),
  (101,4615120516841259450884197)]

def item (d : ℕ) := (d, if d.Coprime 2 then weight false d else 0)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma verify_table :
    ((List.range' 1 102).map item).filter (fun v => v.2 != 0) = pairs := by
  decide +kernel

def fourth (n : ℕ) : ℕ :=
  if Nat.ble 194481 n then 21 else
  if Nat.ble 160000 n then 20 else
  if Nat.ble 130321 n then 19 else
  if Nat.ble 104976 n then 18 else
  if Nat.ble 83521 n then 17 else
  if Nat.ble 65536 n then 16 else
  if Nat.ble 50625 n then 15 else 14

lemma fourth_ok {n : ℕ} (lo : 50000 < n) (hi : n < 234256) :
    fourth n = Nat.sqrt (Nat.sqrt n) := by
  have key (a : ℕ) (h : a*a*(a*a) ≤ n)
      (h' : n < (a+1)*(a+1)*((a+1)*(a+1))) : a = Nat.sqrt (Nat.sqrt n) := by
    have hl : a ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h)
    have hu : Nat.sqrt (Nat.sqrt n) < a+1 := Nat.sqrt_lt.mpr (Nat.sqrt_lt.mpr h')
    omega
  unfold fourth
  simp only [Nat.ble_eq]
  split_ifs <;> apply key <;> omega

def applyEntry (n k : ℕ) (v : ℕ × ℤ) : ℤ :=
  if Nat.ble (Nat.mul (Nat.mul v.1 v.1) k) n && Nat.beq (Nat.gcd v.1 n) 1 then v.2 else 0

def total (n : ℕ) : ℤ := (pairs.map (applyEntry n (fourth n))).sum

lemma strip_zero (n k : ℕ) (l : List (ℕ × ℤ)) :
    ((l.filter (fun v => v.2 != 0)).map (applyEntry n k)).sum = (l.map (applyEntry n k)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases he : v.2 = 0
    · have h : applyEntry n k v = 0 := by simp [applyEntry,he]
      simpa [he,h] using ih
    · simp [he,ih]

lemma total_correct (m : ℕ) (lo : 50000 < 2*m) (hi : 2*m < 234256)
    (hd : cutoff (2*m) ≤ 102) :
    total (2*m) = tally false (2*m) (cutoff (2*m)) := by
  have h4 := fourth_ok lo hi
  have hp : 0 < Nat.sqrt (Nat.sqrt (2*m)) :=
    Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hset : (Icc 1 (cutoff (2*m))).filter (fun d => d.Coprime (2*m)) =
      (Icc 1 102).filter (fun d => d ≤ cutoff (2*m) ∧ d.Coprime (2*m)) := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  unfold total tally
  rw [hset, sum_filter, ← verify_table, strip_zero, List.map_map]
  have htab : Icc 1 102 = (List.range' 1 102).toFinset := by
    ext d
    simp only [mem_Icc, List.mem_toFinset,List.mem_range'_1]
    omega
  rw [htab,List.sum_toFinset _ (List.nodup_range' 1)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  change applyEntry (2*m) (fourth (2*m)) (item d) = _
  have hc : d ≤ cutoff (2*m) ↔ d*d*fourth (2*m) ≤ 2*m := by
    rw [h4,cutoff,Nat.le_sqrt,Nat.le_div_iff_mul_le hp]
  simp only [applyEntry,item,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq, ← Nat.coprime_iff_gcd_eq_one, hc]
  by_cases hs : d.Coprime (2*m)
  · simp only [if_pos (Nat.coprime_mul_iff_right.mp hs).1]
    rfl
  · simp [hs]

def floorScore : ℤ := 110400000000000000000000000

def pass (m : ℕ) : Bool :=
  Nat.beq m 92537 || decide (floorScore ≤ total (Nat.mul 2 m))


def unitScore (n k d c : ℕ) : ℕ :=
  if Nat.ble (Nat.mul (Nat.mul d d) k) n && Nat.beq (Nat.gcd d n) 1 then c else 10^26

def scoreNat (n k : ℕ) : ℕ :=
  Nat.add (unitScore n k 1 99999999999999999999999967) (Nat.add (unitScore n k 3 154930614433405484569762252) (Nat.add (unitScore n k 5 140235947810852509365018976) (Nat.add (unitScore n k 7 132431835817588555085089206) (Nat.add (unitScore n k 11 123978952727983705440619431) (Nat.add (unitScore n k 13 121374577978846139467112391) (Nat.add (unitScore n k 15 66149372486222374175049932) (Nat.add (unitScore n k 17 117707583400351350501559588) (Nat.add (unitScore n k 19 116357994328702447000050149) (Nat.add (unitScore n k 21 74628979685638141695828340) (Nat.add (unitScore n k 23 114252246436041589503667055) (Nat.add (unitScore n k 29 112026056535665978668511683) (Nat.add (unitScore n k 31 111446624014950487486430545) (Nat.add (unitScore n k 33 82517462192667598822714048) (Nat.add (unitScore n k 35 85186049743794109667891193) (Nat.add (unitScore n k 37 110030327535122845678800264) (Nat.add (unitScore n k 39 84735159807793139885630274) (Nat.add (unitScore n k 41 109283930166760769509666906) (Nat.add (unitScore n k 43 108955238370698958151125813) (Nat.add (unitScore n k 47 108369886090674040406132500) (Nat.add (unitScore n k 51 87713044897736481963610058) (Nat.add (unitScore n k 53 107635176756831003527200900) (Nat.add (unitScore n k 55 89981667036918822703343239) (Nat.add (unitScore n k 57 88769302033792916246099238) (Nat.add (unitScore n k 59 107030236972251240432096637) (Nat.add (unitScore n k 61 106851456440288852081252314) (Nat.add (unitScore n k 65 91303359854384089352803649) (Nat.add (unitScore n k 67 106370746393016615241924350) (Nat.add (unitScore n k 69 90377030671369865040450000) (Nat.add (unitScore n k 71 106089542681487593459042076) (Nat.add (unitScore n k 73 105958971446039432123739039) (Nat.add (unitScore n k 77 92760324296910526918054503) (Nat.add (unitScore n k 79 105601856221111566018170442) (Nat.add (unitScore n k 83 105388830009508046248140818) (Nat.add (unitScore n k 85 93058357411733880539296413) (Nat.add (unitScore n k 87 92025164073831100502538359) (Nat.add (unitScore n k 89 105100723147422886179906607) (Nat.add (unitScore n k 91 93734917352059930498390497) (Nat.add (unitScore n k 93 92445667511411240104459314) (Nat.add (unitScore n k 95 93675170983888137729708627) (Nat.add (unitScore n k 97 104765323935941023773038250) (Nat.add (unitScore n k 101 104615120516841259450884197) (0))))))))))))))))))))))))))))))))))))))))))

def liftValue (n k : ℕ) (v : ℕ × ℤ) : ℕ :=
  unitScore n k v.1 (v.2+10^26).toNat

lemma sum_score_cons {n k d c b : ℕ} {z : ℤ} {l : List (ℕ × ℤ)}
    (h : (z + 10^26).toNat = c)
    (hb : b = (l.map (liftValue n k)).sum) :
    Nat.add (unitScore n k d c) b = (((d,z)::l).map (liftValue n k)).sum := by
  rw [List.map_cons,List.sum_cons,← h,hb]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
lemma scoreNat_list (n k : ℕ) :
    scoreNat n k = (pairs.map (liftValue n k)).sum := by
  unfold scoreNat pairs
  iterate 42 refine sum_score_cons rfl ?_
  rfl

lemma lift_list (n k : ℕ) (l : List (ℕ × ℤ)) (h : ∀ v ∈ l, -(10^26:ℤ) ≤ v.2) :
    ((l.map (liftValue n k)).sum : ℕ) = (l.length:ℤ)*10^26 + (l.map (applyEntry n k)).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have he : (liftValue n k v : ℤ) = 10^26 + applyEntry n k v := by
      have hv : -(10^26:ℤ) ≤ v.2 := h v (by simp)
      unfold liftValue unitScore applyEntry
      split <;> norm_num <;> omega
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,he,ht,List.length_cons]
    push_cast
    ring

def lightPass (m : ℕ) : Bool :=
  Nat.beq m 92537 || Nat.ble 4310400000000000000000000000
    (scoreNat (Nat.mul 2 m) (fourth (Nat.mul 2 m)))

lemma lightPass_sound (m : ℕ) (h : lightPass m = true) : pass m = true := by
  simp only [lightPass,Bool.or_eq_true,Nat.ble_eq] at h
  simp only [pass,Bool.or_eq_true,decide_eq_true_eq]
  rcases h with he|he
  · exact Or.inl he
  right
  have hl := lift_list (Nat.mul 2 m) (fourth (Nat.mul 2 m)) pairs (by decide +kernel)
  rw [← scoreNat_list] at hl
  rw [show pairs.length = 42 by rfl] at hl
  unfold floorScore total
  norm_num only [Nat.cast_ofNat] at hl
  omega

def group (a k : ℕ) : Bool := (List.range' a k).all lightPass

lemma from_group {a k m : ℕ} (hl : a ≤ m) (hu : m < a+k)
    (h : group a k = true) : pass m = true :=
  lightPass_sound m (List.all_eq_true.mp h m (List.mem_range'_1.mpr ⟨hl,hu⟩))

lemma from_pass {m : ℕ} (lo : 50000 < 2*m) (hi : 2*m < 234256)
    (hd : cutoff (2*m) ≤ 102) (hm : 2*m ≠ 185074)
    (h : pass m = true) : (1.104:ℝ) ≤ value (2*m) := by
  unfold pass at h
  simp only [Bool.or_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
  have hh : floorScore ≤ total (2*m) := h.resolve_left (by omega)
  rw [total_correct m lo hi hd] at hh
  have h1 := (enclosure (2*m) (cutoff (2*m))).1
  have h2 := (Int.cast_le (R:=ℝ)).mpr hh
  norm_num [floorScore,scale] at h1 h2
  unfold value
  linarith only [h1,h2]

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 40000 in
lemma sample : group 92300 512 = true := by decide +kernel
end Precise
end

-- TinyCert
section
namespace Precise
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector0 : group 25001 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector1 : group 25513 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector2 : group 26025 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector3 : group 26537 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector4 : group 27049 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector5 : group 27561 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector6 : group 28073 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector7 : group 28585 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector8 : group 29097 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector9 : group 29609 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector10 : group 30121 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector11 : group 30633 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector12 : group 31145 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector13 : group 31657 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector14 : group 32169 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector15 : group 32681 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector16 : group 33193 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector17 : group 33705 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector18 : group 34217 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector19 : group 34729 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector20 : group 35241 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector21 : group 35753 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector22 : group 36265 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector23 : group 36777 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector24 : group 37289 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector25 : group 37801 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector26 : group 38313 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector27 : group 38825 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector28 : group 39337 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector29 : group 39849 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector30 : group 40361 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector31 : group 40873 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector32 : group 41385 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector33 : group 41897 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector34 : group 42409 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector35 : group 42921 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector36 : group 43433 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector37 : group 43945 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector38 : group 44457 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector39 : group 44969 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector40 : group 45481 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector41 : group 45993 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector42 : group 46505 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector43 : group 47017 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector44 : group 47529 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector45 : group 48041 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector46 : group 48553 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector47 : group 49065 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector48 : group 49577 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector49 : group 50089 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector50 : group 50601 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector51 : group 51113 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector52 : group 51625 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector53 : group 52137 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector54 : group 52649 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector55 : group 53161 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector56 : group 53673 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector57 : group 54185 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector58 : group 54697 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector59 : group 55209 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector60 : group 55721 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector61 : group 56233 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector62 : group 56745 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector63 : group 57257 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector64 : group 57769 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector65 : group 58281 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector66 : group 58793 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector67 : group 59305 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector68 : group 59817 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector69 : group 60329 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector70 : group 60841 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector71 : group 61353 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector72 : group 61865 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector73 : group 62377 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector74 : group 62889 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector75 : group 63401 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector76 : group 63913 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector77 : group 64425 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector78 : group 64937 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector79 : group 65449 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector80 : group 65961 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector81 : group 66473 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector82 : group 66985 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector83 : group 67497 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector84 : group 68009 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector85 : group 68521 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector86 : group 69033 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector87 : group 69545 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector88 : group 70057 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector89 : group 70569 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector90 : group 71081 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector91 : group 71593 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector92 : group 72105 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector93 : group 72617 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector94 : group 73129 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector95 : group 73641 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector96 : group 74153 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector97 : group 74665 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector98 : group 75177 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector99 : group 75689 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector100 : group 76201 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector101 : group 76713 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector102 : group 77225 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector103 : group 77737 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector104 : group 78249 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector105 : group 78761 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector106 : group 79273 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector107 : group 79785 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector108 : group 80297 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector109 : group 80809 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector110 : group 81321 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector111 : group 81833 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector112 : group 82345 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector113 : group 82857 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector114 : group 83369 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector115 : group 83881 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector116 : group 84393 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector117 : group 84905 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector118 : group 85417 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector119 : group 85929 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector120 : group 86441 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector121 : group 86953 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector122 : group 87465 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector123 : group 87977 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector124 : group 88489 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector125 : group 89001 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector126 : group 89513 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector127 : group 90025 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector128 : group 90537 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector129 : group 91049 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector130 : group 91561 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector131 : group 92073 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector132 : group 92585 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector133 : group 93097 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector134 : group 93609 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector135 : group 94121 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector136 : group 94633 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector137 : group 95145 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector138 : group 95657 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector139 : group 96169 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector140 : group 96681 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector141 : group 97193 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector142 : group 97705 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector143 : group 98217 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector144 : group 98729 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector145 : group 99241 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector146 : group 99753 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector147 : group 100265 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector148 : group 100777 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector149 : group 101289 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector150 : group 101801 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector151 : group 102313 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector152 : group 102825 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector153 : group 103337 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector154 : group 103849 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector155 : group 104361 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector156 : group 104873 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector157 : group 105385 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector158 : group 105897 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector159 : group 106409 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector160 : group 106921 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector161 : group 107433 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector162 : group 107945 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector163 : group 108457 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector164 : group 108969 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector165 : group 109481 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector166 : group 109993 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector167 : group 110505 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector168 : group 111017 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector169 : group 111529 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector170 : group 112041 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector171 : group 112553 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector172 : group 113065 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector173 : group 113577 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector174 : group 114089 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector175 : group 114601 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector176 : group 115113 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector177 : group 115625 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector178 : group 116137 512 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem sector179 : group 116649 479 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem tiny (m : ℕ) (lo : 50000 < 2*m) (hi : 2*m < 234256)
    (hd : cutoff (2*m) ≤ 102) (hm : 2*m ≠ 185074) : (1.104:ℝ) ≤ value (2*m) := by
  apply from_pass lo hi hd hm
  by_cases hcut : m < 71081
  · by_cases hcut : m < 48041
    · by_cases hcut : m < 36265
      · by_cases hcut : m < 30633
        · by_cases hcut : m < 27561
          · by_cases hcut : m < 26025
            · by_cases hcut : m < 25513
              · exact from_group (a:=25001) (k:=512) (by omega) (by omega) sector0
              · exact from_group (a:=25513) (k:=512) (by omega) (by omega) sector1
            · by_cases hcut : m < 26537
              · exact from_group (a:=26025) (k:=512) (by omega) (by omega) sector2
              · by_cases hcut : m < 27049
                · exact from_group (a:=26537) (k:=512) (by omega) (by omega) sector3
                · exact from_group (a:=27049) (k:=512) (by omega) (by omega) sector4
          · by_cases hcut : m < 29097
            · by_cases hcut : m < 28073
              · exact from_group (a:=27561) (k:=512) (by omega) (by omega) sector5
              · by_cases hcut : m < 28585
                · exact from_group (a:=28073) (k:=512) (by omega) (by omega) sector6
                · exact from_group (a:=28585) (k:=512) (by omega) (by omega) sector7
            · by_cases hcut : m < 29609
              · exact from_group (a:=29097) (k:=512) (by omega) (by omega) sector8
              · by_cases hcut : m < 30121
                · exact from_group (a:=29609) (k:=512) (by omega) (by omega) sector9
                · exact from_group (a:=30121) (k:=512) (by omega) (by omega) sector10
        · by_cases hcut : m < 33193
          · by_cases hcut : m < 31657
            · by_cases hcut : m < 31145
              · exact from_group (a:=30633) (k:=512) (by omega) (by omega) sector11
              · exact from_group (a:=31145) (k:=512) (by omega) (by omega) sector12
            · by_cases hcut : m < 32169
              · exact from_group (a:=31657) (k:=512) (by omega) (by omega) sector13
              · by_cases hcut : m < 32681
                · exact from_group (a:=32169) (k:=512) (by omega) (by omega) sector14
                · exact from_group (a:=32681) (k:=512) (by omega) (by omega) sector15
          · by_cases hcut : m < 34729
            · by_cases hcut : m < 33705
              · exact from_group (a:=33193) (k:=512) (by omega) (by omega) sector16
              · by_cases hcut : m < 34217
                · exact from_group (a:=33705) (k:=512) (by omega) (by omega) sector17
                · exact from_group (a:=34217) (k:=512) (by omega) (by omega) sector18
            · by_cases hcut : m < 35241
              · exact from_group (a:=34729) (k:=512) (by omega) (by omega) sector19
              · by_cases hcut : m < 35753
                · exact from_group (a:=35241) (k:=512) (by omega) (by omega) sector20
                · exact from_group (a:=35753) (k:=512) (by omega) (by omega) sector21
      · by_cases hcut : m < 41897
        · by_cases hcut : m < 38825
          · by_cases hcut : m < 37289
            · by_cases hcut : m < 36777
              · exact from_group (a:=36265) (k:=512) (by omega) (by omega) sector22
              · exact from_group (a:=36777) (k:=512) (by omega) (by omega) sector23
            · by_cases hcut : m < 37801
              · exact from_group (a:=37289) (k:=512) (by omega) (by omega) sector24
              · by_cases hcut : m < 38313
                · exact from_group (a:=37801) (k:=512) (by omega) (by omega) sector25
                · exact from_group (a:=38313) (k:=512) (by omega) (by omega) sector26
          · by_cases hcut : m < 40361
            · by_cases hcut : m < 39337
              · exact from_group (a:=38825) (k:=512) (by omega) (by omega) sector27
              · by_cases hcut : m < 39849
                · exact from_group (a:=39337) (k:=512) (by omega) (by omega) sector28
                · exact from_group (a:=39849) (k:=512) (by omega) (by omega) sector29
            · by_cases hcut : m < 40873
              · exact from_group (a:=40361) (k:=512) (by omega) (by omega) sector30
              · by_cases hcut : m < 41385
                · exact from_group (a:=40873) (k:=512) (by omega) (by omega) sector31
                · exact from_group (a:=41385) (k:=512) (by omega) (by omega) sector32
        · by_cases hcut : m < 44969
          · by_cases hcut : m < 43433
            · by_cases hcut : m < 42409
              · exact from_group (a:=41897) (k:=512) (by omega) (by omega) sector33
              · by_cases hcut : m < 42921
                · exact from_group (a:=42409) (k:=512) (by omega) (by omega) sector34
                · exact from_group (a:=42921) (k:=512) (by omega) (by omega) sector35
            · by_cases hcut : m < 43945
              · exact from_group (a:=43433) (k:=512) (by omega) (by omega) sector36
              · by_cases hcut : m < 44457
                · exact from_group (a:=43945) (k:=512) (by omega) (by omega) sector37
                · exact from_group (a:=44457) (k:=512) (by omega) (by omega) sector38
          · by_cases hcut : m < 46505
            · by_cases hcut : m < 45481
              · exact from_group (a:=44969) (k:=512) (by omega) (by omega) sector39
              · by_cases hcut : m < 45993
                · exact from_group (a:=45481) (k:=512) (by omega) (by omega) sector40
                · exact from_group (a:=45993) (k:=512) (by omega) (by omega) sector41
            · by_cases hcut : m < 47017
              · exact from_group (a:=46505) (k:=512) (by omega) (by omega) sector42
              · by_cases hcut : m < 47529
                · exact from_group (a:=47017) (k:=512) (by omega) (by omega) sector43
                · exact from_group (a:=47529) (k:=512) (by omega) (by omega) sector44
    · by_cases hcut : m < 59305
      · by_cases hcut : m < 53673
        · by_cases hcut : m < 50601
          · by_cases hcut : m < 49065
            · by_cases hcut : m < 48553
              · exact from_group (a:=48041) (k:=512) (by omega) (by omega) sector45
              · exact from_group (a:=48553) (k:=512) (by omega) (by omega) sector46
            · by_cases hcut : m < 49577
              · exact from_group (a:=49065) (k:=512) (by omega) (by omega) sector47
              · by_cases hcut : m < 50089
                · exact from_group (a:=49577) (k:=512) (by omega) (by omega) sector48
                · exact from_group (a:=50089) (k:=512) (by omega) (by omega) sector49
          · by_cases hcut : m < 52137
            · by_cases hcut : m < 51113
              · exact from_group (a:=50601) (k:=512) (by omega) (by omega) sector50
              · by_cases hcut : m < 51625
                · exact from_group (a:=51113) (k:=512) (by omega) (by omega) sector51
                · exact from_group (a:=51625) (k:=512) (by omega) (by omega) sector52
            · by_cases hcut : m < 52649
              · exact from_group (a:=52137) (k:=512) (by omega) (by omega) sector53
              · by_cases hcut : m < 53161
                · exact from_group (a:=52649) (k:=512) (by omega) (by omega) sector54
                · exact from_group (a:=53161) (k:=512) (by omega) (by omega) sector55
        · by_cases hcut : m < 56233
          · by_cases hcut : m < 54697
            · by_cases hcut : m < 54185
              · exact from_group (a:=53673) (k:=512) (by omega) (by omega) sector56
              · exact from_group (a:=54185) (k:=512) (by omega) (by omega) sector57
            · by_cases hcut : m < 55209
              · exact from_group (a:=54697) (k:=512) (by omega) (by omega) sector58
              · by_cases hcut : m < 55721
                · exact from_group (a:=55209) (k:=512) (by omega) (by omega) sector59
                · exact from_group (a:=55721) (k:=512) (by omega) (by omega) sector60
          · by_cases hcut : m < 57769
            · by_cases hcut : m < 56745
              · exact from_group (a:=56233) (k:=512) (by omega) (by omega) sector61
              · by_cases hcut : m < 57257
                · exact from_group (a:=56745) (k:=512) (by omega) (by omega) sector62
                · exact from_group (a:=57257) (k:=512) (by omega) (by omega) sector63
            · by_cases hcut : m < 58281
              · exact from_group (a:=57769) (k:=512) (by omega) (by omega) sector64
              · by_cases hcut : m < 58793
                · exact from_group (a:=58281) (k:=512) (by omega) (by omega) sector65
                · exact from_group (a:=58793) (k:=512) (by omega) (by omega) sector66
      · by_cases hcut : m < 64937
        · by_cases hcut : m < 61865
          · by_cases hcut : m < 60329
            · by_cases hcut : m < 59817
              · exact from_group (a:=59305) (k:=512) (by omega) (by omega) sector67
              · exact from_group (a:=59817) (k:=512) (by omega) (by omega) sector68
            · by_cases hcut : m < 60841
              · exact from_group (a:=60329) (k:=512) (by omega) (by omega) sector69
              · by_cases hcut : m < 61353
                · exact from_group (a:=60841) (k:=512) (by omega) (by omega) sector70
                · exact from_group (a:=61353) (k:=512) (by omega) (by omega) sector71
          · by_cases hcut : m < 63401
            · by_cases hcut : m < 62377
              · exact from_group (a:=61865) (k:=512) (by omega) (by omega) sector72
              · by_cases hcut : m < 62889
                · exact from_group (a:=62377) (k:=512) (by omega) (by omega) sector73
                · exact from_group (a:=62889) (k:=512) (by omega) (by omega) sector74
            · by_cases hcut : m < 63913
              · exact from_group (a:=63401) (k:=512) (by omega) (by omega) sector75
              · by_cases hcut : m < 64425
                · exact from_group (a:=63913) (k:=512) (by omega) (by omega) sector76
                · exact from_group (a:=64425) (k:=512) (by omega) (by omega) sector77
        · by_cases hcut : m < 68009
          · by_cases hcut : m < 66473
            · by_cases hcut : m < 65449
              · exact from_group (a:=64937) (k:=512) (by omega) (by omega) sector78
              · by_cases hcut : m < 65961
                · exact from_group (a:=65449) (k:=512) (by omega) (by omega) sector79
                · exact from_group (a:=65961) (k:=512) (by omega) (by omega) sector80
            · by_cases hcut : m < 66985
              · exact from_group (a:=66473) (k:=512) (by omega) (by omega) sector81
              · by_cases hcut : m < 67497
                · exact from_group (a:=66985) (k:=512) (by omega) (by omega) sector82
                · exact from_group (a:=67497) (k:=512) (by omega) (by omega) sector83
          · by_cases hcut : m < 69545
            · by_cases hcut : m < 68521
              · exact from_group (a:=68009) (k:=512) (by omega) (by omega) sector84
              · by_cases hcut : m < 69033
                · exact from_group (a:=68521) (k:=512) (by omega) (by omega) sector85
                · exact from_group (a:=69033) (k:=512) (by omega) (by omega) sector86
            · by_cases hcut : m < 70057
              · exact from_group (a:=69545) (k:=512) (by omega) (by omega) sector87
              · by_cases hcut : m < 70569
                · exact from_group (a:=70057) (k:=512) (by omega) (by omega) sector88
                · exact from_group (a:=70569) (k:=512) (by omega) (by omega) sector89
  · by_cases hcut : m < 94121
    · by_cases hcut : m < 82345
      · by_cases hcut : m < 76713
        · by_cases hcut : m < 73641
          · by_cases hcut : m < 72105
            · by_cases hcut : m < 71593
              · exact from_group (a:=71081) (k:=512) (by omega) (by omega) sector90
              · exact from_group (a:=71593) (k:=512) (by omega) (by omega) sector91
            · by_cases hcut : m < 72617
              · exact from_group (a:=72105) (k:=512) (by omega) (by omega) sector92
              · by_cases hcut : m < 73129
                · exact from_group (a:=72617) (k:=512) (by omega) (by omega) sector93
                · exact from_group (a:=73129) (k:=512) (by omega) (by omega) sector94
          · by_cases hcut : m < 75177
            · by_cases hcut : m < 74153
              · exact from_group (a:=73641) (k:=512) (by omega) (by omega) sector95
              · by_cases hcut : m < 74665
                · exact from_group (a:=74153) (k:=512) (by omega) (by omega) sector96
                · exact from_group (a:=74665) (k:=512) (by omega) (by omega) sector97
            · by_cases hcut : m < 75689
              · exact from_group (a:=75177) (k:=512) (by omega) (by omega) sector98
              · by_cases hcut : m < 76201
                · exact from_group (a:=75689) (k:=512) (by omega) (by omega) sector99
                · exact from_group (a:=76201) (k:=512) (by omega) (by omega) sector100
        · by_cases hcut : m < 79273
          · by_cases hcut : m < 77737
            · by_cases hcut : m < 77225
              · exact from_group (a:=76713) (k:=512) (by omega) (by omega) sector101
              · exact from_group (a:=77225) (k:=512) (by omega) (by omega) sector102
            · by_cases hcut : m < 78249
              · exact from_group (a:=77737) (k:=512) (by omega) (by omega) sector103
              · by_cases hcut : m < 78761
                · exact from_group (a:=78249) (k:=512) (by omega) (by omega) sector104
                · exact from_group (a:=78761) (k:=512) (by omega) (by omega) sector105
          · by_cases hcut : m < 80809
            · by_cases hcut : m < 79785
              · exact from_group (a:=79273) (k:=512) (by omega) (by omega) sector106
              · by_cases hcut : m < 80297
                · exact from_group (a:=79785) (k:=512) (by omega) (by omega) sector107
                · exact from_group (a:=80297) (k:=512) (by omega) (by omega) sector108
            · by_cases hcut : m < 81321
              · exact from_group (a:=80809) (k:=512) (by omega) (by omega) sector109
              · by_cases hcut : m < 81833
                · exact from_group (a:=81321) (k:=512) (by omega) (by omega) sector110
                · exact from_group (a:=81833) (k:=512) (by omega) (by omega) sector111
      · by_cases hcut : m < 87977
        · by_cases hcut : m < 84905
          · by_cases hcut : m < 83369
            · by_cases hcut : m < 82857
              · exact from_group (a:=82345) (k:=512) (by omega) (by omega) sector112
              · exact from_group (a:=82857) (k:=512) (by omega) (by omega) sector113
            · by_cases hcut : m < 83881
              · exact from_group (a:=83369) (k:=512) (by omega) (by omega) sector114
              · by_cases hcut : m < 84393
                · exact from_group (a:=83881) (k:=512) (by omega) (by omega) sector115
                · exact from_group (a:=84393) (k:=512) (by omega) (by omega) sector116
          · by_cases hcut : m < 86441
            · by_cases hcut : m < 85417
              · exact from_group (a:=84905) (k:=512) (by omega) (by omega) sector117
              · by_cases hcut : m < 85929
                · exact from_group (a:=85417) (k:=512) (by omega) (by omega) sector118
                · exact from_group (a:=85929) (k:=512) (by omega) (by omega) sector119
            · by_cases hcut : m < 86953
              · exact from_group (a:=86441) (k:=512) (by omega) (by omega) sector120
              · by_cases hcut : m < 87465
                · exact from_group (a:=86953) (k:=512) (by omega) (by omega) sector121
                · exact from_group (a:=87465) (k:=512) (by omega) (by omega) sector122
        · by_cases hcut : m < 91049
          · by_cases hcut : m < 89513
            · by_cases hcut : m < 88489
              · exact from_group (a:=87977) (k:=512) (by omega) (by omega) sector123
              · by_cases hcut : m < 89001
                · exact from_group (a:=88489) (k:=512) (by omega) (by omega) sector124
                · exact from_group (a:=89001) (k:=512) (by omega) (by omega) sector125
            · by_cases hcut : m < 90025
              · exact from_group (a:=89513) (k:=512) (by omega) (by omega) sector126
              · by_cases hcut : m < 90537
                · exact from_group (a:=90025) (k:=512) (by omega) (by omega) sector127
                · exact from_group (a:=90537) (k:=512) (by omega) (by omega) sector128
          · by_cases hcut : m < 92585
            · by_cases hcut : m < 91561
              · exact from_group (a:=91049) (k:=512) (by omega) (by omega) sector129
              · by_cases hcut : m < 92073
                · exact from_group (a:=91561) (k:=512) (by omega) (by omega) sector130
                · exact from_group (a:=92073) (k:=512) (by omega) (by omega) sector131
            · by_cases hcut : m < 93097
              · exact from_group (a:=92585) (k:=512) (by omega) (by omega) sector132
              · by_cases hcut : m < 93609
                · exact from_group (a:=93097) (k:=512) (by omega) (by omega) sector133
                · exact from_group (a:=93609) (k:=512) (by omega) (by omega) sector134
    · by_cases hcut : m < 105385
      · by_cases hcut : m < 99753
        · by_cases hcut : m < 96681
          · by_cases hcut : m < 95145
            · by_cases hcut : m < 94633
              · exact from_group (a:=94121) (k:=512) (by omega) (by omega) sector135
              · exact from_group (a:=94633) (k:=512) (by omega) (by omega) sector136
            · by_cases hcut : m < 95657
              · exact from_group (a:=95145) (k:=512) (by omega) (by omega) sector137
              · by_cases hcut : m < 96169
                · exact from_group (a:=95657) (k:=512) (by omega) (by omega) sector138
                · exact from_group (a:=96169) (k:=512) (by omega) (by omega) sector139
          · by_cases hcut : m < 98217
            · by_cases hcut : m < 97193
              · exact from_group (a:=96681) (k:=512) (by omega) (by omega) sector140
              · by_cases hcut : m < 97705
                · exact from_group (a:=97193) (k:=512) (by omega) (by omega) sector141
                · exact from_group (a:=97705) (k:=512) (by omega) (by omega) sector142
            · by_cases hcut : m < 98729
              · exact from_group (a:=98217) (k:=512) (by omega) (by omega) sector143
              · by_cases hcut : m < 99241
                · exact from_group (a:=98729) (k:=512) (by omega) (by omega) sector144
                · exact from_group (a:=99241) (k:=512) (by omega) (by omega) sector145
        · by_cases hcut : m < 102313
          · by_cases hcut : m < 100777
            · by_cases hcut : m < 100265
              · exact from_group (a:=99753) (k:=512) (by omega) (by omega) sector146
              · exact from_group (a:=100265) (k:=512) (by omega) (by omega) sector147
            · by_cases hcut : m < 101289
              · exact from_group (a:=100777) (k:=512) (by omega) (by omega) sector148
              · by_cases hcut : m < 101801
                · exact from_group (a:=101289) (k:=512) (by omega) (by omega) sector149
                · exact from_group (a:=101801) (k:=512) (by omega) (by omega) sector150
          · by_cases hcut : m < 103849
            · by_cases hcut : m < 102825
              · exact from_group (a:=102313) (k:=512) (by omega) (by omega) sector151
              · by_cases hcut : m < 103337
                · exact from_group (a:=102825) (k:=512) (by omega) (by omega) sector152
                · exact from_group (a:=103337) (k:=512) (by omega) (by omega) sector153
            · by_cases hcut : m < 104361
              · exact from_group (a:=103849) (k:=512) (by omega) (by omega) sector154
              · by_cases hcut : m < 104873
                · exact from_group (a:=104361) (k:=512) (by omega) (by omega) sector155
                · exact from_group (a:=104873) (k:=512) (by omega) (by omega) sector156
      · by_cases hcut : m < 111017
        · by_cases hcut : m < 107945
          · by_cases hcut : m < 106409
            · by_cases hcut : m < 105897
              · exact from_group (a:=105385) (k:=512) (by omega) (by omega) sector157
              · exact from_group (a:=105897) (k:=512) (by omega) (by omega) sector158
            · by_cases hcut : m < 106921
              · exact from_group (a:=106409) (k:=512) (by omega) (by omega) sector159
              · by_cases hcut : m < 107433
                · exact from_group (a:=106921) (k:=512) (by omega) (by omega) sector160
                · exact from_group (a:=107433) (k:=512) (by omega) (by omega) sector161
          · by_cases hcut : m < 109481
            · by_cases hcut : m < 108457
              · exact from_group (a:=107945) (k:=512) (by omega) (by omega) sector162
              · by_cases hcut : m < 108969
                · exact from_group (a:=108457) (k:=512) (by omega) (by omega) sector163
                · exact from_group (a:=108969) (k:=512) (by omega) (by omega) sector164
            · by_cases hcut : m < 109993
              · exact from_group (a:=109481) (k:=512) (by omega) (by omega) sector165
              · by_cases hcut : m < 110505
                · exact from_group (a:=109993) (k:=512) (by omega) (by omega) sector166
                · exact from_group (a:=110505) (k:=512) (by omega) (by omega) sector167
        · by_cases hcut : m < 114089
          · by_cases hcut : m < 112553
            · by_cases hcut : m < 111529
              · exact from_group (a:=111017) (k:=512) (by omega) (by omega) sector168
              · by_cases hcut : m < 112041
                · exact from_group (a:=111529) (k:=512) (by omega) (by omega) sector169
                · exact from_group (a:=112041) (k:=512) (by omega) (by omega) sector170
            · by_cases hcut : m < 113065
              · exact from_group (a:=112553) (k:=512) (by omega) (by omega) sector171
              · by_cases hcut : m < 113577
                · exact from_group (a:=113065) (k:=512) (by omega) (by omega) sector172
                · exact from_group (a:=113577) (k:=512) (by omega) (by omega) sector173
          · by_cases hcut : m < 115625
            · by_cases hcut : m < 114601
              · exact from_group (a:=114089) (k:=512) (by omega) (by omega) sector174
              · by_cases hcut : m < 115113
                · exact from_group (a:=114601) (k:=512) (by omega) (by omega) sector175
                · exact from_group (a:=115113) (k:=512) (by omega) (by omega) sector176
            · by_cases hcut : m < 116137
              · exact from_group (a:=115625) (k:=512) (by omega) (by omega) sector177
              · by_cases hcut : m < 116649
                · exact from_group (a:=116137) (k:=512) (by omega) (by omega) sector178
                · exact from_group (a:=116649) (k:=479) (by omega) (by omega) sector179
end Precise
end

-- Smooth
section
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
end

-- Convolve
section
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

noncomputable def go (j : ℕ) : ℝ := if j.Coprime 2 then g j else 0
noncomputable def Mo (y : ℝ) : ℝ := ∑ j ∈ Ioc 0 ⌊y⌋₊, go j
noncomputable def Vo (y : ℝ) : ℝ := ∑ j ∈ Ioc 0 ⌊y⌋₊, go j * Real.log (y/j)

lemma even_step (j : ℕ) : g (2*j) = -go j / 2 := by
  have hp := Nat.prime_two
  by_cases hd : 2 ∣ j
  · have hz : μ (2*j) = 0 := by
      by_contra hn
      have hc := Nat.coprime_of_squarefree_mul (moebius_ne_zero_iff_squarefree.mp hn)
      exact hp.coprime_iff_not_dvd.mp hc hd
    have hj : ¬ j.Coprime 2 := fun h => hp.coprime_iff_not_dvd.mp h.symm hd
    simp [g,go,hj,hz]
  · have hc := hp.coprime_iff_not_dvd.mpr hd
    simp only [go, if_pos hc.symm,g, isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime hp, Int.cast_mul,Int.cast_neg,Int.cast_one,Nat.cast_mul,
      Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
    ring

lemma odd_sum (f : ℕ → ℝ) (y : ℝ) :
    (∑ j ∈ Ioc 0 ⌊y⌋₊, go j * f j) =
      (∑ j ∈ Ioc 0 ⌊y⌋₊, g j * f j) +
        (∑ j ∈ Ioc 0 ⌊y/2⌋₊, go j * f (2*j))/2 := by
  have hp := Nat.prime_two
  have hbij : (∑ j ∈ Ioc 0 ⌊y/2⌋₊, g (2*j) * f (2*j)) =
      ∑ j ∈ (Ioc 0 ⌊y⌋₊).filter (fun j => 2 ∣ j), g j * f j := by
    rw [show ⌊y/2⌋₊ = ⌊y⌋₊/2 by simpa using Nat.floor_div_natCast y 2]
    refine sum_bij (fun j _ => 2*j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      obtain ⟨hj,h⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj,
        by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp h⟩, dvd_mul_right 2 j⟩
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro j hj
      obtain ⟨hj,hd⟩ := mem_filter.mp hj
      obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
      exact ⟨j/2, mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hp.pos,
        Nat.div_le_div_right hu⟩, Nat.mul_div_cancel' hd⟩
  have h : (∑ j ∈ Ioc 0 ⌊y/2⌋₊, go j * f (2*j))/2 =
      -(∑ j ∈ (Ioc 0 ⌊y⌋₊).filter (fun j => 2 ∣ j), g j * f j) := by
    rw [← hbij, sum_over, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [even_step]
    ring
  rw [h, ← sub_eq_add_neg, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hi : j.Coprime 2 ↔ ¬ 2 ∣ j := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  by_cases hd : 2 ∣ j <;> simp [go,hi,hd]

lemma Mo_step (y : ℝ) : Mo y = M y + Mo (y/2) / 2 := by
  simpa only [Mo,M,mul_one] using odd_sum (fun _ => 1) y

lemma Vo_step (y : ℝ) : Vo y = V y + Vo (y/2) / 2 := by
  unfold Vo V
  rw [odd_sum]
  simp only [Nat.cast_mul,Nat.cast_ofNat, div_div]
end MainWeight
end

-- Envelopes
section
namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def Small : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 11814 →
    |M k| * Real.sqrt ((k:ℝ) + 1) ≤ 1.42 ∧
    |Mo k| * Real.sqrt ((k:ℝ) + 1) ≤ 1.74 ∧
    (∑ i ∈ Ioc 0 k, |M i|) + 1 ≤ 2 * Real.sqrt k

def Limit (D : ℕ) : Prop :=
  ∀ y : ℝ, 11815 ≤ y → y ≤ D → |M y| ≤ 0.03 / Real.log y

lemma upper_M {D : ℕ} (u : Limit D) {y : ℝ} (hl : 11815 ≤ y) (hy : y ≤ D) :
    |M y| ≤ 0.0033 ∧ |M y| * Real.log y ≤ 0.03 := by
  have h : Real.log (10^4) ≤ Real.log y :=
    Real.log_le_log (by norm_num) (by linarith only [hl])
  rw [Real.log_pow, Real.log_ten_eq] at h
  norm_num at h
  have hlog : 9.1 ≤ Real.log y :=
    by linarith only [h, Real.log_two_gt_d9,Real.log_five_gt_d9]
  have m := (le_div_iff₀ (by linarith : 0 < Real.log y)).mp (u y hl hy)
  exact ⟨by nlinarith only [m, mul_le_mul_of_nonneg_left hlog (abs_nonneg (M y))],m⟩

lemma short_m (s : Small) {y : ℝ} (hy : 1 ≤ y) (hu : y < 11815) :
    |M y| ≤ 1.42 / Real.sqrt y ∧ |Mo y| ≤ 1.74 / Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have hk : ⌊y⌋₊ < 11815 := (Nat.floor_lt hy0.le).mpr (by exact_mod_cast hu)
  obtain ⟨h,ho,_⟩ := s ⌊y⌋₊ (Nat.floor_pos.mpr hy) (by omega)
  simp only [M,Mo,Nat.floor_natCast] at h ho
  have he := Real.sqrt_le_sqrt (Nat.lt_floor_add_one y).le
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hy0),le_div_iff₀ (Real.sqrt_pos.mpr hy0)]
  exact ⟨(mul_le_mul_of_nonneg_left he (abs_nonneg (M y))).trans h,
    (mul_le_mul_of_nonneg_left he (abs_nonneg (Mo y))).trans ho⟩

lemma upper_V (s : Small) {D : ℕ} (u : Limit D) {y : ℝ} (hl : 1 ≤ y) (hy : y ≤ D) :
    |V y - 1| ≤ 0.0033 + 2 / Real.sqrt y := by
  have hy' : 0 < y := by linarith
  let k := min ⌊y⌋₊ 11814
  have hk : 1 ≤ k := le_min (Nat.floor_pos.mpr hl) (by decide)
  have hky : (k:ℝ) ≤ y :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy'.le)
  have h1 := (s k hk (min_le_right _ _)).2.2
  have h2 : (∑ i ∈ Ioc 0 ⌊y⌋₊, |M i|) ≤
      ∑ i ∈ Ioc 0 ⌊y⌋₊, ((if i ≤ 11814 then |M i| else 0) + 0.0033) := by
    refine sum_le_sum fun i hi => ?_
    split_ifs with h
    · linarith
    · have hil : 11815 ≤ (i:ℝ) := by exact_mod_cast (by omega : 11815 ≤ i)
      have hiu : (i:ℝ) ≤ y := (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans (Nat.floor_le hy'.le)
      simpa using (upper_M u hil (hiu.trans hy)).1
  have he : (Ioc 0 ⌊y⌋₊).filter (fun i => i ≤ 11814) = Ioc 0 k := by
    ext i
    simp [k, and_assoc]
  rw [sum_add_distrib,← sum_filter,he,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at h2
  refine (smooth_bound hl).trans ?_
  rw [div_le_iff₀ hy',add_mul, show 2 / Real.sqrt y * y = 2 * Real.sqrt y by
    field_simp; rw [Real.sq_sqrt hy'.le]]
  linarith only [h1,h2,Real.sqrt_le_sqrt hky, Nat.floor_le hy'.le]

lemma even_div {y : ℝ} (hy : 0 < y) (c : ℝ) (hc : 0 ≤ c) :
    c / Real.sqrt (y/2) / 2 ≤ 0.708 * c / Real.sqrt y := by
  rw [Real.sqrt_div hy.le,div_div_eq_mul_div]
  have h : Real.sqrt 2 ≤ 1.416 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h hc]

lemma odd_control (s : Small) {D : ℕ} (u : Limit D) {y : ℝ} (hl : 1 ≤ y) (hy : y ≤ D) :
    |Mo y| ≤ 0.0066 + 1.74 / Real.sqrt y ∧
    |Mo y| * Real.log y ≤ 0.0646 + 1.74 / Real.sqrt y * Real.log y ∧
    |Vo y - 2| ≤ 0.0066 + 6.9 / Real.sqrt y := by
  suffices h : ∀ (k : ℕ) (y : ℝ), ⌊y⌋₊ = k → 1 ≤ y → y ≤ D →
      |Mo y| ≤ 0.0066 + 1.74 / Real.sqrt y ∧
      |Mo y| * Real.log y ≤ 0.0646 + 1.74 / Real.sqrt y * Real.log y ∧
      |Vo y - 2| ≤ 0.0066 + 6.9 / Real.sqrt y from h _ y rfl hl hy
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hk hx hxD
    have hx0 : 0 < x := by linarith
    have hxlog := Real.log_nonneg hx
    have hs := Real.sqrt_pos.mpr hx0
    have h2 : ⌊x/2⌋₊ < k := by
      rw [show ⌊x/2⌋₊ = ⌊x⌋₊/2 by simpa using Nat.floor_div_natCast x 2,← hk]
      exact Nat.div_lt_self (Nat.floor_pos.mpr hx) (by decide)
    have mid : |Mo x| ≤ 0.0066 + 1.74 / Real.sqrt x ∧
        |Mo x| * Real.log x ≤ 0.0646 + 1.74 / Real.sqrt x * Real.log x := by
      by_cases hi : x < 11815
      · have ho := (short_m s hx hi).2
        exact ⟨by linarith only [ho],by linarith only [mul_le_mul_of_nonneg_right ho hxlog]⟩
      obtain ⟨hm,hm'⟩ := upper_M u (le_of_not_gt hi) hxD
      obtain ⟨hp,hp',_⟩ := ih _ h2 (x/2) rfl (by linarith) (by linarith)
      have h : |Mo x| ≤ |M x| + |Mo (x/2)| / 2 := by
        rw [Mo_step x]
        simpa only [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] using abs_add_le (M x) (Mo (x/2)/2)
      have he : 1.74 / Real.sqrt (x/2) / 2 ≤ 1.74 / Real.sqrt x :=
        (even_div hx0 1.74 (by norm_num)).trans (by gcongr; norm_num)
      constructor
      · linarith only [h,hm,hp,he]
      rw [Real.log_div hx0.ne' (by norm_num)] at hp'
      have hmul := mul_le_mul_of_nonneg_right hp (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      linarith only [hm', Real.log_two_lt_d9, hp', hmul,
        mul_le_mul_of_nonneg_right he hxlog, mul_le_mul_of_nonneg_right h hxlog]
    refine ⟨mid.1, mid.2, ?_⟩
    have hprev : |Vo (x/2)-2| ≤ 0.0066 + 6.9 / Real.sqrt (x/2) := by
      by_cases he : 1 ≤ x/2
      · exact (ih _ h2 (x/2) rfl he (by linarith)).2.2
      have hz : Vo (x/2) = 0 := by
        unfold Vo
        rw [Nat.floor_eq_zero.mpr (lt_of_not_ge he)]
        simp
      have hh : Real.sqrt (x/2) ≤ 1 := by simpa using Real.sqrt_le_sqrt (lt_of_not_ge he).le
      have hhi : 6.9 ≤ 6.9 / Real.sqrt (x/2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [hz,zero_sub,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    have he : 2 / Real.sqrt x + 6.9 / Real.sqrt (x/2) / 2 ≤ 6.9 / Real.sqrt x := by
      refine (add_le_add le_rfl (even_div hx0 6.9 (by norm_num))).trans ?_
      rw [← add_div]
      gcongr
      norm_num
    rw [Vo_step x, show V x + Vo (x/2)/2 - 2 = (V x-1) + (Vo (x/2)-2)/2 by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [he,hprev,upper_V s u hx hxD]
end MainWeight
end

-- Micro
section
namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Short

def inc (n : ℕ) := Int.ediv (Int.mul 1000000000 (μ n)) (Int.ofNat n)
def incO (n : ℕ) := if n % 2 = 1 then inc n else 0
def bound (i : ℕ) (p : ℤ) : ℕ := Nat.add p.natAbs i

def scan (a b : ℤ) (c : ℕ) : ℕ → ℕ → ℤ → ℤ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℤ → ℤ → ℕ → Bool)
  (fun _ p q s => decide (p = a) && decide (q = b) && decide (s = c))
  (fun _ f i p q s =>
    let u := Int.add p (inc i)
    let v := Int.add q (incO i)
    let t := Nat.add s (bound i u)
    Nat.ble ((bound i u)^2 * (i+1)) (1420000000^2) &&
    Nat.ble ((bound i v)^2 * (i+1)) (1740000000^2) &&
    Nat.ble (t^2) (2000000000^2 * i) &&
    f (Nat.add i 1) u v t)

def covers (i : ℕ) (p : ℤ) (z : ℝ) : Prop :=
  (p:ℝ) ≤ 1000000000 * z ∧ 1000000000 * z ≤ (p:ℝ) + i

lemma inc_spec (n : ℕ) (hn : 0 < n) :
    covers 1 (inc n) (g n) ∧ covers 1 (incO n) (go n) := by
  have hp : (0:ℤ) < n := by exact_mod_cast hn
  have hp' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Int.emod_add_mul_ediv (1000000000 * μ n) (n:ℤ)
  have h2 := Int.emod_lt_of_pos (1000000000 * μ n) hp
  have h3 := Int.emod_nonneg (1000000000 * μ n) hp.ne'
  have h : covers 1 (inc n) (g n) := by
    change (((1000000000 * μ n) / (n:ℤ) : ℤ) : ℝ) ≤ 1000000000 * ((μ n:ℝ)/n) ∧
      1000000000 * ((μ n:ℝ)/n) ≤ (((1000000000 * μ n) / (n:ℤ) : ℤ) : ℝ) + ((1:ℕ):ℝ)
    rw [← mul_div_assoc, le_div_iff₀ hp',div_le_iff₀ hp',Nat.cast_one]
    constructor
    · exact_mod_cast (show (1000000000 * μ n / (n:ℤ)) * n ≤ 1000000000 * μ n by
        nlinarith only [h1,h3])
    · exact_mod_cast (show 1000000000 * μ n ≤ (1000000000 * μ n / (n:ℤ) + 1) * n by
        nlinarith only [h1,h2])
  refine ⟨h,?_⟩
  unfold incO go
  simp only [Nat.coprime_two_right, Nat.odd_iff]
  split
  · exact h
  · simp [covers]

lemma plus {i : ℕ} {p r : ℤ} {x y : ℝ} (h : covers i p x) (h' : covers 1 r y) :
    covers (i+1) (p+r) (x+y) := by
  unfold covers at *
  push_cast at *
  constructor <;> linarith

lemma major {i : ℕ} {p : ℤ} {x : ℝ} (h : covers i p x) :
    1000000000 * |x| ≤ (bound i p:ℝ) := by
  have hb : (bound i p:ℝ) = |(p:ℝ)| + i := by
    change ((p.natAbs+i:ℕ):ℝ) = _
    rw [Nat.cast_add,← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hb, ← abs_of_pos (show (0:ℝ) < 1000000000 by norm_num), ← abs_mul]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (p:ℝ),h.1,Nat.cast_nonneg (α:=ℝ) i],
    by linarith [le_abs_self (p:ℝ),h.2]⟩

lemma point {i L : ℕ} {p : ℤ} {x : ℝ} (h : covers i p x)
    (hk : bound i p ^ 2 * (i+1) ≤ L^2) :
    |x| * Real.sqrt (i+1) ≤ (L:ℝ) / 1000000000 := by
  have hh : (bound i p:ℝ) ^ 2 * ((i:ℝ)+1) ≤ (L:ℝ)^2 := by exact_mod_cast hk
  have hb : (bound i p:ℝ) * Real.sqrt (i+1) ≤ L := by
    apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hh
  rw [le_div_iff₀ (by norm_num)]
  linarith only [hb,mul_le_mul_of_nonneg_right (major h) (Real.sqrt_nonneg ((i:ℝ)+1))]

def Done (k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k →
    |M i| * Real.sqrt ((i:ℝ) + 1) ≤ 1.42 ∧
    |Mo i| * Real.sqrt ((i:ℝ) + 1) ≤ 1.74 ∧
    (∑ j ∈ Ioc 0 i, |M j|) + 1 ≤ 2 * Real.sqrt i

def State (i : ℕ) (p q : ℤ) (s : ℕ) : Prop :=
  covers i p (M i) ∧ covers i q (Mo i) ∧
  1000000000 * ((∑ j ∈ Ioc 0 i, |M j|) + 1) ≤ (s:ℝ) ∧ Done i

lemma start : State 1 1000000000 1000000000 2000000000 := by
  have hm : M 1 = 1 := by norm_num [M,g]
  have ho : Mo 1 = 1 := by norm_num [Mo,go,g]
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [covers,hm]
  · norm_num [covers,ho]
  · norm_num [hm]
  · intro i hi hi'
    obtain rfl : i = 1 := by omega
    have he : Real.sqrt 2 ≤ 1.42 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [hm,ho]
    constructor <;> linarith

lemma update (i : ℕ) (p q : ℤ) (s : ℕ) (h : State i p q s)
    (ha : bound (i+1) (p + inc (i+1)) ^ 2 * (i+1+1) ≤ 1420000000^2)
    (hb : bound (i+1) (q + incO (i+1)) ^ 2 * (i+1+1) ≤ 1740000000^2)
    (hc : (s + bound (i+1) (p + inc (i+1)))^2 ≤ 2000000000^2 * (i+1)) :
    State (i+1) (p+inc (i+1)) (q+incO (i+1)) (s + bound (i+1) (p+inc (i+1))) := by
  obtain ⟨hp,hq,hs,hd⟩ := h
  obtain ⟨u,v⟩ := inc_spec (i+1) (Nat.succ_pos i)
  have hM : M ((i+1:ℕ):ℝ) = M i + g (i+1) := by
    unfold M
    rw [Nat.floor_natCast,Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le i)]
  have hO : Mo ((i+1:ℕ):ℝ) = Mo i + go (i+1) := by
    unfold Mo
    rw [Nat.floor_natCast,Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le i)]
  have p' := plus hp u
  have q' := plus hq v
  rw [← hM] at p'
  rw [← hO] at q'
  let t := s + bound (i+1) (p+inc (i+1))
  have ht : 1000000000 * ((∑ j ∈ Ioc 0 (i+1), |M j|) + 1) ≤ (t:ℝ) := by
    rw [sum_Ioc_succ_top (Nat.zero_le i)]
    unfold t
    rw [Nat.cast_add s]
    linarith only [hs,major p']
  refine ⟨p',q',ht,?_⟩
  intro j hj hu
  rcases (show j ≤ i ∨ j = i+1 by omega) with he|rfl
  · exact hd _ hj he
  refine ⟨?_,?_,?_⟩
  · have := point (L:=1420000000) p' ha
    norm_num at this ⊢
    exact this
  · have := point (L:=1740000000) q' hb
    norm_num at this ⊢
    exact this
  · have hb' : (t:ℝ) ≤ 2000000000 * Real.sqrt ((i+1:ℕ):ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact_mod_cast hc
    linarith only [ht,hb']

lemma chain (i k : ℕ) (p q : ℤ) (s : ℕ) (a b : ℤ) (c : ℕ) (h : State i p q s)
    (e : scan a b c k (i+1) p q s = true) : State (i+k) a b c := by
  induction k generalizing i p q s with
  | zero =>
    change (decide (p = a) && decide (q = b) && decide (s = c)) = true at e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
    exact h
  | succ k ih =>
    let u := p + inc (i+1)
    let v := q + incO (i+1)
    let t := s + bound (i+1) u
    change (Nat.ble (bound (i+1) u ^ 2 * (i+1+1)) (1420000000^2) &&
      Nat.ble (bound (i+1) v ^ 2 * (i+1+1)) (1740000000^2) &&
      Nat.ble (t^2) (2000000000^2 * (i+1)) &&
      scan a b c k (i+1+1) u v t) = true at e
    simp only [Bool.and_eq_true,Nat.ble_eq] at e
    rw [show i+k.succ = (i+1)+k by omega]
    exact ih _ _ _ _ (update i p q s h e.1.1.1 e.1.1.2 e.1.2) e.2
end Short
end MainWeight
end

-- MicroCert
section
namespace MainWeight.Short
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test0 : scan 658870 10443776 6610502456 256 2 1000000000 1000000000 2000000000 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test1 : scan (-4564037) 2603454 8280978216 256 258 658870 10443776 6610502456 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test2 : scan (-1632922) 2081428 9855859876 256 514 (-4564037) 2603454 8280978216 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test3 : scan (-1495281) (-193400) 10646490712 256 770 (-1632922) 2081428 9855859876 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test4 : scan 469626 3198390 11627358246 256 1026 (-1495281) (-193400) 10646490712 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test5 : scan 1683047 3374192 12632994420 256 1282 469626 3198390 11627358246 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test6 : scan (-4122909) (-1764394) 13666292602 256 1538 1683047 3374192 12632994420 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test7 : scan 4761816 4665430 14151141224 256 1794 (-4122909) (-1764394) 13666292602 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test8 : scan 645451 1379212 14889473840 256 2050 4761816 4665430 14151141224 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test9 : scan (-716888) 1273022 15361218506 256 2306 645451 1379212 14889473840 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test10 : scan (-6734427) (-1593453) 16337915111 256 2562 (-716888) 1273022 15361218506 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test11 : scan (-352346) 1009912 17443917310 256 2818 (-6734427) (-1593453) 16337915111 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test12 : scan 6267158 4801114 18433993660 256 3074 (-352346) 1009912 17443917310 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test13 : scan 1376232 215723 19500692921 256 3330 6267158 4801114 18433993660 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test14 : scan (-848906) (-67952) 19765334066 256 3586 1376232 215723 19500692921 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test15 : scan (-3874188) (-1784864) 20380968034 256 3842 (-848906) (-67952) 19765334066 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test16 : scan (-1497732) (-393078) 21026449706 256 4098 (-3874188) (-1784864) 20380968034 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test17 : scan 478873 952267 21306674093 256 4354 (-1497732) (-393078) 21026449706 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test18 : scan 4206355 3227371 21649540635 256 4610 478873 952267 21306674093 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test19 : scan 172128 614190 22120479984 256 4866 4206355 3227371 21649540635 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test20 : scan 2599645 3472016 22251205930 256 5122 172128 614190 22120479984 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test21 : scan 3106349 2310487 22773348689 256 5378 2599645 3472016 22251205930 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test22 : scan (-1211170) (-2191276) 23168264144 256 5634 3106349 2310487 22773348689 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test23 : scan (-342757) 436 23300374984 256 5890 (-1211170) (-2191276) 23168264144 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test24 : scan (-3359304) (-1415353) 23709028439 256 6146 (-342757) 436 23300374984 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test25 : scan (-1961288) 590482 24262204772 256 6402 (-3359304) (-1415353) 23709028439 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test26 : scan (-2401750) (-305238) 24810854858 256 6658 (-1961288) 590482 24262204772 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test27 : scan (-33587) 214844 25447197088 256 6914 (-2401750) (-305238) 24810854858 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test28 : scan 2014377 2257303 25664396967 256 7170 (-33587) 214844 25447197088 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test29 : scan 425546 262569 25995076055 256 7426 2014377 2257303 25664396967 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test30 : scan (-220970) (-254066) 26076525632 256 7682 425546 262569 25995076055 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test31 : scan 2994059 1980837 26442376321 256 7938 (-220970) (-254066) 26076525632 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test32 : scan 2269329 1504327 27087626833 256 8194 2994059 1980837 26442376321 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test33 : scan 2303541 1993468 27969336716 256 8450 2269329 1504327 27087626833 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test34 : scan 940205 1422519 28343769841 256 8706 2303541 1993468 27969336716 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test35 : scan 280630 649689 28507520351 256 8962 940205 1422519 28343769841 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test36 : scan (-1529032) (-1157928) 28616948134 256 9218 280630 649689 28507520351 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test37 : scan (-3078787) (-1360839) 29089223617 256 9474 (-1529032) (-1157928) 28616948134 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test38 : scan (-2786313) (-2081244) 29958514576 256 9730 (-3078787) (-1360839) 29089223617 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test39 : scan (-1391000) (-1082341) 30382831855 256 9986 (-2786313) (-2081244) 29958514576 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test40 : scan (-1702794) (-809933) 31013993233 256 10242 (-1391000) (-1082341) 30382831855 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test41 : scan (-1799111) (-154449) 31487573171 256 10498 (-1702794) (-809933) 31013993233 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test42 : scan (-781863) (-243345) 31750159225 256 10754 (-1799111) (-154449) 31487573171 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test43 : scan (-232868) 835335 31806237941 256 11010 (-781863) (-243345) 31750159225 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test44 : scan 1001611 1101663 31990298275 256 11266 (-232868) 835335 31806237941 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test45 : scan 3565296 2556365 32445741049 256 11522 1001611 1101663 31990298275 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma test46 : scan 3226409 2132867 32574277094 37 11778 3565296 2556365 32445741049 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma micro : Small := by
  have st0 := start
  have st1 := chain 1 256 1000000000 1000000000 2000000000 658870 10443776 6610502456 st0 test0
  have st2 := chain 257 256 658870 10443776 6610502456 (-4564037) 2603454 8280978216 st1 test1
  have st3 := chain 513 256 (-4564037) 2603454 8280978216 (-1632922) 2081428 9855859876 st2 test2
  have st4 := chain 769 256 (-1632922) 2081428 9855859876 (-1495281) (-193400) 10646490712 st3 test3
  have st5 := chain 1025 256 (-1495281) (-193400) 10646490712 469626 3198390 11627358246 st4 test4
  have st6 := chain 1281 256 469626 3198390 11627358246 1683047 3374192 12632994420 st5 test5
  have st7 := chain 1537 256 1683047 3374192 12632994420 (-4122909) (-1764394) 13666292602 st6 test6
  have st8 := chain 1793 256 (-4122909) (-1764394) 13666292602 4761816 4665430 14151141224 st7 test7
  have st9 := chain 2049 256 4761816 4665430 14151141224 645451 1379212 14889473840 st8 test8
  have st10 := chain 2305 256 645451 1379212 14889473840 (-716888) 1273022 15361218506 st9 test9
  have st11 := chain 2561 256 (-716888) 1273022 15361218506 (-6734427) (-1593453) 16337915111 st10 test10
  have st12 := chain 2817 256 (-6734427) (-1593453) 16337915111 (-352346) 1009912 17443917310 st11 test11
  have st13 := chain 3073 256 (-352346) 1009912 17443917310 6267158 4801114 18433993660 st12 test12
  have st14 := chain 3329 256 6267158 4801114 18433993660 1376232 215723 19500692921 st13 test13
  have st15 := chain 3585 256 1376232 215723 19500692921 (-848906) (-67952) 19765334066 st14 test14
  have st16 := chain 3841 256 (-848906) (-67952) 19765334066 (-3874188) (-1784864) 20380968034 st15 test15
  have st17 := chain 4097 256 (-3874188) (-1784864) 20380968034 (-1497732) (-393078) 21026449706 st16 test16
  have st18 := chain 4353 256 (-1497732) (-393078) 21026449706 478873 952267 21306674093 st17 test17
  have st19 := chain 4609 256 478873 952267 21306674093 4206355 3227371 21649540635 st18 test18
  have st20 := chain 4865 256 4206355 3227371 21649540635 172128 614190 22120479984 st19 test19
  have st21 := chain 5121 256 172128 614190 22120479984 2599645 3472016 22251205930 st20 test20
  have st22 := chain 5377 256 2599645 3472016 22251205930 3106349 2310487 22773348689 st21 test21
  have st23 := chain 5633 256 3106349 2310487 22773348689 (-1211170) (-2191276) 23168264144 st22 test22
  have st24 := chain 5889 256 (-1211170) (-2191276) 23168264144 (-342757) 436 23300374984 st23 test23
  have st25 := chain 6145 256 (-342757) 436 23300374984 (-3359304) (-1415353) 23709028439 st24 test24
  have st26 := chain 6401 256 (-3359304) (-1415353) 23709028439 (-1961288) 590482 24262204772 st25 test25
  have st27 := chain 6657 256 (-1961288) 590482 24262204772 (-2401750) (-305238) 24810854858 st26 test26
  have st28 := chain 6913 256 (-2401750) (-305238) 24810854858 (-33587) 214844 25447197088 st27 test27
  have st29 := chain 7169 256 (-33587) 214844 25447197088 2014377 2257303 25664396967 st28 test28
  have st30 := chain 7425 256 2014377 2257303 25664396967 425546 262569 25995076055 st29 test29
  have st31 := chain 7681 256 425546 262569 25995076055 (-220970) (-254066) 26076525632 st30 test30
  have st32 := chain 7937 256 (-220970) (-254066) 26076525632 2994059 1980837 26442376321 st31 test31
  have st33 := chain 8193 256 2994059 1980837 26442376321 2269329 1504327 27087626833 st32 test32
  have st34 := chain 8449 256 2269329 1504327 27087626833 2303541 1993468 27969336716 st33 test33
  have st35 := chain 8705 256 2303541 1993468 27969336716 940205 1422519 28343769841 st34 test34
  have st36 := chain 8961 256 940205 1422519 28343769841 280630 649689 28507520351 st35 test35
  have st37 := chain 9217 256 280630 649689 28507520351 (-1529032) (-1157928) 28616948134 st36 test36
  have st38 := chain 9473 256 (-1529032) (-1157928) 28616948134 (-3078787) (-1360839) 29089223617 st37 test37
  have st39 := chain 9729 256 (-3078787) (-1360839) 29089223617 (-2786313) (-2081244) 29958514576 st38 test38
  have st40 := chain 9985 256 (-2786313) (-2081244) 29958514576 (-1391000) (-1082341) 30382831855 st39 test39
  have st41 := chain 10241 256 (-1391000) (-1082341) 30382831855 (-1702794) (-809933) 31013993233 st40 test40
  have st42 := chain 10497 256 (-1702794) (-809933) 31013993233 (-1799111) (-154449) 31487573171 st41 test41
  have st43 := chain 10753 256 (-1799111) (-154449) 31487573171 (-781863) (-243345) 31750159225 st42 test42
  have st44 := chain 11009 256 (-781863) (-243345) 31750159225 (-232868) 835335 31806237941 st43 test43
  have st45 := chain 11265 256 (-232868) 835335 31806237941 1001611 1101663 31990298275 st44 test44
  have st46 := chain 11521 256 1001611 1101663 31990298275 3565296 2556365 32445741049 st45 test45
  have st47 := chain 11777 37 3565296 2556365 32445741049 3226409 2132867 32574277094 st46 test46
  exact st47.2.2.2
end MainWeight.Short
end

-- CoreEuler
section
namespace CoreEuler

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem log_product_rule (u v : ArithmeticFunction ℝ) :
    (u * v).pmul ArithmeticFunction.log =
      u.pmul ArithmeticFunction.log * v + u * v.pmul ArithmeticFunction.log := by
  ext n
  simp only [pmul_apply, log_apply, ArithmeticFunction.add_apply, mul_apply, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨a,b⟩ h => ?_
  obtain ⟨hab, hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a * b = n at hab
  have ha : a ≠ 0 := fun e => hn (by simpa [e] using hab.symm)
  have hb : b ≠ 0 := fun e => hn (by simpa [e] using hab.symm)
  simp only [← hab, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

theorem log_hyperbola (u v : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*v) d * Real.log (d : ℝ)) =
      ∑ r ∈ Ioc 0 D, u r *
        (-(∑ j ∈ Ioc 0 (D/r), v j * Real.log (j : ℝ)) -
          Real.log (r : ℝ) * ∑ j ∈ Ioc 0 (D/r), v j) := by
  change -(∑ d ∈ Ioc 0 D, ((u*v).pmul ArithmeticFunction.log) d) = _
  rw [log_product_rule]
  simp only [ArithmeticFunction.add_apply, sum_add_distrib, sum_Ioc_mul_eq_sum_sum, pmul_apply, log_apply]
  rw [← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem divide_convolution (u v U V : ArithmeticFunction ℝ)
    (hu : ∀ a, U a = u a / (a : ℝ)) (hv : ∀ b, V b = v b / (b : ℝ)) (n : ℕ) :
    (U * V) n = (u * v) n / (n : ℝ) := by
  simp only [mul_apply, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun ⟨a,b⟩ hp => ?_
  have hh : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp only [hu, hv, ← hh, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem mobius_factorization (f h g : ArithmeticFunction ℝ)
    (hh : ∀ r, h r = (∑ j ∈ r.divisors, f j * (j : ℝ)) / (r : ℝ))
    (hg : ∀ j, g j = (μ j : ℝ) / (j : ℝ)) : h * g = f := by
  let F : ArithmeticFunction ℝ := ⟨fun d => f d * (d : ℝ), by simp⟩
  have hh' : ∀ r, h r = (F * (ζ : ArithmeticFunction ℝ)) r / (r : ℝ) := by
    intro r
    rw [hh, coe_mul_zeta_apply]
    rfl
  have hconv : (F * (ζ : ArithmeticFunction ℝ)) * (μ : ArithmeticFunction ℝ) = F := by
    rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  ext n
  rw [divide_convolution (F * (ζ : ArithmeticFunction ℝ)) (μ : ArithmeticFunction ℝ) h g
    hh' hg, hconv]
  change f n * (n : ℝ) / (n : ℝ) = f n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)

theorem ramare_hyperbola (u v : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*v) d * Real.log (d : ℝ)) =
      ∑ r ∈ Ioc 0 D, u r *
       ((∑ j ∈ Ioc 0 (D/r), v j * Real.log ((D : ℝ) / r / j)) -
        Real.log (D : ℝ) * ∑ j ∈ Ioc 0 (D/r), v j) := by
  rw [log_hyperbola]
  refine sum_congr rfl fun r hr => congrArg (u r * ·) ?_
  have hr' := mem_Ioc.mp hr
  have hd : D ≠ 0 := by omega
  rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_Ioc.mp hj
  rw [Real.log_div (div_ne_zero (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hr'.1.ne'))
       (Nat.cast_ne_zero.mpr hj'.1.ne'),
      Real.log_div (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hr'.1.ne')]
  ring

theorem parity_difference (n D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ d, f d = if d.Coprime n then (μ d : ℝ) / (d.totient : ℝ) else 0) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 1),
        Real.log (d : ℝ) / d.totient) -
      (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 0),
        Real.log (d : ℝ) / d.totient) =
      -(∑ d ∈ Ioc 0 D, f d * Real.log (d : ℝ)) := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
  trans ∑ d ∈ Icc 2 D, -(f d * Real.log (d : ℝ))
  · apply sum_congr rfl
    intro d _
    rw [hf]
    by_cases hc : d.Coprime n <;> by_cases hs : Squarefree d
    · by_cases hp : cardFactors d % 2 = 0
      · have he : Even (cardFactors d) := Nat.even_iff.mpr hp
        have ho : cardFactors d % 2 ≠ 1 := by omega
        rw [if_neg (show ¬(d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 1) from
          fun h => ho h.2.2), if_pos ⟨hc, hs, hp⟩, if_pos hc, moebius_apply_of_squarefree hs,
          he.neg_one_pow, Int.cast_one]
        ring
      · have ho : cardFactors d % 2 = 1 := by omega
        have he : Odd (cardFactors d) := Nat.odd_iff.mpr ho
        rw [if_pos ⟨hc, hs, ho⟩, if_neg (show ¬(d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 0)
          from fun h => hp h.2.2), if_pos hc, moebius_apply_of_squarefree hs, he.neg_one_pow,
          Int.cast_neg, Int.cast_one]
        ring
    all_goals simp [hc, hs]
  · apply sum_subset
    · intro i hi
      have hh := mem_Icc.mp hi
      exact mem_Ioc.mpr ⟨by omega, hh.2⟩
    · intro i hi h
      have hi' := mem_Ioc.mp hi
      have hi1 : i = 1 := by
        simp only [mem_Icc, not_and] at h
        omega
      simp [hi1]

theorem local_factor (n : ℕ) (F : ArithmeticFunction ℝ)
    (hF : ∀ d : ℕ, F d = if d.Coprime n then
      (μ d : ℝ) / (d.totient : ℝ) * (d : ℝ) else 0) :
    F * (ζ : ArithmeticFunction ℝ) =
      prodPrimeFactors (fun p : ℕ => if p ∣ n then (1:ℝ) else -1 / ((p:ℝ)-1)) := by
  have F1 : F 1 = 1 := by simp [hF]
  have hmul : F.IsMultiplicative := by
    apply IsMultiplicative.iff_ne_zero.mpr
    refine ⟨F1, ?_⟩
    intro a b _ _ hab
    by_cases h : a.Coprime n
    · by_cases j : b.Coprime n
      · rw [hF (a*b), if_pos (Nat.coprime_mul_iff_left.2 ⟨h,j⟩), hF a, if_pos h, hF b, if_pos j,
          Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hab,
          Int.cast_mul]
        ring
      · have h' : ¬ (a*b).Coprime n := fun z => j (Nat.coprime_mul_iff_left.1 z).2
        rw [hF (a*b), if_neg h', hF b, if_neg j, mul_zero]
    · have h' : ¬ (a*b).Coprime n := fun z => h (Nat.coprime_mul_iff_left.1 z).1
      rw [hF (a*b), if_neg h', hF a, if_neg h, zero_mul]
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (hmul.mul isMultiplicative_zeta.natCast) _ (IsMultiplicative.prodPrimeFactors _)).2
  intro p k hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  cases k with
  | zero => simp [F1, prodPrimeFactors_apply]
  | succ k =>
    rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, prod_singleton]
    have hzero (i : ℕ) : F (p ^ (i+2)) = 0 := by
      rw [hF, moebius_apply_prime_pow hp (by omega), if_neg (by omega : i+2 ≠ 1)]
      simp
    have hsum : ∑ j ∈ range (k+1+1), F (p^j) = 1 + F p := by
      induction k with
      | zero => simp [sum_range_succ, F1]
      | succ k ih => rw [sum_range_succ, hzero, add_zero, ih]
    rw [hsum, hF, moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    simp only [hp.coprime_iff_not_dvd, Int.cast_neg, Int.cast_one]
    by_cases h : p ∣ n
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, if_false]
      have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      field_simp [ne_of_gt (sub_pos.mpr hp')]; ring

theorem masked_mul (n : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ d : ℕ, f d = if d.Coprime n then (μ d : ℝ)/d.totient else 0) :
    f.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [hf], ?_⟩
  intro a b _ _ hab
  by_cases x : a.Coprime n
  · by_cases y : b.Coprime n
    · rw [hf (a*b), if_pos (Nat.coprime_mul_iff_left.2 ⟨x,y⟩), hf a, if_pos x, hf b, if_pos y,
        Nat.totient_mul hab, Nat.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hab,
        Int.cast_mul, div_mul_div_comm]
    · have z : ¬ (a*b).Coprime n := fun w => y (Nat.coprime_mul_iff_left.1 w).2
      rw [hf (a*b), if_neg z, hf b, if_neg y, mul_zero]
  · have z : ¬ (a*b).Coprime n := fun w => x (Nat.coprime_mul_iff_left.1 w).1
    rw [hf (a*b), if_neg z, hf a, if_neg x, zero_mul]

theorem remove_factors (q n : ℕ) (hd : q ∣ n) (base target : ArithmeticFunction ℝ)
    (hb : ∀ d : ℕ, base d = if d.Coprime q then (μ d : ℝ)/d.totient else 0)
    (ht : ∀ d : ℕ, target d = if d.Coprime n then (μ d : ℝ)/d.totient else 0) :
    ∃ c : ArithmeticFunction ℝ,
      (∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
        if p ∣ n ∧ ¬p ∣ q then 1/((p:ℝ)-1) else 0)).prod) ∧
      (∀ r, 0 ≤ c r) ∧ c*base = target := by
  let a := fun p : ℕ => if p ∣ n ∧ ¬p ∣ q then (1:ℝ)/((p:ℝ)-1) else 0
  let c : ArithmeticFunction ℝ := ⟨fun r => if r = 0 then 0 else (r.primeFactorsList.map a).prod, by simp⟩
  have hc (r : ℕ) (hr : r ≠ 0) : c r = (r.primeFactorsList.map a).prod := if_neg hr
  refine ⟨c, hc, ?_, ?_⟩
  · intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rw [hc r hr]
    apply List.prod_nonneg
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).one_lt.le
    dsimp [a]; split_ifs <;> positivity
  · have cm : c.IsMultiplicative := by
      apply IsMultiplicative.iff_ne_zero.mpr
      refine ⟨by simp [hc], ?_⟩
      intro x y hx hy _
      rw [hc _ (mul_ne_zero hx hy), hc _ hx, hc _ hy, ← List.prod_append, ← List.map_append]
      exact ((Nat.perm_primeFactorsList_mul hx hy).map a).prod_eq
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (cm.mul (masked_mul q base hb)) _
      (masked_mul n target ht)).2
    intro p k hp
    have cp (i : ℕ) : c (p^i) = a p ^ i := by
      rw [hc _ (pow_ne_zero _ hp.ne_zero), hp.primeFactorsList_pow]
      simp
    have bz (i : ℕ) : base (p^(i+2)) = 0 := by
      rw [hb, moebius_apply_prime_pow hp (by omega), if_neg (by omega : i+2 ≠ 1)]
      simp
    have tz (i : ℕ) : target (p^(i+2)) = 0 := by
      rw [ht, moebius_apply_prime_pow hp (by omega), if_neg (by omega : i+2 ≠ 1)]
      simp
    have bp : base p = if p ∣ q then 0 else -1/((p:ℝ)-1) := by
      simp only [hb, hp.coprime_iff_not_dvd, moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one, Int.cast_neg, Int.cast_one, ite_not]
    have tp : target p = if p ∣ n then 0 else -1/((p:ℝ)-1) := by
      simp only [ht, hp.coprime_iff_not_dvd, moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one, Int.cast_neg, Int.cast_one, ite_not]
    cases k with
    | zero => simp [cm, (masked_mul q base hb), (masked_mul n target ht)]
    | succ k =>
      have lin : (c*base) (p^(k+1)) = a p^(k+1) + a p^k * base p := by
        rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => c i * base j),
          Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
        simp only [show ∀ i, c (p^(k+1)/p^(i+1+1)) * base (p^(i+1+1)) = 0
          from fun i => by rw [bz, mul_zero], sum_const_zero, pow_zero, pow_one, Nat.div_one,
          show p^(k+1)/p = p^k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
          cp, show base 1 = 1 from (masked_mul q base hb).map_one, mul_one, zero_add]
        ring
      rw [lin, bp]
      cases k with
      | zero =>
        simp only [zero_add, pow_one, pow_zero, one_mul, tp]
        by_cases x : p ∣ q
        · simp [a,x,x.trans hd]
        · by_cases y : p ∣ n <;> simp [a,x,y]; ring
      | succ k =>
        rw [tz]
        by_cases x : p ∣ q
        · simp [a,x]
        · by_cases y : p ∣ n <;> simp [a,x,y,pow_succ]; ring

private theorem fourth_le (n : ℕ) : (Nat.sqrt (Nat.sqrt n))^4 ≤ n := by
  calc _ = ((Nat.sqrt (Nat.sqrt n))^2)^2 := by rw [← Nat.pow_mul]
       _ ≤ (Nat.sqrt n)^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
       _ ≤ n := Nat.sqrt_le' _

theorem size_relation (m : ℕ) (hm : 0 < m) : (2*m)^3 < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^8 := by
  let n := 2*m
  let k := Nat.sqrt (Nat.sqrt n)
  have hn : 0 < n := by dsimp [n]; omega
  have hk : 0 < k := by
    change 1 ≤ Nat.sqrt (Nat.sqrt n)
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  have hdiv : n / k < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^2 := Nat.lt_succ_sqrt' _
  have hprod : n < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^2*k := (Nat.div_lt_iff_lt_mul hk).mp hdiv
  have hfour : n^4 < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^8 * k^4 := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using
      (Nat.pow_lt_pow_left hprod (by decide : 4 ≠ 0))
  have hmul : n^3 * n < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^8 * n := by
    calc _ = n^4 := rfl
         _ < _ := hfour
         _ ≤ _ := Nat.mul_le_mul_left _ (fourth_le n)
  exact Nat.lt_of_mul_lt_mul_right hmul

def H4 : Prop := ∀ m D : ℕ, 0 < m → 1000000000 ≤ D → (2*m)^3 < (D+1)^8 →
  let M := D.factorial
  let w := fun (p i : ℕ) => if i = 0 then (1:ℝ) else
    (if p ∣ 2*m then (1:ℝ) else -1/((p:ℝ)-1))/(p:ℝ)^i
  let E := fun (v : ℕ → ℕ → ℝ) => ∏ p ∈ M.primeFactors, ∑ i ∈ range (M.factorization p+1), v p i
  131/100 < E w ∧ E (fun p i => |w p i|) ≤ (217/100)*E w ∧
    E (fun p i => |w p i| * Real.sqrt ((p:ℝ)^i)) ≤ (98/5*Real.exp (Real.log D/12))*E w

theorem decay_endpoint {x y c t b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (hb : 0 ≤ b) (ht : b ≤ t) (hcb : 1 ≤ c*b) :
    (x+y*t)*Real.exp (-(c*t)) ≤ (x+y*b)*Real.exp (-(c*b)) := by
  have hz : 0 ≤ t-b := by linarith
  have hp : 0 ≤ x+y*b := by positivity
  have hlin : x+y*t ≤ (x+y*b)*(1+c*(t-b)) := by
    nlinarith only [mul_nonneg (mul_nonneg hc.le hx) hz, mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hcb)) hz]
  have hexp := Real.add_one_le_exp (c*(t-b))
  have hle : x+y*t ≤ (x+y*b)*Real.exp (c*(t-b)) :=
    hlin.trans (mul_le_mul_of_nonneg_left (by linarith only [hexp] : 1+c*(t-b) ≤ _) hp)
  have prod := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(c*t))).le
  rw [mul_assoc, ← Real.exp_add, show c*(t-b)+-(c*t) = -(c*b) by ring] at prod
  exact prod

theorem box_moments (h : ℕ → ℝ) (D : ℕ) (hD : 1000000000 ≤ D) :
    let W := D.factorial.divisors
    let K := ∑ r ∈ W, h r
    let I := Ioc 0 D
    let H := ∑ r ∈ I, h r
    let t := Real.log (D:ℝ)
    131/100 < K → (∑ r ∈ W, |h r|) ≤ (217/100)*K →
    (∑ r ∈ W, |h r| * Real.sqrt r) ≤ (98/5*Real.exp (t/12))*K →
    13/10 < H ∧ (∑ r ∈ I, |h r|) ≤ (11/5)*H ∧
      (∑ r ∈ I, |h r| * Real.sqrt r) ≤ (20*Real.exp (t/12))*H := by
  intro W K I H t h0 h1 h2
  have dt : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have sd := Real.sqrt_pos.mpr dt
  have e := Real.exp_pos (t/12)
  have ek : 0 < K := by linarith
  have incl : I ⊆ W := by
    intro i hi
    obtain ⟨hi0,hiD⟩ := mem_Ioc.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hi0 hiD, Nat.factorial_ne_zero _⟩
  have cutoff : 5000 ≤ Real.exp (5*t/12) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : 12 ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((12:ℕ):ℝ)*(5*t/12) = ((5:ℕ):ℝ)*t by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log dt]
    calc (5000:ℝ)^12 ≤ 1000000000^5 := by norm_num
         _ ≤ (D:ℝ)^5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD) _
  have expSum : Real.exp (5*t/12)*Real.exp (t/12) = Real.sqrt D := by
    rw [← Real.exp_add,show 5*t/12+t/12 = t/2 by ring, ← Real.log_sqrt dt.le,Real.exp_log sd]
  have bound := mul_le_mul_of_nonneg_right cutoff e.le
  rw [expSum] at bound
  have delta : (∑ r ∈ W \ I, h r) = K-H := by
    have both : (∑ r ∈ W \ I, h r) + H = K := sum_sdiff incl
    linarith only [both]
  have tail : (K-H)*Real.sqrt D ≤ (98/5*Real.exp (t/12))*K := by
    rw [← delta, sum_mul]
    calc _ ≤ ∑ r ∈ W \ I, |h r| * Real.sqrt r := by
               refine sum_le_sum fun r hr => ?_
               have q := mem_sdiff.mp hr
               have rp : 0 < r := Nat.pos_of_mem_divisors q.1
               have rd : D ≤ r := by
                 by_contra! contra
                 exact q.2 (mem_Ioc.mpr ⟨rp,contra.le⟩)
               exact mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (by exact_mod_cast rd))
                 sd.le (abs_nonneg _)
         _ ≤ ∑ r ∈ W, |h r| * Real.sqrt r :=
               sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
         _ ≤ _ := h2
  have lower : K-H ≤ K/250 := by
    apply le_of_mul_le_mul_right _ sd
    calc (K-H)*Real.sqrt D ≤ (98/5*Real.exp (t/12))*K := tail
         _ ≤ (K/250)*Real.sqrt D := by
               nlinarith only [mul_le_mul_of_nonneg_right bound ek.le, mul_nonneg e.le ek.le]
  refine ⟨by linarith only [lower,h0], ?_, ?_⟩
  · refine (sum_le_sum_of_subset_of_nonneg incl (fun r _ _ => abs_nonneg (h r))).trans ?_
    linarith only [lower,h1,h0]
  · refine (sum_le_sum_of_subset_of_nonneg incl (fun r _ _ => mul_nonneg (abs_nonneg (h r)) (Real.sqrt_nonneg (r:ℝ)))).trans (h2.trans ?_)
    have v : 98/5*K ≤ 20*H := by linarith only [lower,h0]
    nlinarith only [mul_le_mul_of_nonneg_left v e.le]

theorem divisor_euler (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative) (M : ℕ) (hM : M ≠ 0) :
    (∑ r ∈ M.divisors, u r) =
      ∏ p ∈ M.primeFactors, ∑ i ∈ range (M.factorization p+1), u (p^i) := by
  rw [← coe_mul_zeta_apply, (hu.mul isMultiplicative_zeta.natCast).multiplicative_factorization _ hM]
  refine prod_congr M.support_factorization fun p hp => ?_
  change (u * (ζ : ArithmeticFunction ℝ)) (p ^ M.factorization p) = _
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

theorem special_multiplicative (n : ℕ) (h : ArithmeticFunction ℝ)
    (hh : ∀ r, h r = (∏ p ∈ r.primeFactors, (if p ∣ n then (1:ℝ) else -1/((p:ℝ)-1))) / (r:ℝ)) :
    h.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [hh], ?_⟩
  intro a b ha hb hab
  rw [hh,hh,hh,Nat.primeFactors_mul ha hb,prod_union hab.disjoint_primeFactors,Nat.cast_mul]
  ring

theorem special_powers (n : ℕ) (h : ArithmeticFunction ℝ)
    (hh : ∀ r, h r = (∏ p ∈ r.primeFactors, (if p ∣ n then (1:ℝ) else -1/((p:ℝ)-1))) / (r:ℝ))
    (p i : ℕ) (hp : p.Prime) :
    h (p^i) = if i = 0 then (1:ℝ) else (if p ∣ n then 1 else -1/((p:ℝ)-1))/(p:ℝ)^i := by
  cases i with
  | zero => simp [hh]
  | succ i =>
    rw [hh,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,prod_singleton,Nat.cast_pow,if_neg (Nat.succ_ne_zero i)]

theorem boxed_coefficients (hh : H4) (m D : ℕ) (hm : 0 < m) (hD : 1000000000 ≤ D)
    (hs : (2*m)^3 < (D+1)^8) (h : ArithmeticFunction ℝ)
    (hh0 : ∀ r, h r = (∏ p ∈ r.primeFactors, (if p ∣ 2*m then (1:ℝ) else -1/((p:ℝ)-1))) / (r:ℝ)) :
    let H := ∑ r ∈ Ioc 0 D, h r
    13/10 < H ∧ (∑ r ∈ Ioc 0 D, |h r|) ≤ (11/5)*H ∧
      (∑ r ∈ Ioc 0 D, |h r| * Real.sqrt r) ≤ (20*Real.exp (Real.log D/12))*H := by
  let M := D.factorial
  let w := fun (p i : ℕ) => if i = 0 then (1:ℝ) else
    (if p ∣ 2*m then (1:ℝ) else -1/((p:ℝ)-1))/(p:ℝ)^i
  let E := fun (v : ℕ → ℕ → ℝ) => ∏ p ∈ M.primeFactors, ∑ i ∈ range (M.factorization p+1), v p i
  have convertE (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative) (v : ℕ → ℕ → ℝ)
      (hv : ∀ p i, p.Prime → u (p^i) = v p i) : ∑ r ∈ M.divisors, u r = E v := by
    rw [divisor_euler u hu M (Nat.factorial_ne_zero _)]
    exact prod_congr rfl fun p hp => sum_congr rfl fun i _ => hv p i (Nat.prime_of_mem_primeFactors hp)
  have hm0 := special_multiplicative (2*m) h hh0
  have pw (p i : ℕ) (hp : p.Prime) : h (p^i) = w p i := special_powers _ h hh0 p i hp
  have signed := convertE h hm0 w pw
  let a : ArithmeticFunction ℝ := ⟨fun r => |h r|, by simp⟩
  let z : ArithmeticFunction ℝ := ⟨fun r => |h r| * Real.sqrt r, by simp⟩
  have hA : a.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change |h 1| = 1; rw [hm0.map_one,abs_one]
    · intro b c bc; change |h (b*c)| = |h b| * |h c|
      rw [hm0.map_mul_of_coprime bc, abs_mul]
  have hZ : z.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change |h 1| * Real.sqrt (1:ℕ) = 1; simp [hm0.map_one]
    · intro b c bc
      change |h (b*c)| *Real.sqrt ((b*c:ℕ):ℝ) = (|h b| *Real.sqrt b)*(|h c| *Real.sqrt c)
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),hm0.map_mul_of_coprime bc,abs_mul]; ring
  have av := convertE a hA (fun p i => |w p i|) fun p i hp => congrArg abs (pw p i hp)
  have zv := convertE z hZ (fun p i => |w p i| *Real.sqrt ((p:ℝ)^i)) (by
    intro p i hp; change |h (p^i)| *Real.sqrt ((p^i:ℕ):ℝ) = _; rw [pw p i hp,Nat.cast_pow])
  obtain ⟨hb,ha,hz⟩ := hh m D hm hD hs
  apply box_moments (fun r => h r) D hD
  · exact signed.symm ▸ hb
  · change (∑ r ∈ M.divisors, a r) ≤ (217/100)*∑ r ∈ M.divisors, h r
    rw [signed,av]; exact ha
  · change (∑ r ∈ M.divisors, z r) ≤ (98/5*Real.exp (Real.log D/12))*∑ r ∈ M.divisors, h r
    rw [signed,zv]; exact hz

theorem modulus_power {m D : ℕ} (hm : 0 < m) (hD : 4 ≤ D) (hs : (2*m)^3 < (D+1)^8) :
    Real.exp (Real.log m/32) ≤ Real.exp (Real.log D/12) := by
  have h := Nat.pow_le_pow_left (show 4*(D+1) ≤ 5*D by omega) 8
  rw [Nat.mul_pow,Nat.mul_pow] at h
  rw [Nat.mul_pow] at hs
  have h' : m^3 ≤ D^8 := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have p : (m:ℝ)^3 ≤ (D:ℝ)^8 := by exact_mod_cast h'
  have l := Real.log_le_log (pow_pos hm' _) p
  rw [Real.log_pow,Real.log_pow] at l
  push_cast at l
  exact Real.exp_le_exp.mpr (by linarith only [l])

theorem deficit_product {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1-a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := subset_insert _ _
    have ai := ha i (mem_insert_self ..)
    have bi := hb i (mem_insert_self ..)
    have step := ih (fun j hj => ha j (sub hj)) (fun j hj => hb j (sub hj))
    have sn := sum_nonneg (fun j hj => ha j (sub hj))
    rw [sum_insert hi,prod_insert hi]
    exact (show 1 - (a i + ∑ j ∈ s, a j) ≤ (1-a i)*(1-∑ j ∈ s, a j) by
      nlinarith only [mul_nonneg ai sn]).trans (mul_le_mul_of_nonneg_left step (by linarith))

theorem excess_product {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : (∑ i ∈ s, a i) < 1) :
    (∏ i ∈ s, (1+a i)) ≤ 1/(1-∑ i ∈ s, a i) := by
  have hb (i : ι) (hi : i ∈ s) : a i ≤ 1 :=
    (single_le_sum ha hi).trans hs.le
  apply (le_div_iff₀ (by linarith)).2
  calc _ ≤ (∏ i ∈ s, (1+a i))*(∏ i ∈ s, (1-a i)) :=
             mul_le_mul_of_nonneg_left (deficit_product s a ha hb)
               (prod_nonneg (fun i hi => by linarith [ha i hi]))
       _ ≤ _ := by
         rw [← prod_mul_distrib]
         apply prod_le_one
         · intro i hi; exact mul_nonneg (by linarith [ha i hi]) (by linarith [hb i hi])
         · intro i _; nlinarith [sq_nonneg (a i)]

theorem paired_powers (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∑ i ∈ range (k+1), x^i) ≤ (1+x)*(∑ i ∈ range (k+1), (x^2)^i) := by
  have double (n : ℕ) : (∑ i ∈ range (2*n), x^i) = (1+x)*(∑ i ∈ range n, (x^2)^i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = (2*n+1)+1 by omega, sum_range_succ, sum_range_succ, ih,
          sum_range_succ, pow_succ x (2*n), ← pow_mul x 2 n]
      ring
  rw [← double]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => pow_nonneg hx i)

end CoreEuler
end

-- AllEuler
section
namespace GoldbachEuler

open Finset

lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : Real.sqrt (a ^ i) = Real.sqrt a ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha i), ih]

lemma prod_subset_le_of_one_le {ι : Type*} [DecidableEq ι] {S T : Finset ι} {f : ι → ℝ}
    (hsub : S ⊆ T) (hf : ∀ x ∈ T, 1 ≤ f x) : ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ x ∈ T \ S, f x := Finset.one_le_prod fun x hx ↦ hf x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg fun x hx ↦ zero_le_one.trans (hf x (hsub hx))
  calc ∏ x ∈ S, f x = 1 * ∏ x ∈ S, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ T \ S, f x) * ∏ x ∈ S, f x := mul_le_mul_of_nonneg_right h1 hS

lemma prod_subset_ge_of_le_one {ι : Type*} [DecidableEq ι] {S T : Finset ι} {f : ι → ℝ}
    (hsub : S ⊆ T) (hf0 : ∀ x ∈ T, 0 ≤ f x) (hf1 : ∀ x ∈ T, f x ≤ 1) :
    ∏ x ∈ T, f x ≤ ∏ x ∈ S, f x := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ x ∈ T \ S, f x ≤ 1 := Finset.prod_le_one
    (fun x hx ↦ hf0 x (Finset.mem_sdiff.mp hx).1)
    (fun x hx ↦ hf1 x (Finset.mem_sdiff.mp hx).1)
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg fun x hx ↦ hf0 x (hsub hx)
  calc (∏ x ∈ T \ S, f x) * ∏ x ∈ S, f x
      ≤ 1 * ∏ x ∈ S, f x := mul_le_mul_of_nonneg_right h1 hS
    _ = ∏ x ∈ S, f x := one_mul _

lemma sum_range_pow_eq (r : ℝ) (hr : r ≠ 1) (e : ℕ) :
    ∑ i ∈ range (e + 1), r ^ i = (1 - r ^ (e + 1)) / (1 - r) := by
  have h := geom_sum_mul r (e + 1)
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [eq_div_iff h1]
  linarith

lemma sum_Ico_pow_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : ℕ) :
    ∑ i ∈ Ico 1 (e + 1), r ^ i < r / (1 - r) := by
  have hsplit : ∑ i ∈ range (e + 1), r ^ i = 1 + ∑ i ∈ Ico 1 (e + 1), r ^ i := by
    rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ r ^ i) (show 1 ≤ e + 1 by omega)]
    simp
  have hgeom := sum_range_pow_eq r hr1.ne e
  have hpos : 0 < r ^ (e + 1) := pow_pos hr0 (e + 1)
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hlt : (1 - r ^ (e + 1)) / (1 - r) < 1 / (1 - r) := by
    apply div_lt_div_of_pos_right _ hden
    linarith
  have hdiff : 1 / (1 - r) - 1 = r / (1 - r) := by
    field_simp [hden.ne']; ring
  linarith

lemma local_two_w_ge {e : ℕ} (he : 10 ≤ e) :
    (2 : ℝ) - 1 / 1024 ≤ ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) := by
  have hcongr : ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) =
      ∑ i ∈ range (e + 1), ((2 : ℝ)⁻¹) ^ i := by
    refine sum_congr rfl fun i _ ↦ by rw [one_div, inv_pow]
  rw [hcongr, sum_range_pow_eq (2 : ℝ)⁻¹ (by norm_num)]
  have hpow : ((2 : ℝ)⁻¹) ^ (e + 1) ≤ ((2 : ℝ)⁻¹) ^ 11 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h11 : ((2 : ℝ)⁻¹) ^ 11 = 1 / 2048 := by norm_num
  have hden : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hden]
  linarith

lemma local_two_sqrt_lt (e : ℕ) :
    ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) < 2 + Real.sqrt 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_eq : ∀ i : ℕ, (1 / (2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2)⁻¹ ^ i := by
    intro i
    rw [sqrt_pow_eq (by norm_num : (0 : ℝ) ≤ 2), inv_pow, one_div]
    have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have h2i : (2 : ℝ) ^ i = (Real.sqrt 2 ^ i) ^ 2 := by
      conv_lhs => rw [h2, ← pow_mul, mul_comm, pow_mul]
    rw [h2i, sq]
    field_simp [hs2.ne']
  simp_rw [hr_eq]
  have hr1 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [sum_range_pow_eq _ hr1.ne]
  have hden : 0 < 1 - (Real.sqrt 2)⁻¹ := sub_pos.mpr hr1
  have hlt : (1 - (Real.sqrt 2)⁻¹ ^ (e + 1)) / (1 - (Real.sqrt 2)⁻¹) <
      1 / (1 - (Real.sqrt 2)⁻¹) := by
    apply div_lt_div_of_pos_right _ hden
    have : 0 < (Real.sqrt 2)⁻¹ ^ (e + 1) := pow_pos (inv_pos.mpr hs2) _
    linarith
  have heq : 1 / (1 - (Real.sqrt 2)⁻¹) = 2 + Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff hden.ne']
    have hmul : (2 + Real.sqrt 2) * (1 - (Real.sqrt 2)⁻¹) =
        2 + Real.sqrt 2 - 2 * (Real.sqrt 2)⁻¹ - Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by ring
    rw [hmul, mul_inv_cancel₀ hs2.ne']
    have h2inv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      calc (2 : ℝ) * (Real.sqrt 2)⁻¹
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [← sq, hsq]
        _ = Real.sqrt 2 := by rw [mul_assoc, mul_inv_cancel₀ hs2.ne', mul_one]
    linarith
  linarith

lemma sum_Ico_inv_prime_lt {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) < 1 / ((p : ℝ) - 1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hcongr : ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) =
      ∑ i ∈ Ico 1 (e + 1), ((p : ℝ)⁻¹) ^ i :=
    sum_congr rfl fun i _ ↦ by rw [one_div, inv_pow]
  rw [hcongr]
  have hlt := sum_Ico_pow_lt (inv_pos.mpr (by linarith : (0 : ℝ) < p))
    (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)) e
  have heq : (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  linarith

lemma sum_Ico_inv_sqrt_prime_lt {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) < 1 / (Real.sqrt p - 1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 1 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsp0 : 0 < Real.sqrt p := by linarith
  have hr_eq : ∀ i : ℕ, (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) = (Real.sqrt p)⁻¹ ^ i := by
    intro i
    rw [sqrt_pow_eq (by linarith : (0 : ℝ) ≤ p), inv_pow, one_div]
    have hp_sq : (p : ℝ) = Real.sqrt p ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hpi : (p : ℝ) ^ i = (Real.sqrt p ^ i) ^ 2 := by
      conv_lhs => rw [hp_sq, ← pow_mul, mul_comm, pow_mul]
    rw [hpi, sq]
    field_simp [hsp0.ne']
  simp_rw [hr_eq]
  have hlt := sum_Ico_pow_lt (inv_pos.mpr hsp0) (inv_lt_one_of_one_lt₀ hsp) e
  have heq : (Real.sqrt p)⁻¹ / (1 - (Real.sqrt p)⁻¹) = 1 / (Real.sqrt p - 1) := by
    have h1 : Real.sqrt p - 1 ≠ 0 := by linarith
    field_simp [hsp0.ne', h1]
  linarith

lemma prod_one_sub_inv_four_sq_ge (S : Finset ℕ) (hS : ∀ k ∈ S, 29 ≤ k) :
    (111 : ℝ) / 112 ≤ ∏ k ∈ S, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN, hsub⟩ : ∃ N, 29 ≤ N ∧ S ⊆ Icc 29 N :=
      ⟨S.max' hne, hS _ (S.max'_mem hne), fun k hk ↦ mem_Icc.mpr ⟨hS k hk, S.le_max' k hk⟩⟩
    have hle1 : ∀ k ∈ Icc 29 N, 0 ≤ 1 - 1 / (4 * (k : ℝ) ^ 2) ∧
        1 - 1 / (4 * (k : ℝ) ^ 2) ≤ 1 := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      constructor
      · have : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      · have : 0 ≤ 1 / (4 * (k : ℝ) ^ 2) := by positivity
        linarith
    have hmono : ∏ k ∈ Icc 29 N, (1 - 1 / (4 * (k : ℝ) ^ 2)) ≤
        ∏ k ∈ S, (1 - 1 / (4 * (k : ℝ) ^ 2)) :=
      prod_subset_ge_of_le_one hsub (fun k hk ↦ (hle1 k hk).1) (fun k hk ↦ (hle1 k hk).2)
    have hstep : ∀ k : ℕ, 29 ≤ k →
        (1 - 1 / (4 * ((k : ℝ) - 1))) / (1 - 1 / (4 * (k : ℝ))) ≤
          1 - 1 / (4 * (k : ℝ) ^ 2) := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast hk
      have hden1 : 0 < 1 - 1 / (4 * (k : ℝ)) := by
        have : 1 / (4 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      rw [div_le_iff₀ hden1]
      have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
      have h4k1 : (4 : ℝ) * ((k : ℝ) - 1) ≠ 0 := by linarith
      have h4k2 : (4 : ℝ) * (k : ℝ) ^ 2 ≠ 0 := by positivity
      have h1 : 1 - 1 / (4 * ((k : ℝ) - 1)) = (4 * (k : ℝ) - 5) / (4 * ((k : ℝ) - 1)) := by
        rw [show (4 * (k : ℝ) - 5) = 4 * ((k : ℝ) - 1) - 1 by ring, sub_div, div_self h4k1]
      have h2 : 1 - 1 / (4 * (k : ℝ)) = (4 * (k : ℝ) - 1) / (4 * (k : ℝ)) := by
        rw [sub_div, div_self h4k]
      have h3 : 1 - 1 / (4 * (k : ℝ) ^ 2) = (4 * (k : ℝ) ^ 2 - 1) / (4 * (k : ℝ) ^ 2) := by
        rw [sub_div, div_self h4k2]
      rw [h1, h2, h3, div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have htele : ∏ k ∈ Icc 29 N,
        ((1 - 1 / (4 * ((k : ℝ) - 1))) / (1 - 1 / (4 * (k : ℝ)))) =
        (1 - 1 / (4 * (28 : ℝ))) / (1 - 1 / (4 * (N : ℝ))) := by
      clear hsub hmono hle1 hS hne S
      induction N, hN using Nat.le_induction with
      | base => simp; norm_num
      | succ n hn ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih]
        have hpos : 0 < 1 - 1 / (4 * (n : ℝ)) := by
          have hnR : (29 : ℝ) ≤ n := by exact_mod_cast hn
          have : 1 / (4 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
        rw [hcast, div_mul_div_cancel₀ hpos.ne']
    have hprod_le : (1 - 1 / (4 * (28 : ℝ))) / (1 - 1 / (4 * (N : ℝ))) ≤
        ∏ k ∈ Icc 29 N, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
      rw [← htele]
      refine Finset.prod_le_prod (fun k hk ↦ ?_) (fun k hk ↦ hstep k (mem_Icc.mp hk).1)
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      apply div_nonneg
      · have : 1 / (4 * ((k : ℝ) - 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · have : 1 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
    have hN_ge : (111 : ℝ) / 112 ≤ (1 - 1 / (4 * (28 : ℝ))) / (1 - 1 / (4 * (N : ℝ))) := by
      have hNR : (29 : ℝ) ≤ N := by exact_mod_cast hN
      have hden : 0 < 1 - 1 / (4 * (N : ℝ)) := by
        have : 1 / (4 * (N : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hden_le : 1 - 1 / (4 * (N : ℝ)) ≤ 1 := by
        have : 0 ≤ 1 / (4 * (N : ℝ)) := by positivity
        linarith
      rw [le_div_iff₀ hden]
      nlinarith
    exact hN_ge.trans (hprod_le.trans hmono)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; norm_num

lemma prod_ratio_abs_le (S : Finset ℕ) (hS : ∀ k ∈ S, 29 ≤ k) :
    ∏ k ∈ S, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤ 57 / 56 := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN, hsub⟩ : ∃ N, 29 ≤ N ∧ S ⊆ Icc 29 N :=
      ⟨S.max' hne, hS _ (S.max'_mem hne), fun k hk ↦ mem_Icc.mpr ⟨hS k hk, S.le_max' k hk⟩⟩
    have hge1 : ∀ k ∈ Icc 29 N, 1 ≤ (4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1) := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      rw [one_le_div (by nlinarith)]; linarith
    have hmono : ∏ k ∈ S, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤
        ∏ k ∈ Icc 29 N, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) :=
      prod_subset_le_of_one_le hsub hge1
    have hstep : ∀ k : ℕ, 29 ≤ k →
        (4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1) ≤
          (1 - 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) - 1)) := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast hk
      have h2k1 : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by linarith
      have h2km1 : (2 : ℝ) * (k : ℝ) - 1 ≠ 0 := by linarith
      have hnum : 1 - 1 / (2 * (k : ℝ) + 1) = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
        field_simp [h2k1]; ring
      have hden : 1 - 1 / (2 * (k : ℝ) - 1) = (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) := by
        field_simp [h2km1]; ring
      rw [hnum, hden, div_div_div_eq]
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    have htele : ∏ k ∈ Icc 29 N,
        ((1 - 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) - 1))) =
        (1 - 1 / (2 * (N : ℝ) + 1)) / (1 - 1 / (57 : ℝ)) := by
      clear hsub hmono hge1 hS hne S
      induction N, hN using Nat.le_induction with
      | base => simp; norm_num
      | succ n hn ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih]
        have hnR : (29 : ℝ) ≤ n := by exact_mod_cast hn
        have hpos : 0 < 1 - 1 / (2 * (n : ℝ) + 1) := by
          have : 1 / (2 * (n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        have hcast : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hpos.ne']
    have hprod_le : ∏ k ∈ Icc 29 N, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤
        (1 - 1 / (2 * (N : ℝ) + 1)) / (1 - 1 / (57 : ℝ)) := by
      rw [← htele]
      refine Finset.prod_le_prod (fun k hk ↦ ?_) (fun k hk ↦ hstep k (mem_Icc.mp hk).1)
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      exact div_nonneg (by nlinarith) (by nlinarith)
    have hN_le : (1 - 1 / (2 * (N : ℝ) + 1)) / (1 - 1 / (57 : ℝ)) ≤ 57 / 56 := by
      have hNR : (29 : ℝ) ≤ N := by exact_mod_cast hN
      have h1 : 1 - 1 / (2 * (N : ℝ) + 1) ≤ 1 := by
        have : 0 ≤ 1 / (2 * (N : ℝ) + 1) := by positivity
        linarith
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 57)]
      linarith
    exact hmono.trans (hprod_le.trans hN_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; norm_num

lemma div_factor_le_rpow {p : ℕ} (hp : 101 ≤ p) :
    1 + 1 / (Real.sqrt p - 1) ≤ (p : ℝ) ^ ((1 : ℝ) / 32) := by
  have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 10 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlog : (4 : ℝ) ≤ Real.log p := by
    have h1 : Real.exp 4 ≤ 101 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
        _ ≤ 101 := by norm_num
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) (h1.trans hpR)
  have hinv : 1 / (Real.sqrt p - 1) ≤ Real.log p / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  calc 1 + 1 / (Real.sqrt p - 1)
      ≤ Real.exp (1 / (Real.sqrt p - 1)) := by linarith [Real.add_one_le_exp (1 / (Real.sqrt p - 1))]
    _ ≤ Real.exp (Real.log p / 32) := Real.exp_le_exp.mpr hinv
    _ = (p : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [Real.rpow_def_of_pos (by linarith)]; ring_nf

lemma prod_sqrt_ndiv_tail_le (S : Finset ℕ) (hS : ∀ k ∈ S, 100 ≤ k) :
    ∏ k ∈ S, ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
      (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤ 100 / 91 := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN, hsub⟩ : ∃ N, 100 ≤ N ∧ S ⊆ Icc 100 N :=
      ⟨S.max' hne, hS _ (S.max'_mem hne), fun k hk ↦ mem_Icc.mpr ⟨hS k hk, S.le_max' k hk⟩⟩
    have hge1 : ∀ k ∈ Icc 100 N,
        1 ≤ (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
      intro k hk
      have hkR : (100 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      have hsp : 14 < Real.sqrt (2 * (k : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
      have hden : 0 < 1 - 1 / (4 * (k : ℝ) ^ 2) := by
        have : 1 / (4 * (k : ℝ) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      rw [one_le_div hden]
      have ha : 0 ≤ 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1)) := by
        apply div_nonneg zero_le_one; nlinarith
      have hb : 0 ≤ 1 / (4 * (k : ℝ) ^ 2) := by positivity
      linarith
    have hmono : ∏ k ∈ S, ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤
        ∏ k ∈ Icc 100 N, ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2))) :=
      prod_subset_le_of_one_le hsub hge1
    have hterm_le : ∀ k : ℕ, 100 ≤ k →
        (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2)) ≤
          Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) := by
      intro k hk
      have hkR : (100 : ℝ) ≤ k := by exact_mod_cast hk
      have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hsk_ge : (10 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      have hsk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hsp : 14 < Real.sqrt (2 * (k : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
      have hden : 0 < 1 - 1 / (4 * (k : ℝ) ^ 2) := by
        have : 1 / (4 * (k : ℝ) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      have hdiff_ge : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
          1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) := by
        have h1 : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
        have hsq : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k : ℝ) - 1) ^ 2 = 1 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
        have hdiff_eq : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
            1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
          field_simp [hsk.ne', hsk1.ne']
          linarith [hsq]
        rw [hdiff_eq]
        apply one_div_le_one_div_of_le (by positivity)
        have hprod1 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k)]
        have hsum1 : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by
          linarith
        nlinarith
      have hsqrt_cmp : (13 / 5 : ℝ) * Real.sqrt (k : ℝ) ≤ 2 * (Real.sqrt (2 * (k : ℝ) + 1) - 1) := by
        have h1 : (13 / 10 : ℝ) * Real.sqrt (k : ℝ) + 1 ≤ Real.sqrt (2 * (k : ℝ) + 1) := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k)]
        linarith
      have hden2_pos : 0 < (2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1) := by nlinarith
      have ha_le : 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1)) ≤
          (5 / 13 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [div_le_div_iff₀ hden2_pos (by positivity)]
        nlinarith
      have hb_le : 1 / (4 * (k : ℝ) ^ 2) ≤ (1 / 40 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hksq : (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        nlinarith [hksq]
      have hden_ge : (999 / 1000 : ℝ) ≤ 1 - 1 / (4 * (k : ℝ) ^ 2) := by
        have : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hquot : (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2)) ≤
          1 + (85 / 100 : ℝ) * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := by
        rw [div_le_iff₀ hden]
        have hinv_pos : 0 < 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by positivity
        have hhalf : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) =
            (1 / 2 : ℝ) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
        have hsum_ab : 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1)) +
            1 / (4 * (k : ℝ) ^ 2) ≤
            (999 / 1000 : ℝ) * ((85 / 100 : ℝ) * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)))) := by
          rw [hhalf]
          have h1 : (5 / 13 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) +
              (1 / 40 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) =
              (213 / 520 : ℝ) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
          nlinarith
        nlinarith
      calc (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
            (1 - 1 / (4 * (k : ℝ) ^ 2))
          ≤ 1 + (85 / 100 : ℝ) * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := hquot
        _ ≤ 1 + (85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
            linarith
        _ ≤ Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) := by
            linarith [Real.add_one_le_exp ((85 / 100 : ℝ) *
              (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)))]
    have hprod_le : ∏ k ∈ Icc 100 N,
        ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤
        Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ))) := by
      have htele : ∑ k ∈ Icc 100 N,
          ((85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) =
          (85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        clear hsub hmono hge1 hS hne S
        induction N, hN using Nat.le_induction with
        | base => simp; norm_num
        | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
          rw [hcast]; ring
      rw [← htele, Real.exp_sum]
      exact Finset.prod_le_prod (fun k hk ↦ (zero_le_one.trans (hge1 k hk)))
        (fun k hk ↦ hterm_le k (mem_Icc.mp hk).1)
    have hexp_le : Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ))) ≤
        100 / 91 := by
      have hs99 : (99 / 10 : ℝ) ≤ Real.sqrt 99 := Real.le_sqrt_of_sq_le (by norm_num)
      have hinv99 : 1 / Real.sqrt 99 ≤ 10 / 99 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hinvN : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
      have hx : (85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ)) ≤ 9 / 100 := by
        nlinarith
      have h1 : Real.exp (9 / 100 : ℝ) ≤ 100 / 91 := by
        have hneg : (91 / 100 : ℝ) ≤ Real.exp (-(9 / 100 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(9 / 100 : ℝ))]
        have hmul : (91 / 100 : ℝ) * Real.exp (9 / 100 : ℝ) ≤ 1 := by
          calc (91 / 100 : ℝ) * Real.exp (9 / 100 : ℝ)
              ≤ Real.exp (-(9 / 100 : ℝ)) * Real.exp (9 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right hneg (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        linarith
      exact (Real.exp_le_exp.mpr hx).trans h1
    exact hmono.trans (hprod_le.trans hexp_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; norm_num

noncomputable def wFn (m p i : ℕ) : ℝ :=
  if i = 0 then (1 : ℝ)
  else (if p ∣ 2 * m then (1 : ℝ) else -1 / ((p : ℝ) - 1)) / (p : ℝ) ^ i

noncomputable def Sw (m p e : ℕ) : ℝ :=
  ∑ i ∈ range (e + 1), wFn m p i

noncomputable def Sabs (m p e : ℕ) : ℝ :=
  ∑ i ∈ range (e + 1), |wFn m p i|

noncomputable def Ssqrt (m p e : ℕ) : ℝ :=
  ∑ i ∈ range (e + 1), |wFn m p i| * Real.sqrt ((p : ℝ) ^ i)

lemma le_factorization_factorial {D p k : ℕ} (hp : p.Prime) (hk : p ^ k ≤ D) :
    k ≤ D.factorial.factorization p := by
  have hdvd : p ^ k ∣ D.factorial := Nat.dvd_factorial (pow_pos hp.pos k) hk
  exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero D)).mp hdvd

lemma mem_primeFactors_factorial {D p : ℕ} (hp : p.Prime) (hD : p ≤ D) :
    p ∈ D.factorial.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos hD, Nat.factorial_ne_zero D⟩

lemma wFn_two (m i : ℕ) : wFn m 2 i = 1 / (2 : ℝ) ^ i := by
  unfold wFn
  split_ifs with hi hd
  · subst hi; norm_num
  · rfl
  · exact absurd (dvd_mul_right 2 m) hd

lemma Sw_two_ge (m : ℕ) {e : ℕ} (he : 10 ≤ e) :
    (2047 : ℝ) / 1024 ≤ Sw m 2 e := by
  unfold Sw
  simp_rw [wFn_two]
  have h := local_two_w_ge he
  linarith

lemma Sabs_two_eq (m e : ℕ) : Sabs m 2 e = Sw m 2 e := by
  unfold Sabs Sw
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wFn_two, abs_of_nonneg (by positivity)]

lemma Ssqrt_two_lt (m e : ℕ) : Ssqrt m 2 e < 2 + Real.sqrt 2 := by
  unfold Ssqrt
  simp only [Nat.cast_ofNat]
  have hcongr : ∑ i ∈ range (e + 1), |wFn m 2 i| * Real.sqrt ((2 : ℝ) ^ i) =
      ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [wFn_two, abs_of_nonneg (by positivity)]
  rw [hcongr]
  exact local_two_sqrt_lt e

lemma wFn_of_dvd {m p : ℕ} (hd : p ∣ 2 * m) (i : ℕ) :
    wFn m p i = 1 / (p : ℝ) ^ i := by
  unfold wFn
  split_ifs with hi
  · subst hi; simp
  · rfl

lemma Sw_of_dvd_ge_one {m p : ℕ} (hd : p ∣ 2 * m) (e : ℕ) :
    1 ≤ Sw m p e := by
  unfold Sw
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ wFn m p i) (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, wFn m p i = 1 := by simp [wFn]
  have hnn : 0 ≤ ∑ i ∈ Ico 1 (e + 1), wFn m p i :=
    sum_nonneg fun i _ ↦ by rw [wFn_of_dvd hd]; positivity
  linarith

lemma Sw_of_dvd_ge_five {m p : ℕ} (hd : p ∣ 2 * m) {e : ℕ} (he : 4 ≤ e) :
    1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 ≤ Sw m p e := by
  unfold Sw
  have hsub : range 5 ⊆ range (e + 1) := range_mono (by omega)
  have hle : ∑ i ∈ range 5, wFn m p i ≤ ∑ i ∈ range (e + 1), wFn m p i :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by rw [wFn_of_dvd hd]; positivity
  have h5 : ∑ i ∈ range 5, wFn m p i =
      1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 := by
    simp_rw [wFn_of_dvd hd]
    simp [Finset.sum_range_succ]
  linarith

lemma Sabs_of_dvd_eq {m p : ℕ} (hd : p ∣ 2 * m) (e : ℕ) :
    Sabs m p e = Sw m p e := by
  unfold Sabs Sw
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wFn_of_dvd hd, abs_of_nonneg (by positivity)]

lemma Ssqrt_of_dvd_lt {m p : ℕ} (hp : 3 ≤ p) (hd : p ∣ 2 * m) (e : ℕ) :
    Ssqrt m p e < 1 + 1 / (Real.sqrt p - 1) := by
  unfold Ssqrt
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ |wFn m p i| * Real.sqrt ((p : ℝ) ^ i))
    (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) =
      ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [wFn_of_dvd hd, abs_of_nonneg (by positivity)]
  rw [h0, htail]
  linarith [sum_Ico_inv_sqrt_prime_lt hp e]

lemma wFn_of_not_dvd {m p i : ℕ} (hnd : ¬ (p ∣ 2 * m)) (hi : i ≠ 0) :
    wFn m p i = -(1 / ((p : ℝ) - 1)) * (1 / (p : ℝ) ^ i) := by
  unfold wFn
  rw [if_neg hi, if_neg hnd]
  ring

lemma Sw_of_not_dvd_gt {m p : ℕ} (hp : 3 ≤ p) (hnd : ¬ (p ∣ 2 * m)) (e : ℕ) :
    1 - 1 / ((p : ℝ) - 1) ^ 2 < Sw m p e := by
  unfold Sw
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ wFn m p i) (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, wFn m p i = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), wFn m p i =
      -(1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    exact wFn_of_not_dvd hnd (by have := (mem_Ico.mp hi).1; omega)
  rw [h0, htail]
  have hlt := sum_Ico_inv_prime_lt hp e
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos zero_lt_one hp1
  have hmul : (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) <
      (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := mul_lt_mul_of_pos_left hlt hpos
  have hsq : (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) ^ 2 := by
    rw [one_div_mul_one_div, sq]
  linarith

lemma Sabs_of_not_dvd_lt {m p : ℕ} (hp : 3 ≤ p) (hnd : ¬ (p ∣ 2 * m)) (e : ℕ) :
    Sabs m p e < 1 + 1 / ((p : ℝ) - 1) ^ 2 := by
  unfold Sabs
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ |wFn m p i|) (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, |wFn m p i| = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), |wFn m p i| =
      (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [wFn_of_not_dvd hnd (by have := (mem_Ico.mp hi).1; omega), abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg zero_le_one hp1.le),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ i)]
  rw [h0, htail]
  have hlt := sum_Ico_inv_prime_lt hp e
  have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos zero_lt_one hp1
  have hmul : (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) <
      (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := mul_lt_mul_of_pos_left hlt hpos
  have hsq : (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) ^ 2 := by
    rw [one_div_mul_one_div, sq]
  linarith

lemma Ssqrt_of_not_dvd_lt {m p : ℕ} (hp : 3 ≤ p) (hnd : ¬ (p ∣ 2 * m)) (e : ℕ) :
    Ssqrt m p e < 1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
  unfold Ssqrt
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ |wFn m p i| * Real.sqrt ((p : ℝ) ^ i))
    (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) =
      (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [wFn_of_not_dvd hnd (by have := (mem_Ico.mp hi).1; omega), abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg zero_le_one hp1.le),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ i), mul_assoc]
  rw [h0, htail]
  have hlt := sum_Ico_inv_sqrt_prime_lt hp e
  have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos zero_lt_one hp1
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  have heq : (1 / ((p : ℝ) - 1)) * (1 / (Real.sqrt p - 1)) =
      1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := one_div_mul_one_div _ _
  linarith

lemma Sw_odd_ge {m p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ Sw m p e := by
  by_cases hd : p ∣ 2 * m
  · have h1 := Sw_of_dvd_ge_one hd e
    have hnn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact (Sw_of_not_dvd_gt hp hd e).le

lemma Sw_odd_pos {m p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < Sw m p e := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  linarith [Sw_odd_ge (m := m) hp e]

lemma Sabs_div_Sw_le {m p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    Sabs m p e / Sw m p e ≤ (((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hSw : 0 < Sw m p e := Sw_odd_pos hp e
  by_cases hd : p ∣ 2 * m
  · rw [Sabs_of_dvd_eq hd e, div_self hSw.ne']
    rw [one_le_div (by nlinarith)]; linarith
  · have hnum := (Sabs_of_not_dvd_lt hp hd e).le
    have hden := (Sw_of_not_dvd_gt hp hd e).le
    have hden_pos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    have h1 : Sabs m p e / Sw m p e ≤ (1 + 1 / ((p : ℝ) - 1) ^ 2) / (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    have heq : (1 + 1 / ((p : ℝ) - 1) ^ 2) / (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        (((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1) := by
      have hne : ((p : ℝ) - 1) ^ 2 ≠ 0 := by nlinarith
      have h1' : 1 + 1 / ((p : ℝ) - 1) ^ 2 = (((p : ℝ) - 1) ^ 2 + 1) / ((p : ℝ) - 1) ^ 2 := by
        rw [add_div, div_self hne]
      have h2' : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (((p : ℝ) - 1) ^ 2 - 1) / ((p : ℝ) - 1) ^ 2 := by
        rw [sub_div, div_self hne]
      rw [h1', h2', div_div_div_cancel_right₀ hne]
    linarith

lemma half_sub_one_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    Set.InjOn (fun p ↦ (p - 1) / 2) (S : Set ℕ) := by
  intro p hp q hq heq
  dsimp only at heq
  have hp_odd : p % 2 = 1 := (hS p hp).1.eq_two_or_odd.resolve_left (by have := (hS p hp).2; omega)
  have hq_odd : q % 2 = 1 := (hS q hq).1.eq_two_or_odd.resolve_left (by have := (hS q hq).2; omega)
  omega

lemma odd_prime_sub_one_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((p : ℝ) - 1) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hnat : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hcast
  exact hcast

lemma odd_prime_eq_two_mul_add_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℝ) = 2 * (((p - 1) / 2 : ℕ) : ℝ) + 1 := by
  linarith [odd_prime_sub_one_eq hp hp3]

def small53Set : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}

lemma small53Set_eq_filter :
    small53Set = (Finset.Icc 3 58).filter Nat.Prime := by decide

lemma small53_prod_lower :
    (2047 : ℝ) / 1024 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (111 / 112) >
      131 / 100 := by
  simp only [small53Set, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num

lemma small53_prod_abs_upper :
    (∏ p ∈ small53Set, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1))) * (57 / 56) ≤
      217 / 100 := by
  simp only [small53Set, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num

def pow32 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x16 * x16

lemma pow32_eq (x : ℕ) : pow32 x = x ^ 32 := by
  dsimp [pow32]; ring

def small97Table : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (3, 1732, 1034, 22441),
    (5, 2236, 1051, 13775),
    (7, 2645, 1062, 12979),
    (11, 3316, 1077, 12086),
    (13, 3605, 1083, 11796),
    (17, 4123, 1092, 11379),
    (19, 4358, 1096, 11218),
    (23, 4795, 1102, 10968),
    (29, 5385, 1110, 10683),
    (31, 5567, 1113, 10599),
    (37, 6082, 1119, 10406),
    (41, 6403, 1123, 10296),
    (43, 6557, 1124, 10254),
    (47, 6855, 1127, 10168),
    (53, 7280, 1132, 10048),
    (59, 7681, 1135, 10029),
    (61, 7810, 1137, 10028),
    (67, 8185, 1140, 10024),
    (71, 8426, 1142, 10022),
    (73, 8544, 1143, 10021),
    (79, 8888, 1146, 10018),
    (83, 9110, 1148, 10017),
    (89, 9433, 1150, 10015),
    (97, 9848, 1153, 10013) ]

def checkRow (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let p := t.1
  let s := t.2.1
  let r := t.2.2.1
  let ub := t.2.2.2
  let pm1 := p - 1
  let sw5_num := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  let p4 := p ^ 4
  decide (p.Prime ∧ 3 ≤ p ∧ p ≤ 97 ∧ 1000 < s ∧ 1000 < r ∧
    s * s ≤ p * 1000000 ∧
    pow32 r ≤ p * pow32 1000 ∧
    10000 * (pm1 * (s - 1000) + 1000) * pm1 ≤ ub * (s - 1000) * (pm1 * pm1 - 1) ∧
    10000 * s * p4 * 1000 ≤ ub * (s - 1000) * sw5_num * r)

lemma small97Table_check : small97Table.all checkRow = true := by decide

def small97Set : Finset ℕ := (small97Table.map Prod.fst).toFinset

lemma small97Set_eq_filter :
    small97Set = (Finset.Icc 3 100).filter Nat.Prime := by decide

lemma small97Table_nodup : (small97Table.map Prod.fst).Nodup := by decide

def mid199Sieve : Finset ℕ :=
  (Finset.Icc 101 199).filter fun n ↦
    n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 11 ≠ 0 ∧ n % 13 ≠ 0

lemma mid199Sieve_card : mid199Sieve.card = 21 := by decide

lemma small97Table_prod_le :
    (small97Table.map (fun t ↦ (t.2.2.2 : ℝ) / 10000)).prod ≤ 1037 / 100 := by
  dsimp [small97Table]
  norm_num

lemma le_rpow_inv32 {r p : ℝ} (hr : 0 ≤ r) (h : r ^ 32 ≤ p) :
    r ≤ p ^ ((1 : ℝ) / 32) := by
  have h1 : (r ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) ≤ p ^ ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow (pow_nonneg hr 32) h (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr] at h1
  norm_num at h1
  exact h1

noncomputable def normRatio (m p e : ℕ) : ℝ :=
  Ssqrt m p e / (Sw m p e * (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1))

lemma normRatio_nonneg {m p : ℕ} (e : ℕ) (hSw : 0 < Sw m p e) :
    0 ≤ normRatio m p e := by
  unfold normRatio Ssqrt
  apply div_nonneg
  · exact sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  · apply mul_nonneg hSw.le
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · norm_num

lemma normRatio_le_of_checkRow {t : ℕ × ℕ × ℕ × ℕ} (ht : checkRow t = true)
    (m : ℕ) {e : ℕ} (he : 4 ≤ e) :
    normRatio m t.1 e ≤ (t.2.2.2 : ℝ) / 10000 := by
  obtain ⟨p, s, r, ub⟩ := t
  simp only [checkRow, decide_eq_true_eq] at ht
  rcases ht with ⟨_, hp3, _, hs1000, hr1000, hs_sq, hr_pow, hndiv_nat, hdiv_nat⟩
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hsR : (1000 : ℝ) < s := by exact_mod_cast hs1000
  have hrR : (1000 : ℝ) < r := by exact_mod_cast hr1000
  have hs_le_sqrt : (s : ℝ) / 1000 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have hsqR : (s : ℝ) * (s : ℝ) ≤ (p : ℝ) * 1000000 := by exact_mod_cast hs_sq
    nlinarith only [hsqR]
  have hr_le_rpow : (r : ℝ) / 1000 ≤ (p : ℝ) ^ ((1 : ℝ) / 32) := by
    apply le_rpow_inv32 (by positivity)
    rw [pow32_eq, pow32_eq] at hr_pow
    have hrR32 : (r : ℝ) ^ 32 ≤ (p : ℝ) * (1000 : ℝ) ^ 32 := by exact_mod_cast hr_pow
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hrR32
  clear hr_pow hs_sq
  have hs_gt1 : (1 : ℝ) < (s : ℝ) / 1000 := by linarith
  have hsqrt_sub : (s : ℝ) / 1000 - 1 ≤ Real.sqrt p - 1 := by linarith
  unfold normRatio
  by_cases hd : p ∣ 2 * m
  · rw [if_pos hd]
    have hnum : Ssqrt m p e ≤ 1 + 1 / ((s : ℝ) / 1000 - 1) := by
      have h1 := (Ssqrt_of_dvd_lt hp3 hd e).le
      have h2 : 1 / (Real.sqrt p - 1) ≤ 1 / ((s : ℝ) / 1000 - 1) :=
        one_div_le_one_div_of_le (by linarith) hsqrt_sub
      linarith
    have hsw : 1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 ≤ Sw m p e :=
      Sw_of_dvd_ge_five hd he
    have hden : (1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
        ((r : ℝ) / 1000) ≤ Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32) :=
      mul_le_mul hsw hr_le_rpow (by positivity) (by linarith [Sw_of_dvd_ge_one hd e])
    have hstep1 : Ssqrt m p e / (Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32)) ≤
        (1 + 1 / ((s : ℝ) / 1000 - 1)) /
          ((1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
            ((r : ℝ) / 1000)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hstep2 : (1 + 1 / ((s : ℝ) / 1000 - 1)) /
        ((1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
          ((r : ℝ) / 1000)) ≤ (ub : ℝ) / 10000 := by
      have hdivR : (10000 : ℝ) * (s : ℝ) * (p : ℝ) ^ 4 * 1000 ≤
          (ub : ℝ) * ((s : ℝ) - 1000) *
            ((p : ℝ) ^ 4 + (p : ℝ) ^ 3 + (p : ℝ) ^ 2 + (p : ℝ) + 1) * (r : ℝ) := by
        have hcast : ((10000 * s * p ^ 4 * 1000 : ℕ) : ℝ) ≤
            ((ub * (s - 1000) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * r : ℕ) : ℝ) := by
          exact_mod_cast hdiv_nat
        push_cast [Nat.cast_sub (by omega : 1000 ≤ s)] at hcast
        linarith
      have hlhs : 1 + 1 / ((s : ℝ) / 1000 - 1) = (s : ℝ) / ((s : ℝ) - 1000) := by
        have hne : (s : ℝ) - 1000 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hsw_eq : 1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 =
          ((p : ℝ) ^ 4 + (p : ℝ) ^ 3 + (p : ℝ) ^ 2 + (p : ℝ) + 1) / (p : ℝ) ^ 4 := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0]
      rw [hlhs, hsw_eq, div_mul_div_comm, div_div_div_eq,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hstep1.trans hstep2
  · rw [if_neg hd, mul_one]
    clear hdiv_nat
    have hnum : Ssqrt m p e ≤ 1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) := by
      have h1 := (Ssqrt_of_not_dvd_lt hp3 hd e).le
      have h2 : 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) ≤
          1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) := by
        apply one_div_le_one_div_of_le (by nlinarith only [hpR, hs_gt1])
        exact mul_le_mul_of_nonneg_left hsqrt_sub (by linarith)
      linarith
    have hden_pos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith only [hpR]) (by norm_num)]; nlinarith only [hpR]
      linarith
    have hnum_nn : 0 ≤ 1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) := by
      have : 0 ≤ 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) :=
        div_nonneg zero_le_one (by nlinarith only [hpR, hs_gt1])
      linarith
    have hstep1 : Ssqrt m p e / Sw m p e ≤
        (1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1))) / (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
      div_le_div₀ hnum_nn hnum hden_pos (Sw_of_not_dvd_gt hp3 hd e).le
    have hstep2 : (1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1))) /
        (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ (ub : ℝ) / 10000 := by
      have hndivR : (10000 : ℝ) * (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) * ((p : ℝ) - 1) ≤
          (ub : ℝ) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) * ((p : ℝ) - 1) - 1) := by
        have hcast : ((10000 * ((p - 1) * (s - 1000) + 1000) * (p - 1) : ℕ) : ℝ) ≤
            ((ub * (s - 1000) * ((p - 1) * (p - 1) - 1) : ℕ) : ℝ) := by
          exact_mod_cast hndiv_nat
        have hpm1 : 1 ≤ (p - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
        push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1000 ≤ s),
          Nat.cast_sub hpm1] at hcast
        linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hsne : (s : ℝ) - 1000 ≠ 0 := by linarith
      have hnum_eq : 1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) =
          (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) / (((p : ℝ) - 1) * ((s : ℝ) - 1000)) := by
        field_simp [hp1, hsne]
      have hden_eq : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (((p : ℝ) - 1) ^ 2 - 1) / ((p : ℝ) - 1) ^ 2 := by
        field_simp [hp1]
      have hden_pos2 : 0 < ((p : ℝ) - 1) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) ^ 2 - 1) := by
        have ha : (0 : ℝ) < ((p : ℝ) - 1) * ((s : ℝ) - 1000) := mul_pos (by linarith) (by linarith)
        have hb : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 - 1 := by nlinarith only [hpR]
        exact mul_pos ha hb
      rw [hnum_eq, hden_eq, div_div_div_eq, div_le_div_iff₀ hden_pos2 (by norm_num)]
      have hfactor : (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) * ((p : ℝ) - 1) ^ 2 * 10000 =
          ((p : ℝ) - 1) * (10000 * (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) * ((p : ℝ) - 1)) := by
        ring
      have hfactor2 : (ub : ℝ) * (((p : ℝ) - 1) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) ^ 2 - 1)) =
          ((p : ℝ) - 1) * ((ub : ℝ) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) * ((p : ℝ) - 1) - 1)) := by
        ring
      rw [hfactor, hfactor2]
      exact mul_le_mul_of_nonneg_left hndivR (by linarith)
    exact hstep1.trans hstep2

lemma normRatio_le_ndiv {m p : ℕ} (hp : 101 ≤ p) (e : ℕ) :
    normRatio m p e ≤
      (1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hp3 : 3 ≤ p := by omega
  have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 10 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hden_pos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    linarith
  unfold normRatio
  by_cases hd : p ∣ 2 * m
  · rw [if_pos hd]
    have hdiv1 : Ssqrt m p e / (Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32)) ≤ 1 := by
      have hsw1 : 1 ≤ Sw m p e := Sw_of_dvd_ge_one hd e
      have hrp_pos : (0 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_pos_of_pos (by linarith) _
      rw [div_le_one (mul_pos (by linarith) hrp_pos)]
      calc Ssqrt m p e ≤ 1 + 1 / (Real.sqrt p - 1) := (Ssqrt_of_dvd_lt hp3 hd e).le
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 32) := div_factor_le_rpow hp
        _ = 1 * (p : ℝ) ^ ((1 : ℝ) / 32) := (one_mul _).symm
        _ ≤ Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32) :=
            mul_le_mul_of_nonneg_right hsw1 hrp_pos.le
    have hge1 : 1 ≤ (1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) /
        (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [one_le_div hden_pos]
      have ha : (0 : ℝ) ≤ 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
        apply div_nonneg zero_le_one; nlinarith
      have hb : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    exact hdiv1.trans hge1
  · rw [if_neg hd, mul_one]
    have hnum_nn : 0 ≤ 1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
      have : 0 ≤ 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
        apply div_nonneg zero_le_one; nlinarith
      linarith
    exact div_le_div₀ hnum_nn (Ssqrt_of_not_dvd_lt hp3 hd e).le hden_pos
      (Sw_of_not_dvd_gt hp3 hd e).le

lemma normRatio_le_uniform_101 {m p : ℕ} (hp : 101 ≤ p) (e : ℕ) :
    normRatio m p e ≤ (1 + 1 / 900 : ℝ) / (1 - 1 / 10000) := by
  have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 10 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have h1 := normRatio_le_ndiv (m := m) hp e
  have hnum : 1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) ≤ 1 + 1 / 900 := by
    have : 900 ≤ ((p : ℝ) - 1) * (Real.sqrt p - 1) := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 900) this
    linarith
  have hden : 1 - 1 / 10000 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    have : (10000 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000) this
    linarith
  exact h1.trans (div_le_div₀ (by norm_num) hnum (by norm_num) hden)

lemma normRatio_two_le (m : ℕ) {e : ℕ} (he : 10 ≤ e) :
    normRatio m 2 e ≤ (2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000)) := by
  unfold normRatio
  rw [if_pos (dvd_mul_right 2 m)]
  have hnum : Ssqrt m 2 e ≤ 2 + 14143 / 10000 := by
    have hsqrt2 : Real.sqrt 2 ≤ 14143 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [Ssqrt_two_lt m e]
  have hsw : (2047 : ℝ) / 1024 ≤ Sw m 2 e := Sw_two_ge m he
  have hr2 : (1021 : ℝ) / 1000 ≤ (2 : ℝ) ^ ((1 : ℝ) / 32) := by
    apply le_rpow_inv32 (by norm_num)
    norm_num
  have hden : ((2047 : ℝ) / 1024) * (1021 / 1000) ≤ Sw m 2 e * (2 : ℝ) ^ ((1 : ℝ) / 32) :=
    mul_le_mul hsw hr2 (by norm_num) (by linarith)
  exact div_le_div₀ (by norm_num) hnum (by norm_num) hden

lemma prod_div_rpow_le {m D : ℕ} (hm : 0 < m) (hD : 1000000000 ≤ D)
    (hbound : (2 * m) ^ 3 < (D + 1) ^ 8) :
    ∏ p ∈ D.factorial.primeFactors, (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1) ≤
      (1 + 1 / 10 ^ 9 : ℝ) * Real.exp (Real.log D / 12) := by
  let S := D.factorial.primeFactors.filter (fun p ↦ p ∣ 2 * m)
  have hfilter : ∏ p ∈ D.factorial.primeFactors,
      (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1) =
      ∏ p ∈ S, (p : ℝ) ^ ((1 : ℝ) / 32) := by
    rw [Finset.prod_filter]
  rw [hfilter]
  have hprod_dvd : ∏ p ∈ S, p ∣ 2 * m := by
    refine Finset.prod_primes_dvd (2 * m) ?_ ?_
    · intro p hp; exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2
  have hprod_le_nat : ∏ p ∈ S, p ≤ 2 * m := Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_eq : ∏ p ∈ S, (p : ℝ) ^ ((1 : ℝ) / 32) =
      ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 32) := by
    rw [Nat.cast_prod, Real.finsetProd_rpow S (fun p : ℕ ↦ (p : ℝ)) (fun p _ ↦ by positivity)]
  rw [hprod_eq]
  have h1 : ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 32) ≤ ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod_le_nat) (by norm_num)
  have h2 : ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 32) ≤ ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) := by
    have hpow : (((2 * m : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 96) ≤
        (((D + 1 : ℕ) : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 96) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact_mod_cast hbound.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    push_cast at hpow ⊢
    exact hpow
  have hDR : (1000000000 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have h3 : ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤
      (1 + 1 / 10 ^ 9 : ℝ) * Real.exp (Real.log D / 12) := by
    have hsplit : ((D + 1 : ℕ) : ℝ) = ((D + 1 : ℝ) / D) * (D : ℝ) := by
      push_cast; field_simp [hDpos.ne']
    rw [hsplit, Real.mul_rpow (by positivity) hDpos.le]
    have hD_rpow : (D : ℝ) ^ ((1 : ℝ) / 12) = Real.exp (Real.log D / 12) := by
      rw [Real.rpow_def_of_pos hDpos]; ring_nf
    rw [hD_rpow]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hratio : (D + 1 : ℝ) / D ≤ 1 + 1 / 10 ^ 9 := by
      rw [add_div, div_self hDpos.ne']
      have : (1 : ℝ) / D ≤ 1 / 10 ^ 9 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc ((D + 1 : ℝ) / D) ^ ((1 : ℝ) / 12)
        ≤ (1 + 1 / 10 ^ 9 : ℝ) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow (by positivity) hratio (by norm_num)
      _ ≤ (1 + 1 / 10 ^ 9 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 + 1 / 10 ^ 9 := Real.rpow_one _
  exact h1.trans (h2.trans h3)

theorem goldbach_euler_H4 :
    CoreEuler.H4 := by
  intro m D hm hD hbound
  dsimp only
  set M := D.factorial with hM_def
  have h2_mem : 2 ∈ M.primeFactors := mem_primeFactors_factorial Nat.prime_two (by omega)
  have h2_fac : 10 ≤ M.factorization 2 :=
    le_factorization_factorial Nat.prime_two (by norm_num; omega)

  have hSw_pos : ∀ p ∈ M.primeFactors, 0 < Sw m p (M.factorization p) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2; linarith [Sw_two_ge m h2_fac]
    · exact Sw_odd_pos (by have := hprime.two_le; omega) _
  have hEw_pos : 0 < ∏ p ∈ M.primeFactors, Sw m p (M.factorization p) :=
    Finset.prod_pos hSw_pos

  have h53_sub : small53Set ⊆ M.primeFactors.erase 2 := by
    intro p hp
    rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_erase.mpr ⟨by omega, mem_primeFactors_factorial hp.2 (by omega)⟩
  let tail59 := (M.primeFactors.erase 2) \ small53Set
  have htail59_ge : ∀ p ∈ tail59, p.Prime ∧ 59 ≤ p := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hmem, hnot53⟩
    rcases Finset.mem_erase.mp hmem with ⟨hne2, hfac⟩
    have hprime := Nat.prime_of_mem_primeFactors hfac
    have hp3 : 3 ≤ p := by have := hprime.two_le; omega
    refine ⟨hprime, ?_⟩
    by_contra hlt
    apply hnot53
    rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp3, by omega⟩, hprime⟩

  change 131 / 100 < (∏ p ∈ M.primeFactors, Sw m p (M.factorization p)) ∧
    (∏ p ∈ M.primeFactors, Sabs m p (M.factorization p)) ≤
      (217 / 100) * (∏ p ∈ M.primeFactors, Sw m p (M.factorization p)) ∧
    (∏ p ∈ M.primeFactors, Ssqrt m p (M.factorization p)) ≤
      (98 / 5 * Real.exp (Real.log D / 12)) *
        (∏ p ∈ M.primeFactors, Sw m p (M.factorization p))
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem,
      ← Finset.prod_sdiff h53_sub]
    have h2_ge : (2047 : ℝ) / 1024 ≤ Sw m 2 (M.factorization 2) := Sw_two_ge m h2_fac
    have h53_ge : ∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ small53Set, Sw m p (M.factorization p) := by
      refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        linarith
      · rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Sw_odd_ge hp.1.1 _
    have htail_ge : (111 : ℝ) / 112 ≤ ∏ p ∈ tail59, Sw m p (M.factorization p) := by
      have h1 : ∏ p ∈ tail59, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
          ∏ p ∈ tail59, Sw m p (M.factorization p) := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hpR : (59 : ℝ) ≤ p := by exact_mod_cast (htail59_ge p hp).2
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
          linarith
        · exact Sw_odd_ge (by have := (htail59_ge p hp).2; omega) _
      have h2 : ∏ p ∈ tail59, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
          ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2), (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
        rw [Finset.prod_image (half_sub_one_inj fun p hp ↦
          ⟨(htail59_ge p hp).1, by have := (htail59_ge p hp).2; omega⟩)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have heq := odd_prime_sub_one_eq (htail59_ge p hp).1 (by have := (htail59_ge p hp).2; omega)
        rw [heq]; ring
      have h3 : (111 : ℝ) / 112 ≤
          ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2), (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
        apply prod_one_sub_inv_four_sq_ge
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := (htail59_ge p hp).2; omega
      linarith
    have h53_nn : 0 ≤ ∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    have hprod_mul : (2047 : ℝ) / 1024 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        (111 / 112) ≤
        Sw m 2 (M.factorization 2) *
          ((∏ p ∈ tail59, Sw m p (M.factorization p)) *
            ∏ p ∈ small53Set, Sw m p (M.factorization p)) := by
      have hm1 : (111 : ℝ) / 112 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
          (∏ p ∈ tail59, Sw m p (M.factorization p)) *
            ∏ p ∈ small53Set, Sw m p (M.factorization p) :=
        mul_le_mul htail_ge h53_ge h53_nn (by linarith)
      have hm2 : (2047 : ℝ) / 1024 *
          ((111 : ℝ) / 112 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2))) ≤
          Sw m 2 (M.factorization 2) *
            ((∏ p ∈ tail59, Sw m p (M.factorization p)) *
              ∏ p ∈ small53Set, Sw m p (M.factorization p)) :=
        mul_le_mul h2_ge hm1 (by positivity) (by linarith)
      linarith
    linarith [small53_prod_lower]
  ·
    rw [← div_le_iff₀ hEw_pos, ← Finset.prod_div_distrib]
    rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem,
      ← Finset.prod_sdiff h53_sub]
    have h2_eq : Sabs m 2 (M.factorization 2) / Sw m 2 (M.factorization 2) = 1 := by
      rw [Sabs_two_eq, div_self (hSw_pos 2 h2_mem).ne']
    rw [h2_eq, one_mul]
    have hratio_nn : ∀ p ∈ M.primeFactors,
        0 ≤ Sabs m p (M.factorization p) / Sw m p (M.factorization p) := by
      intro p hp
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (hSw_pos p hp).le
    have h53_le : ∏ p ∈ small53Set, (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) ≤
        ∏ p ∈ small53Set, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1)) := by
      refine Finset.prod_le_prod (fun p hp ↦ hratio_nn p (Finset.mem_of_mem_erase (h53_sub hp)))
        (fun p hp ↦ ?_)
      rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Sabs_div_Sw_le hp.1.1 _
    have htail_le : ∏ p ∈ tail59, (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) ≤
        57 / 56 := by
      have h1 : ∏ p ∈ tail59, (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) ≤
          ∏ p ∈ tail59, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1)) :=
        Finset.prod_le_prod
          (fun p hp ↦ hratio_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1))
          (fun p hp ↦ Sabs_div_Sw_le (by have := (htail59_ge p hp).2; omega) _)
      have h2 : ∏ p ∈ tail59, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1)) =
          ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2),
            ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) := by
        rw [Finset.prod_image (half_sub_one_inj fun p hp ↦
          ⟨(htail59_ge p hp).1, by have := (htail59_ge p hp).2; omega⟩)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have heq := odd_prime_sub_one_eq (htail59_ge p hp).1 (by have := (htail59_ge p hp).2; omega)
        rw [heq]; ring
      have h3 : ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2),
            ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤ 57 / 56 := by
        apply prod_ratio_abs_le
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := (htail59_ge p hp).2; omega
      linarith
    have htail_nn : 0 ≤ ∏ p ∈ tail59,
        (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) :=
      Finset.prod_nonneg fun p hp ↦
        hratio_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)
    have h53_nn : 0 ≤ ∏ p ∈ small53Set,
        (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) :=
      Finset.prod_nonneg fun p hp ↦ hratio_nn p (Finset.mem_of_mem_erase (h53_sub hp))
    have hmul : (∏ p ∈ tail59, (Sabs m p (M.factorization p) / Sw m p (M.factorization p))) *
        (∏ p ∈ small53Set, (Sabs m p (M.factorization p) / Sw m p (M.factorization p))) ≤
        (57 / 56) * (∏ p ∈ small53Set, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1))) :=
      mul_le_mul htail_le h53_le h53_nn (by norm_num)
    linarith [small53_prod_abs_upper]
  ·
    rw [← div_le_iff₀ hEw_pos, ← Finset.prod_div_distrib]
    have hsplit_div : ∏ p ∈ M.primeFactors,
          (Ssqrt m p (M.factorization p) / Sw m p (M.factorization p)) =
        (∏ p ∈ M.primeFactors, normRatio m p (M.factorization p)) *
          (∏ p ∈ M.primeFactors, (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      unfold normRatio
      have hpos : (0 : ℝ) < if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1 := by
        split_ifs
        · exact Real.rpow_pos_of_pos
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
        · norm_num
      field_simp [hpos.ne', (hSw_pos p hp).ne']
    rw [hsplit_div]

    have h97_sub : small97Set ⊆ M.primeFactors.erase 2 := by
      intro p hp
      rw [small97Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Finset.mem_erase.mpr ⟨by omega, mem_primeFactors_factorial hp.2 (by omega)⟩
    let rest101 := (M.primeFactors.erase 2) \ small97Set
    let mid199Set := rest101.filter (fun p ↦ p ≤ 199)
    let tail201 := rest101.filter (fun p ↦ ¬ (p ≤ 199))
    have hrest101_ge : ∀ p ∈ rest101, p.Prime ∧ 101 ≤ p := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hmem, hnot97⟩
      rcases Finset.mem_erase.mp hmem with ⟨hne2, hfac⟩
      have hprime := Nat.prime_of_mem_primeFactors hfac
      have hp3 : 3 ≤ p := by have := hprime.two_le; omega
      refine ⟨hprime, ?_⟩
      by_contra hlt
      apply hnot97
      rw [small97Set_eq_filter, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp3, by omega⟩, hprime⟩
    have htail201_ge : ∀ p ∈ tail201, p.Prime ∧ 201 ≤ p := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hgt⟩
      have hprime := (hrest101_ge p hmem).1
      have hodd : p % 2 = 1 :=
        hprime.eq_two_or_odd.resolve_left (by have := (hrest101_ge p hmem).2; omega)
      exact ⟨hprime, by omega⟩
    have hnr_nn : ∀ p ∈ M.primeFactors, 0 ≤ normRatio m p (M.factorization p) := fun p hp ↦
      normRatio_nonneg _ (hSw_pos p hp)

    have hpart2 : normRatio m 2 (M.factorization 2) ≤
        (2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000)) :=
      normRatio_two_le m h2_fac
    have hpart97 : ∏ p ∈ small97Set, normRatio m p (M.factorization p) ≤ 1037 / 100 := by
      have hprod_list : ∏ p ∈ small97Set, normRatio m p (M.factorization p) =
          (small97Table.map (fun t ↦ normRatio m t.1 (M.factorization t.1))).prod := by
        unfold small97Set
        rw [List.prod_toFinset _ small97Table_nodup, List.map_map]
        rfl
      rw [hprod_list]
      have hle_list : ∀ L : List (ℕ × ℕ × ℕ × ℕ),
          (∀ t ∈ L, checkRow t = true) →
          (L.map (fun t ↦ normRatio m t.1 (M.factorization t.1))).prod ≤
            (L.map (fun t ↦ (t.2.2.2 : ℝ) / 10000)).prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.prod_cons]
          have ht := hL t (by simp)
          have ht_copy := ht
          simp only [checkRow, decide_eq_true_eq] at ht_copy
          rcases ht_copy with ⟨hprime, hp3, hp97, _⟩
          have hfac4 : 4 ≤ M.factorization t.1 := by
            apply le_factorization_factorial hprime
            have : t.1 ^ 4 ≤ 97 ^ 4 := Nat.pow_le_pow_left hp97 4
            omega
          have hhead : normRatio m t.1 (M.factorization t.1) ≤ (t.2.2.2 : ℝ) / 10000 :=
            normRatio_le_of_checkRow ht m hfac4
          have htail_nn : 0 ≤ (ts.map (fun x ↦ normRatio m x.1 (M.factorization x.1))).prod := by
            apply List.prod_nonneg
            intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hx' := hL x (List.mem_cons_of_mem t hx)
            simp only [checkRow, decide_eq_true_eq] at hx'
            exact normRatio_nonneg _ (Sw_odd_pos hx'.2.1 _)
          exact mul_le_mul hhead (ih fun x hx ↦ hL x (List.mem_cons_of_mem t hx)) htail_nn
            (by positivity)
      exact (hle_list small97Table (fun t ht ↦ List.all_eq_true.mp small97Table_check t ht)).trans
        small97Table_prod_le
    have hpart199 : ∏ p ∈ mid199Set, normRatio m p (M.factorization p) ≤
        ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21 := by
      have hsub_mid : mid199Set ⊆ mid199Sieve := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hle199⟩
        rcases hrest101_ge p hmem with ⟨hprime, hge101⟩
        unfold mid199Sieve
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge101, hle199⟩, ?_⟩
        have hnd : ∀ q : ℕ, 2 ≤ q → q ≤ 13 → p % q ≠ 0 := by
          intro q hq2 hq13 hmod
          have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
          rcases hprime.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega
        exact ⟨hnd 2 (by omega) (by omega), hnd 3 (by omega) (by omega),
          hnd 5 (by omega) (by omega), hnd 7 (by omega) (by omega),
          hnd 11 (by omega) (by omega), hnd 13 (by omega) (by omega)⟩
      have hcard : mid199Set.card ≤ 21 := by
        rw [← mid199Sieve_card]
        exact Finset.card_le_card hsub_mid
      have h1 : ∏ p ∈ mid199Set, normRatio m p (M.factorization p) ≤
          ∏ _p ∈ mid199Set, ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · exact hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
        · exact normRatio_le_uniform_101 (hrest101_ge p (Finset.mem_filter.mp hp).1).2 _
      rw [Finset.prod_const] at h1
      have h2 : ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ mid199Set.card ≤
          ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21 :=
        pow_le_pow_right₀ (by norm_num) hcard
      exact h1.trans h2
    have hpart201 : ∏ p ∈ tail201, normRatio m p (M.factorization p) ≤ 100 / 91 := by
      have h1 : ∏ p ∈ tail201, normRatio m p (M.factorization p) ≤
          ∏ p ∈ tail201, ((1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) /
            (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · exact hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
        · exact normRatio_le_ndiv (by have := (htail201_ge p hp).2; omega) _
      have h2 : ∏ p ∈ tail201, ((1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) /
            (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
          ∏ k ∈ tail201.image (fun p : ℕ ↦ (p - 1) / 2),
            ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
              (1 - 1 / (4 * (k : ℝ) ^ 2))) := by
        rw [Finset.prod_image (half_sub_one_inj fun p hp ↦
          ⟨(htail201_ge p hp).1, by have := (htail201_ge p hp).2; omega⟩)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hsub1 := odd_prime_sub_one_eq (htail201_ge p hp).1
          (by have := (htail201_ge p hp).2; omega)
        have hadd1 := odd_prime_eq_two_mul_add_one (htail201_ge p hp).1
          (by have := (htail201_ge p hp).2; omega)
        rw [hsub1, hadd1]
        ring_nf
      have h3 : ∏ k ∈ tail201.image (fun p : ℕ ↦ (p - 1) / 2),
            ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
              (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤ 100 / 91 := by
        apply prod_sqrt_ndiv_tail_le
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := (htail201_ge p hp).2; omega
      linarith

    have hsplit_nr : ∏ p ∈ M.primeFactors, normRatio m p (M.factorization p) =
        normRatio m 2 (M.factorization 2) *
          ((∏ p ∈ small97Set, normRatio m p (M.factorization p)) *
            ((∏ p ∈ mid199Set, normRatio m p (M.factorization p)) *
              (∏ p ∈ tail201, normRatio m p (M.factorization p)))) := by
      rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem,
        ← Finset.prod_sdiff h97_sub, mul_comm (∏ p ∈ rest101, _),
        ← Finset.prod_filter_mul_prod_filter_not rest101 (fun p ↦ p ≤ 199)]
    have hnn97 : 0 ≤ ∏ p ∈ small97Set, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg fun p hp ↦ hnr_nn p (Finset.mem_of_mem_erase (h97_sub hp))
    have hnn199 : 0 ≤ ∏ p ∈ mid199Set, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg fun p hp ↦
        hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
    have hnn201 : 0 ≤ ∏ p ∈ tail201, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg fun p hp ↦
        hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
    have hnr_prod_le : ∏ p ∈ M.primeFactors, normRatio m p (M.factorization p) ≤
        ((2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000))) *
          (1037 / 100) * (((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21) * (100 / 91) := by
      rw [hsplit_nr]
      have hm1 := mul_le_mul hpart199 hpart201 hnn201 (by positivity)
      have hm2 := mul_le_mul hpart97 hm1 (mul_nonneg hnn199 hnn201) (by positivity)
      have hm3 := mul_le_mul hpart2 hm2 (mul_nonneg hnn97 (mul_nonneg hnn199 hnn201)) (by positivity)
      linarith
    have hnr_all_nn : 0 ≤ ∏ p ∈ M.primeFactors, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg hnr_nn
    have hdiv_all_nn : 0 ≤ ∏ p ∈ M.primeFactors,
        (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1) := by
      refine Finset.prod_nonneg fun p _ ↦ ?_
      split_ifs
      · exact Real.rpow_nonneg (by positivity) _
      · norm_num
    have hdiv_le := prod_div_rpow_le hm hD hbound
    have hfinal_mul : (∏ p ∈ M.primeFactors, normRatio m p (M.factorization p)) *
        (∏ p ∈ M.primeFactors, (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1)) ≤
        (((2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000))) *
          (1037 / 100) * (((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21) * (100 / 91) *
          (1 + 1 / 10 ^ 9)) * Real.exp (Real.log D / 12) := by
      have hm := mul_le_mul hnr_prod_le hdiv_le hdiv_all_nn (by positivity)
      linarith
    have hconst : ((2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000))) *
        (1037 / 100) * (((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21) * (100 / 91) *
        (1 + 1 / 10 ^ 9) ≤ 98 / 5 := by norm_num
    exact hfinal_mul.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le)

end GoldbachEuler
end

-- OddProduct
section
namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

open GoldbachEuler

lemma ndiv2 {p : ℕ} (hp : 3 ≤ p) : ¬ p ∣ 2*1 :=
  fun e => by have := Nat.le_of_dvd (by decide : 0 < 2*1) e; omega

lemma sa_nonneg (p e : ℕ) : 0 ≤ Sabs 1 p e := sum_nonneg fun _ _ => abs_nonneg _

lemma ss_nonneg (p e : ℕ) : 0 ≤ Ssqrt 1 p e := sum_nonneg fun _ _ => by positivity

lemma pos_deficit {p : ℕ} (hp : 3 ≤ p) : 0 ≤ 1-1/((p:ℝ)-1)^2 := by
  have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp
  have : 1 / ((p:ℝ) - 1)^2 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  linarith

lemma product_lower (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 59 ≤ p) :
    (111:ℝ) / 112 ≤ ∏ p ∈ S, (1-1/((p:ℝ)-1)^2) := by
  have he : (∏ p ∈ S, (1-1/((p:ℝ)-1)^2)) =
      ∏ k ∈ S.image (fun p : ℕ => (p-1)/2), (1-1/(4*(k:ℝ)^2)) := by
    rw [prod_image (half_sub_one_inj fun p hp => ⟨(hS p hp).1,by have := (hS p hp).2; omega⟩)]
    refine prod_congr rfl fun p hp => ?_
    rw [odd_prime_sub_one_eq (hS p hp).1 (by have := (hS p hp).2; omega)]
    ring
  rw [he]
  refine prod_one_sub_inv_four_sq_ge _ ?_
  intro k hk
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
  have := (hS p hp).2
  omega

lemma odd_factors (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (h53 : small53Set ⊆ S) :
    (0.655:ℝ) ≤ (∏ p ∈ S, Sw 1 p (e p)) ∧ (∏ p ∈ S, Sabs 1 p (e p)) ≤ 1.43 := by
  let T := S \ small53Set
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 59 ≤ p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hp3⟩ := hS p h
    refine ⟨hpr,?_⟩
    by_contra! hc
    apply h'
    rw [small53Set_eq_filter]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3,by omega⟩,hpr⟩
  let f := fun p : ℕ => 1-1/((p:ℝ)-1)^2
  let a := fun p : ℕ => 1+1/((p:ℝ)-1)^2
  have hlow : 111/112 ≤ ∏ p ∈ T, f p := product_lower T hT
  have h0 (p : ℕ) (h : p ∈ S) : 0 ≤ f p := pos_deficit (hS p h).2
  have ha (p : ℕ) : 0 ≤ a p := by unfold a; positivity
  constructor
  · refine le_trans ?_ (show (∏ p ∈ S, f p) ≤ ∏ p ∈ S, Sw 1 p (e p) from
      prod_le_prod h0 fun p hp => Sw_odd_ge (hS p hp).2 _)
    rw [← prod_sdiff h53]
    have hpos : 0 ≤ ∏ p ∈ small53Set, f p := prod_nonneg fun p hp => h0 p (h53 hp)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlow hpos)
    have ht := small53_prod_lower
    unfold f
    linarith only [ht]
  · refine le_trans (show (∏ p ∈ S, Sabs 1 p (e p)) ≤ ∏ p ∈ S, a p from
      prod_le_prod (fun p _ => sa_nonneg _ _) fun p hp =>
        (Sabs_of_not_dvd_lt (hS p hp).2 (ndiv2 (hS p hp).2) _).le) ?_
    have hmul : (∏ p ∈ T, a p) * (∏ p ∈ T, f p) ≤ 1 := by
      rw [← prod_mul_distrib]
      refine prod_le_one (fun p hp => mul_nonneg (ha _) (h0 _ (mem_sdiff.mp hp).1)) ?_
      intro p _
      unfold a f
      nlinarith [sq_nonneg (1/((p:ℝ)-1)^2)]
    have hh : ∏ p ∈ T, a p ≤ 112/111 := by
      linarith only [hmul,mul_le_mul_of_nonneg_left hlow (prod_nonneg (s:=T) (fun p _ => ha p))]
    have hs : ∏ p ∈ small53Set, a p ≤ 1.41 := by
      simp only [small53Set, prod_insert, prod_singleton, mem_insert,
        mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
      norm_num [a]
    rw [← prod_sdiff h53]
    refine (mul_le_mul hh hs (prod_nonneg fun p _ => ha p) (by norm_num)).trans ?_
    norm_num

def rows : List (ℕ × ℕ × ℕ) := [(3,173,16850),(5,223,12033),(7,264,11017),(11,331,10433),(13,360,10321),(17,412,10201),(19,435,10166),(23,479,10120),(29,538,10082),(31,556,10074),(37,608,10055),(41,640,10047),(43,655,10043),(47,685,10038),(53,728,10031),(59,768,10026),(61,781,10025),(67,818,10022),(71,842,10020),(73,854,10019),(79,888,10017),(83,911,10016),(89,943,10014),(97,984,10012),(101,1004,10012),(103,1014,10011),(107,1034,10011),(109,1044,10010),(113,1063,10010),(127,1126,10008),(131,1144,10008),(137,1170,10007),(139,1178,10007),(149,1220,10007),(151,1228,10006),(157,1252,10006),(163,1276,10006),(167,1292,10006),(173,1315,10005),(179,1337,10005),(181,1345,10005),(191,1382,10005),(193,1389,10005),(197,1403,10004),(199,1410,10004)]
def rowOk (t : ℕ × ℕ × ℕ) : Bool :=
  let p := t.1
  let u := t.2.1
  let v := t.2.2
  decide (3 ≤ p ∧ 100 < u ∧ u^2 ≤ 10000*p ∧
    1000000 + 10000*(p-1)*(u-100) ≤ v*(p-1)*(u-100))

lemma rows_ok : rows.all rowOk = true := by decide +kernel

def starter : Finset ℕ := (rows.map Prod.fst).toFinset
lemma starter_ok : starter = (Icc 3 199).filter Nat.Prime := by decide +kernel
lemma unique : (rows.map Prod.fst).Nodup := by decide +kernel

set_option maxHeartbeats 1500000 in
lemma head_bound : (rows.map (fun t => (t.2.2:ℝ)/10000)).prod ≤ 2.71 := by
  dsimp [rows]
  norm_num

lemma local_row (p u v : ℕ) (h : rowOk (p,u,v) = true) (e : ℕ) :
    Ssqrt 1 p e ≤ (v:ℝ)/10000 := by
  simp only [rowOk,decide_eq_true_eq] at h
  obtain ⟨hp,hu,hl,hv⟩ := h
  have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp
  have huR : (100:ℝ) < u := by exact_mod_cast hu
  have hlR : (u:ℝ)^2 ≤ 10000*p := by exact_mod_cast hl
  have hvR : 1000000+10000*((p:ℝ)-1)*(u-100) ≤ (v:ℝ)*(p-1)*(u-100) := by
    have hw := Nat.cast_le (α:=ℝ) |>.mpr hv
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hu.le] at hw
    norm_num at hw
    exact hw
  have hs : (u:ℝ) / 100 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith only [hlR])
  have hden : 0 < ((p:ℝ)-1)*((u:ℝ)/100-1) := mul_pos (by linarith) (by linarith)
  apply (Ssqrt_of_not_dvd_lt hp (ndiv2 hp) e).le.trans
  refine (add_le_add le_rfl (one_div_le_one_div_of_le hden
    (mul_le_mul_of_nonneg_left (sub_le_sub hs le_rfl) (by linarith)))).trans ?_
  rw [← le_sub_iff_add_le',div_le_iff₀ hden]
  linarith only [hvR]

lemma head_sqrt (e : ℕ → ℕ) : ∏ p ∈ starter, Ssqrt 1 p (e p) ≤ 2.71 := by
  have h (L : List (ℕ × ℕ × ℕ)) (hL : ∀ t ∈ L, rowOk t = true) :
      (L.map (fun t => Ssqrt 1 t.1 (e t.1))).prod ≤ (L.map (fun t => (t.2.2:ℝ)/10000)).prod := by
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.prod_cons]
      refine mul_le_mul (local_row _ _ _ (hL t (by simp)) _) (ih fun x hx =>
        hL x (List.mem_cons_of_mem t hx)) ?_ (by positivity)
      apply List.prod_nonneg
      intro z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      exact ss_nonneg _ _
  unfold starter
  rw [List.prod_toFinset _ unique,List.map_map]
  exact (h rows (fun t ht => List.all_eq_true.mp rows_ok t ht)).trans head_bound

lemma odd_sqrt (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hsub : starter ⊆ S) : ∏ p ∈ S, Ssqrt 1 p (e p) ≤ 3 := by
  let T := S \ starter
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 201 ≤ p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hp3⟩ := hS p h
    have ho : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
    refine ⟨hpr,?_⟩
    by_contra! hc
    apply h'
    rw [starter_ok]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3,by omega⟩,hpr⟩
  have ht : ∏ p ∈ T, Ssqrt 1 p (e p) ≤ 100/91 := by
    have h := prod_sqrt_ndiv_tail_le (T.image fun p => (p-1)/2) (by
      intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      have := (hT p hp).2
      omega)
    rw [prod_image (half_sub_one_inj (fun p hp => ⟨(hT p hp).1,by have := (hT p hp).2; omega⟩))] at h
    refine le_trans (prod_le_prod (fun p _ => ss_nonneg _ _) ?_) h
    intro p hp
    have hpr := (hT p hp).1
    have hp3 : 3 ≤ p := by have := (hT p hp).2; omega
    rw [← odd_prime_eq_two_mul_add_one hpr hp3, ← odd_prime_sub_one_eq hpr hp3]
    have hd : 4 * (((p - 1) / 2 : ℕ) : ℝ)^2 = ((p:ℝ)-1)^2 := by
      rw [odd_prime_sub_one_eq hpr hp3]; ring
    rw [hd]
    apply (Ssqrt_of_not_dvd_lt hp3 (ndiv2 hp3) _).le.trans
    have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
    have hp' : 1 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
    have hd' : 0 < 1-1/((p:ℝ)-1)^2 := by
      have : 1 / ((p:ℝ) - 1)^2 ≤ 1/4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    rw [le_div_iff₀ hd']
    refine mul_le_of_le_one_right ?_ (sub_le_self _ (by positivity))
    have hpos : 0 < (p:ℝ)-1 := by linarith
    have hpos' : 0 < Real.sqrt p-1 := sub_pos.mpr hp'
    positivity
  rw [← prod_sdiff hsub]
  refine (mul_le_mul ht (head_sqrt e) (prod_nonneg fun p _ => ss_nonneg _ _) (by norm_num)).trans ?_
  norm_num

end MainWeight
end

-- KernelBase
section
namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

open GoldbachEuler CoreEuler

noncomputable def mask (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime 2 then f n else 0,by simp⟩

lemma mask_mul (f h : ArithmeticFunction ℝ) : mask (f*h) = mask f * mask h := by
  ext n
  change (if n.Coprime 2 then (f*h) n else 0) = _
  rw [mul_apply,mul_apply]
  have hite (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℝ) :
      (if n.Coprime 2 then ∑ i ∈ s, F i else 0) =
      ∑ i ∈ s, if n.Coprime 2 then F i else 0 := by
    by_cases e : n.Coprime 2 <;> simp [e]
  rw [hite]
  refine sum_congr rfl fun ⟨a,b⟩ hp => ?_
  have hh : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  change (if n.Coprime 2 then f a*h b else 0) =
    (if a.Coprime 2 then f a else 0)*(if b.Coprime 2 then h b else 0)
  simp only [← hh,Nat.coprime_mul_iff_left]
  by_cases ha : a.Coprime 2
  · by_cases hb : b.Coprime 2
    · rw [if_pos ⟨ha,hb⟩,if_pos ha,if_pos hb]
    · rw [if_neg (fun h => hb h.2),if_neg hb,mul_zero]
  · rw [if_neg (fun h => ha h.1),if_neg ha,zero_mul]

lemma mask_mult {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (mask f).IsMultiplicative := by
  refine ⟨?_,?_⟩
  · change (if Nat.Coprime 1 2 then f 1 else 0) = _
    simp [hf.map_one]
  intro a b hab
  change (if (a*b).Coprime 2 then f (a*b) else 0) =
    (if a.Coprime 2 then f a else 0)*(if b.Coprime 2 then f b else 0)
  simp only [Nat.coprime_mul_iff_left,hf.map_mul_of_coprime hab]
  by_cases ha : a.Coprime 2
  · by_cases hb : b.Coprime 2
    · rw [if_pos ⟨ha,hb⟩,if_pos ha,if_pos hb]
    · rw [if_neg (fun h => hb h.2),if_neg hb,mul_zero]
  · rw [if_neg (fun h => ha h.1),if_neg ha,zero_mul]

noncomputable def baseH : ArithmeticFunction ℝ := ⟨fun r =>
  (∏ p ∈ r.primeFactors, if p ∣ 2 then (1:ℝ) else -1/((p:ℝ)-1))/(r:ℝ),by simp⟩
noncomputable def kernel : ArithmeticFunction ℝ := mask baseH
noncomputable def baseG : ArithmeticFunction ℝ := ⟨g,by simp [g]⟩
noncomputable def oddG : ArithmeticFunction ℝ := mask baseG

lemma kernel_factor (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    kernel * oddG = b := by
  let F : ArithmeticFunction ℝ := ⟨fun d => b d * (d:ℝ), by simp⟩
  have eul : F * (ζ : ArithmeticFunction ℝ) =
      prodPrimeFactors (fun p => if p ∣ 2 then (1:ℝ) else -1/((p:ℝ)-1)) := by
    apply local_factor 2
    intro d
    change b d * (d:ℝ) = _
    rw [hb]; split_ifs <;> simp
  have fac : baseH*baseG = b := by
    apply mobius_factorization
    · intro r
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      have l := congrArg (fun z : ArithmeticFunction ℝ => z r) eul
      simp only [coe_mul_zeta_apply,prodPrimeFactors_apply hr] at l
      exact congrArg (· / (r:ℝ)) l.symm
    · intro d; rfl
  unfold kernel oddG
  rw [← mask_mul,fac]
  ext n
  change (if n.Coprime 2 then b n else 0) = b n
  rw [hb]
  split <;> rfl

lemma odd_power (p i : ℕ) (hp : p.Prime) (hn : p ≠ 2) :
    kernel (p^i) = wFn 1 p i := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; have := hp.two_le; omega)
  change (if (p^i).Coprime 2 then baseH (p^i) else 0) = _
  rw [if_pos (hc.pow_left i)]
  exact special_powers 2 baseH (fun _ => rfl) p i hp

lemma kernel_box (D : ℕ) (hD : 3000 ≤ D) :
    let W := D.factorial.divisors
    (0.655:ℝ) ≤ (∑ r ∈ W, kernel r) ∧
    (∑ r ∈ W, |kernel r|) ≤ 1.43 ∧
    (∑ r ∈ W, |kernel r| * Real.sqrt r) ≤ 3 := by
  intro W
  let M := D.factorial
  let S := M.primeFactors.erase 2
  let h := kernel
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    have hp0 := Nat.prime_of_mem_primeFactors hp'
    exact ⟨hp0,by have := hp0.two_le;omega⟩
  have h53 : small53Set ⊆ S := by
    intro p hp
    rw [small53Set_eq_filter,mem_filter,mem_Icc] at hp
    exact mem_erase.mpr ⟨by omega,mem_primeFactors_factorial hp.2 (by omega)⟩
  have h199 : starter ⊆ S := by
    intro p hp
    rw [starter_ok,mem_filter,mem_Icc] at hp
    exact mem_erase.mpr ⟨by omega,mem_primeFactors_factorial hp.2 (by omega)⟩
  obtain ⟨hl,ha⟩ := odd_factors S M.factorization hS h53
  have hu := odd_sqrt S M.factorization hS h199
  let E := fun (v : ℕ → ℕ → ℝ) => ∏ p ∈ S, ∑ i ∈ range (M.factorization p+1), v p i
  have convertE (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative)
      (hz : ∀ i : ℕ, u (2^(i+1)) = 0) (v : ℕ → ℕ → ℝ)
      (hv : ∀ p i, p.Prime → p ≠ 2 → u (p^i) = v p i) : ∑ r ∈ M.divisors, u r = E v := by
    rw [divisor_euler u hu M (Nat.factorial_ne_zero _)]
    have h2 : 2 ∈ M.primeFactors := mem_primeFactors_factorial Nat.prime_two (by omega)
    have hsum : (∑ i ∈ range (M.factorization 2+1), u (2^i)) = 1 := by
      rw [sum_range_succ']
      simp [hz,hu.map_one]
    rw [← mul_prod_erase _ _ h2, hsum, one_mul]
    exact prod_congr rfl fun p hp => sum_congr rfl fun i _ => hv p i (hS p hp).1 (mem_erase.mp hp).1
  have hm0 : h.IsMultiplicative := mask_mult (special_multiplicative 2 baseH (fun _ => rfl))
  have hz (i : ℕ) : h (2^(i+1)) = 0 := by
    change (if (2^(i+1):ℕ).Coprime 2 then _ else 0) = 0
    apply if_neg
    intro hc
    exact Nat.prime_two.coprime_iff_not_dvd.mp hc.symm (dvd_pow_self _ (Nat.succ_ne_zero _))
  have pw (p i : ℕ) (hp : p.Prime) (ne : p ≠ 2) : h (p^i) = wFn 1 p i := odd_power p i hp ne
  have signed := convertE h hm0 hz (wFn 1) pw
  let a : ArithmeticFunction ℝ := ⟨fun r => |h r|, by simp⟩
  let z : ArithmeticFunction ℝ := ⟨fun r => |h r| * Real.sqrt r, by simp⟩
  have hA : a.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change |h 1| = 1; rw [hm0.map_one,abs_one]
    · intro b c bc; change |h (b*c)| = |h b| * |h c|
      rw [hm0.map_mul_of_coprime bc, abs_mul]
  have hZ : z.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change |h 1| * Real.sqrt (1:ℕ) = 1; simp [hm0.map_one]
    · intro b c bc
      change |h (b*c)| *Real.sqrt ((b*c:ℕ):ℝ) = (|h b| *Real.sqrt b)*(|h c| *Real.sqrt c)
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),hm0.map_mul_of_coprime bc,abs_mul]; ring
  have av := convertE a hA (fun i => by change |h (2^(i+1))| = 0;rw [hz,abs_zero]) (fun p i => |wFn 1 p i|) fun p i hp ne => congrArg abs (pw p i hp ne)
  have zv := convertE z hZ (fun i => by change |h (2^(i+1))| * _ = 0;rw [hz,abs_zero,zero_mul]) (fun p i => |wFn 1 p i| *Real.sqrt ((p:ℝ)^i)) (by
    intro p i hp ne; change |h (p^i)| *Real.sqrt ((p^i:ℕ):ℝ) = _; rw [pw p i hp ne,Nat.cast_pow])

  change 0.655 ≤ (∑ r ∈ M.divisors, h r) ∧ (∑ r ∈ M.divisors, a r) ≤ 1.43 ∧
    (∑ r ∈ M.divisors, z r) ≤ 3
  rw [signed,av,zv]
  exact ⟨hl,ha,hu⟩

theorem kernel_bounds (D : ℕ) (hD : 3000 ≤ D) :
    let I := Ioc 0 D
    0.655 - 3 / Real.sqrt D ≤ (∑ r ∈ I, kernel r) ∧
    (∑ r ∈ I, |kernel r|) ≤ 1.43 ∧
    (∑ r ∈ I, |kernel r| * Real.sqrt r) ≤ 3 := by
  intro I
  let W := D.factorial.divisors
  let h := kernel
  let K := ∑ r ∈ W, h r
  let H := ∑ r ∈ I, h r
  obtain ⟨h0,h1,h2⟩ := kernel_box D hD
  have dt : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have sd := Real.sqrt_pos.mpr dt
  have incl : I ⊆ W := by
    intro i hi
    obtain ⟨hi0,hiD⟩ := mem_Ioc.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hi0 hiD, Nat.factorial_ne_zero _⟩
  have delta : (∑ r ∈ W \ I, h r) = K-H := by
    have both : (∑ r ∈ W \ I, h r) + H = K := sum_sdiff incl
    linarith only [both]
  have tail : (K-H)*Real.sqrt D ≤ 3 := by
    rw [← delta, sum_mul]
    calc _ ≤ ∑ r ∈ W \ I, |h r| * Real.sqrt r := by
               refine sum_le_sum fun r hr => ?_
               have q := mem_sdiff.mp hr
               have rp : 0 < r := Nat.pos_of_mem_divisors q.1
               have rd : D ≤ r := by
                 by_contra! contra
                 exact q.2 (mem_Ioc.mpr ⟨rp,contra.le⟩)
               exact mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (by exact_mod_cast rd))
                 sd.le (abs_nonneg _)
         _ ≤ ∑ r ∈ W, |h r| * Real.sqrt r :=
               sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
         _ ≤ _ := h2
  have low : K-H ≤ 3/Real.sqrt D := (le_div_iff₀ sd).mpr tail
  refine ⟨?_,(sum_le_sum_of_subset_of_nonneg incl (fun r _ _ => abs_nonneg _)).trans h1,
    (sum_le_sum_of_subset_of_nonneg incl (fun r _ _ => by positivity)).trans h2⟩
  change 0.655 ≤ K at h0
  change 0.655 - 3 / Real.sqrt D ≤ H
  linarith only [low,h0]
end MainWeight
end

-- OddAnalytic
section
namespace MainWeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

open CoreEuler

lemma kernel_est {x : ℕ} (hx : 3000 ≤ x) (F : ℕ → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ r ∈ Ioc 0 x, |F r| ≤ a + Real.sqrt r * b) :
    (∑ r ∈ Ioc 0 x, kernel r * F r) ≤ 1.43*a + 3*b := by
  obtain ⟨_,h1,h2⟩ := kernel_bounds x hx
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 ha)
    (mul_le_mul_of_nonneg_right h2 hb))
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [mul_assoc,← mul_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hu r hr) (abs_nonneg _)

lemma log_sqrt_bound {r : ℝ} (hr : 0 < r) : Real.log r ≤ Real.sqrt r := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hr)
    (show (0:ℝ) < 2 by norm_num))
  rw [Real.log_div (Real.sqrt_pos.mpr hr).ne' (by norm_num),Real.log_sqrt hr.le] at h
  linarith only [h,Real.log_two_lt_d9]

lemma cut_control (s : Small) {D x : ℕ} (u : Limit D) (hx : 3000 ≤ x) (hd : x ≤ D)
    (r : ℕ) (hr : r ∈ Ioc 0 x) :
    let t := Real.log (x:ℝ)
    let y := (x:ℝ)/r
    |Mo y| ≤ 0.0066 + Real.sqrt r * (1.74/Real.sqrt x) ∧
    |2 - Vo y + t*Mo y| ≤ 0.0712 + Real.sqrt r *
        (0.0066 + (6.9+1.74*t)/Real.sqrt x) := by
  intro t y
  obtain ⟨lr,ur⟩ := mem_Ioc.mp hr
  have rp : (0:ℝ) < r := by exact_mod_cast lr
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have xs := Real.sqrt_pos.mpr xp
  have rs := Real.sqrt_pos.mpr rp
  have ht : 0 ≤ t := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hy : 1 ≤ y := (one_le_div rp).mpr (by exact_mod_cast ur)
  have hu : y ≤ (D:ℝ) := (div_le_self xp.le (by exact_mod_cast lr)).trans (by exact_mod_cast hd)
  have hlog : 0 ≤ Real.log r := Real.log_natCast_nonneg _
  have l : t = Real.log y + Real.log r := by
    rw [Real.log_div xp.ne' rp.ne',sub_add_cancel]
  have sqrt_eq (a : ℝ) : a / Real.sqrt y = Real.sqrt r * (a / Real.sqrt x) := by
    unfold y
    rw [Real.sqrt_div xp.le]
    field_simp
  obtain ⟨hm,hm',hv⟩ := odd_control s u hy hu
  constructor
  · rwa [← sqrt_eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_sub_comm,abs_mul,abs_of_nonneg ht]
  have hm2 := mul_le_mul_of_nonneg_right hm hlog
  calc
    _ ≤ 0.0712 + 0.0066*Real.log r + (6.9+1.74*t)/Real.sqrt y := by
      rw [l,add_div,mul_comm (1.74:ℝ),mul_div_assoc]
      linarith only [hm',hm2,hv]
    _ = 0.0712 + 0.0066*Real.log r + Real.sqrt r*((6.9+1.74*t)/Real.sqrt x) := by rw [sqrt_eq]
    _ ≤ _ := by linarith only [log_sqrt_bound rp]

lemma Mo_odd (s : Small) {D x : ℕ} (u : Limit D) (hx : 250000 ≤ x) (hd : x ≤ D)
    (b : ArithmeticFunction ℝ) (hb : ∀ j, b j = if j.Coprime 2 then (μ j:ℝ)/j.totient else 0) :
    (∑ j ∈ Ioc 0 x, b j) ≤ 0.02 := by
  have hx' : 3000 ≤ x := by omega
  have sh : (500:ℝ) ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hx)
  have h := kernel_est hx' (fun r => Mo ((x:ℝ)/r)) (by norm_num : (0:ℝ) ≤ 0.0066)
    (by positivity : (0:ℝ) ≤ 1.74/Real.sqrt x) (fun r hr => (cut_control s u hx' hd r hr).1)
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.74) (by norm_num) sh
  rw [← kernel_factor b hb,sum_Ioc_mul_eq_sum_sum]
  simp only [Mo,Nat.floor_div_natCast,Nat.floor_natCast] at h
  exact h.trans (by linarith only [h1])

lemma Vo_odd (s : Small) {D x : ℕ} (u : Limit D) (hx : 3000 ≤ x) (hd : x ≤ D)
    (b : ArithmeticFunction ℝ) (hb : ∀ j, b j = if j.Coprime 2 then (μ j:ℝ)/j.totient else 0) :
    1.188 - 3*((8.9+1.74*Real.log x)/Real.sqrt x) ≤ -(∑ j ∈ Ioc 0 x, b j * Real.log j) := by
  let t := Real.log x
  have ht : 0 ≤ t := Real.log_natCast_nonneg _
  have h := kernel_est hx (fun r => 2 - Vo ((x:ℝ)/r) + t*Mo ((x:ℝ)/r))
    (by norm_num : (0:ℝ) ≤ 0.0712)
    (by positivity : (0:ℝ) ≤ 0.0066 + (6.9+1.74*t)/Real.sqrt x)
    (fun r hr => (cut_control s u hx hd r hr).2)
  have hlow := (kernel_bounds x hx).1
  rw [← kernel_factor b hb,ramare_hyperbola]
  have hcore : 1.188 - 3*((8.9+1.74*t)/Real.sqrt x) ≤
      ∑ r ∈ Ioc 0 x, kernel r * (Vo ((x:ℝ)/r) - t*Mo ((x:ℝ)/r)) := by
    have eq : (∑ r ∈ Ioc 0 x, kernel r * (2 - Vo ((x:ℝ)/r) + t*Mo ((x:ℝ)/r))) =
        (∑ r ∈ Ioc 0 x, kernel r)*2 - ∑ r ∈ Ioc 0 x, kernel r * (Vo ((x:ℝ)/r) - t*Mo ((x:ℝ)/r)) := by
      rw [sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq] at h
    simp only [div_eq_mul_inv] at h hlow ⊢
    linarith only [hlow,h]
  simp only [Vo,Mo,Nat.floor_div_natCast,Nat.floor_natCast] at hcore
  exact hcore
lemma transfer_exp {b x : ℝ} (hb : 0 < b) (hx : b ≤ x)
    (hb' : 2 ≤ Real.log b) :
    (8.9+1.74*Real.log x)/Real.sqrt x ≤ (8.9+1.74*Real.log b)/Real.sqrt b := by
  have h : Real.log b ≤ Real.log x := Real.log_le_log hb hx
  have he := decay_endpoint (x:=8.9) (y:=1.74) (c:=1/2) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) h (by linarith)
  have eq (z : ℝ) (hz : 0 < z) : Real.exp (-(1/2 * Real.log z)) = 1/Real.sqrt z := by
    rw [show 1/2*Real.log z = Real.log z/2 by ring, Real.exp_neg,← Real.log_sqrt hz.le,
      Real.exp_log (Real.sqrt_pos.mpr hz),one_div]
  rw [eq x (hb.trans_le hx),eq b hb] at he
  simpa only [mul_one_div] using he

lemma medium_low {x : ℕ} (hx : 10000 ≤ x) :
    (0.3:ℝ) ≤ 1.188 - 3*((8.9+1.74*Real.log x)/Real.sqrt x) := by
  have h : Real.log 10000 = 4 * Real.log 10 := by
    rw [show (10000:ℝ) = 10^4 by norm_num,Real.log_pow];norm_num
  rw [Real.log_ten_eq] at h
  have hl : 2 ≤ Real.log 10000 := by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have he := transfer_exp (by norm_num) (show (10000:ℝ) ≤ x by exact_mod_cast hx) hl
  rw [show Real.sqrt 10000 = 100 by rw [show (10000:ℝ)=100^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
  linarith only [he,h,Real.log_two_lt_d9, Real.log_five_lt_d9]

lemma medium_main {x : ℕ} (hx : 1048576 ≤ x) :
    (1.09:ℝ) ≤ 1.188 - 3*((8.9+1.74*Real.log x)/Real.sqrt x) := by
  have h : Real.log 1048576 = 20 * Real.log 2 := by
    rw [show (1048576:ℝ) = 2^20 by norm_num,Real.log_pow];norm_num
  have hl : 2 ≤ Real.log 1048576 := by linarith [Real.log_two_gt_d9]
  have he := transfer_exp (by norm_num) (show (1048576:ℝ) ≤ x by exact_mod_cast hx) hl
  rw [show Real.sqrt 1048576 = 1024 by rw [show (1048576:ℝ)=1024^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
  linarith only [he,h,Real.log_two_lt_d9]

end MainWeight
end

-- LiftMedium
section
namespace Medium

namespace GoldbachSingular

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma radical_log (d : ℕ) :
    (∑ p ∈ d.primeFactors, Real.log p) = Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by
  have hp (p : ℕ) (h : p ∈ d.primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
  rw [Nat.cast_prod, Real.log_prod hp]

lemma mass {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ m.primeFactors.erase 2, Real.log p) ≤ Real.log m := by
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset 2 m.primeFactors)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans
  rw [radical_log]
  have hd := m.prod_primeFactors_dvd
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hm))
    (Nat.cast_le.mpr (Nat.le_of_dvd hm hd))

lemma support {m : ℕ} (hm : 0 < m) (c : ArithmeticFunction ℝ)
    (hc : ∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
      if p ∣ 2*m ∧ ¬p ∣ 2 then 1/((p:ℝ)-1) else 0)).prod)
    {r : ℕ} (hr : r ≠ 0) (hn : c r ≠ 0) : r.primeFactors ⊆ m.primeFactors.erase 2 := by
  intro p hp
  have hP := Nat.prime_of_mem_primeFactors hp
  have h : p ∣ 2*m ∧ ¬p ∣ 2 := by
    by_contra hh
    apply hn
    rw [hc r hr]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p, Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp, if_neg hh⟩
  exact mem_erase.mpr ⟨fun he => h.2 (by rw [he]), Nat.mem_primeFactors.mpr
    ⟨hP, (hP.dvd_mul.mp h.1).resolve_left h.2, hm.ne'⟩⟩

lemma missing_log (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {d : ℕ} (hd : Squarefree d) :
    (∑ p ∈ d.primeFactors \ P, Real.log p) =
      Real.log d - ∑ p ∈ P, if p ∣ d then Real.log p else 0 := by
  have h : P.filter (· ∣ d) = d.primeFactors ∩ P := by
    ext p
    simp only [mem_filter, mem_inter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨hp p h.1,h.2,hd.ne_zero⟩, h.1⟩, fun h => ⟨h.2,h.1.2.1⟩⟩
  have h' : d.primeFactors \ P = d.primeFactors \ (d.primeFactors ∩ P) := by
    ext p
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← sum_filter, h, h', sum_sdiff_eq_sub inter_subset_left, radical_log,
    Nat.prod_primeFactors_of_squarefree hd]

lemma erase_support (P : Finset ℕ) (c b : ArithmeticFunction ℝ)
    (hs : ∀ r, r ≠ 0 → c r ≠ 0 → r.primeFactors ⊆ P) (D : ℕ) :
    (∑ d ∈ Ioc 0 D, (c*b) d * ∑ p ∈ d.primeFactors \ P, Real.log p) =
      ∑ r ∈ Ioc 0 D, c r *
        (∑ j ∈ Ioc 0 (D/r), b j * ∑ p ∈ j.primeFactors \ P, Real.log p) := by
  let w : ArithmeticFunction ℝ := ⟨fun d =>
    b d * ∑ p ∈ d.primeFactors \ P, Real.log p, by simp⟩
  change _ = ∑ r ∈ Ioc 0 D, c r * ∑ j ∈ Ioc 0 (D/r), w j
  rw [← sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro d _
  simp only [mul_apply, sum_mul]
  refine sum_congr rfl fun ⟨a,e⟩ h => ?_
  obtain ⟨he,hd⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a*e = d at he
  have ha : a ≠ 0 := fun h => hd (by simpa [h] using he.symm)
  have he' : e ≠ 0 := fun h => hd (by simpa [h] using he.symm)
  by_cases hc : c a = 0
  · simp [hc]
  have hsub := hs a ha hc
  have hset : d.primeFactors \ P = e.primeFactors \ P := by
    rw [← he, Nat.primeFactors_mul ha he']
    ext p
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun h' => h.2 (hsub h')),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [hset, mul_assoc]
  rfl

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma masked_log (m D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ d, f d = if d.Coprime (2*m) then (μ d : ℝ)/d.totient else 0) :
    (∑ d ∈ Ioc 0 D, f d * Real.log d) =
    ∑ d ∈ Ioc 0 D, f d * ∑ p ∈ d.primeFactors \ m.primeFactors.erase 2, Real.log p := by
  refine sum_congr rfl fun d _ => ?_
  by_cases hc : d.Coprime (2*m)
  · by_cases hs : Squarefree d
    · have h : d.primeFactors \ m.primeFactors.erase 2 = d.primeFactors := by
        ext p
        rw [mem_sdiff]
        refine ⟨And.left, fun hp => ⟨hp, fun h => ?_⟩⟩
        have h1 := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        have h2 := Nat.dvd_of_mem_primeFactors (mem_erase.mp h).2
        exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp h1 (dvd_mul_of_dvd_right h2 2)
      rw [h, radical_log, Nat.prod_primeFactors_of_squarefree hs]
    · have hz : μ d = 0 := not_ne_iff.mp (fun h => hs (moebius_ne_zero_iff_squarefree.mp h))
      simp [hf,hz]
  · simp [hf,hc]

lemma cost_identity (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (y : ℕ) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    -(∑ j ∈ Ioc 0 y, b j * ∑ p ∈ j.primeFactors \ P, Real.log p) =
    -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ P, Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  have ht (p : ℕ) : Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) =
      -(∑ j ∈ Ioc 0 y, Real.log p * (if p ∣ j then b j else 0)) := by
    rw [sum_filter, mul_neg, mul_sum]
  simp_rw [ht]
  rw [sum_neg_distrib, sub_neg_eq_add, sum_comm (s := P)]
  simp only [← sum_neg_distrib]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Squarefree j
  · rw [missing_log P hp h, mul_sub, neg_sub, neg_add_eq_sub]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    split <;> ring
  · have hz : μ j = 0 := not_ne_iff.mp (fun h' => h (moebius_ne_zero_iff_squarefree.mp h'))
    simp [hb,hz]

lemma transfer (m D : ℕ) (hm : 0 < m) (hD : 1 ≤ D)
    (b f c : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hf : ∀ j, f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0)
    (hc : ∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
      if p ∣ 2*m ∧ ¬p ∣ 2 then 1/((p:ℝ)-1) else 0)).prod)
    (hc0 : ∀ r, 0 ≤ c r) (hid : c*b = f)
    (L : ℝ) (h : ∀ y, 1 ≤ y → y ≤ D →
      (if y = D then L else 0) ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
        ∑ p ∈ m.primeFactors.erase 2,
          Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))) :
    L ≤ -(∑ j ∈ Ioc 0 D, f j * Real.log j) := by
  let P := m.primeFactors.erase 2
  let T := fun y : ℕ => -(∑ j ∈ Ioc 0 y, b j * ∑ p ∈ j.primeFactors \ P, Real.log p)
  have hp : ∀ p ∈ P, p.Prime := fun _ hh => Nat.prime_of_mem_primeFactors (mem_erase.mp hh).2
  have hx (y : ℕ) (hl : 1 ≤ y) (hu : y ≤ D) : (if y = D then L else 0) ≤ T y := by
    rw [show T y = _ from cost_identity P hp y b hb]
    exact h y hl hu
  rw [masked_log m D f hf, ← hid, erase_support P c b (fun _ hr hn => support hm c hc hr hn),
    ← sum_neg_distrib]
  simp_rw [← mul_neg]
  change L ≤ ∑ r ∈ Ioc 0 D, c r * T (D/r)
  have c1 : c 1 = 1 := by simp [hc]
  have ht : L ≤ c 1 * T (D/1) := by
    simpa [c1] using hx D hD le_rfl
  apply ht.trans
  rw [← add_sum_erase _ _ (mem_Ioc.mpr ⟨Nat.one_pos,hD⟩)]
  refine le_add_of_nonneg_right (sum_nonneg fun r hr => mul_nonneg (hc0 r) ?_)
  obtain ⟨hne,hr⟩ := mem_erase.mp hr
  obtain ⟨hr1,hrD⟩ := mem_Ioc.mp hr
  have hu : D/r < D := Nat.div_lt_self hD (by omega)
  have hl := Nat.div_pos hrD hr1
  simpa only [if_neg hu.ne] using hx (D/r) hl hu.le

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma odd_step {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) (j : ℕ) :
    -b (p*j) = (b j - (if p ∣ j then b j else 0)) / ((p:ℝ)-1) := by
  by_cases hd : p ∣ j
  · have hz : μ (p*j) = 0 := by
      by_contra hn
      have hc := Nat.coprime_of_squarefree_mul (moebius_ne_zero_iff_squarefree.mp hn)
      exact hp.coprime_iff_not_dvd.mp hc hd
    simp [hb,hz,hd]
  · have hc := hp.coprime_iff_not_dvd.mpr hd
    have hc2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (fun he => by have := Nat.le_of_dvd (by decide : 0 < 2) he; omega)
    have he : (p*j).Coprime 2 ↔ j.Coprime 2 := Nat.coprime_mul_iff_left.trans (and_iff_right hc2)
    simp only [hb, if_neg hd, sub_zero, he]
    simp only [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp, Int.cast_mul,
      Int.cast_neg, Int.cast_one, Nat.totient_mul hc, Nat.cast_mul, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

lemma cost_step (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (A C : ℕ → ℝ) (ha : ∀ y, A y = ∑ j ∈ Ioc 0 y, b j)
    (hc : ∀ y, C y = -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) (y : ℕ) :
    C y = (A (y/p) + C (y/p)) / ((p:ℝ)-1) := by
  have hbij : (∑ j ∈ Ioc 0 (y/p), b (p*j)) =
      ∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j := by
    refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      obtain ⟨hj,h⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj,
        by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp h⟩, dvd_mul_right p j⟩
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro j hj
      obtain ⟨hj,hd⟩ := mem_filter.mp hj
      obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
      exact ⟨j/p, mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hp.pos,
        Nat.div_le_div_right hu⟩, Nat.mul_div_cancel' hd⟩
  rw [hc y, ← hbij, ← sum_neg_distrib, hc (y/p), ha, sum_filter, ← sub_eq_add_neg,
    ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun j _ => odd_step hp hp3 b hb j

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
lemma cap_table :
  let E : ℕ → ℕ := fun x : ℕ => if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
    else if x < 11 then 84 else (26:ℕ)
  let J : ℕ → ℕ := fun p : ℕ => 2 + (if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ))
  let B : ℕ → ℕ → ℕ → ℕ → ℕ := fun (p q : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => (1000 : ℕ))
    (fun (_ : ℕ) (f : ℕ → ℕ) (t : ℕ) => (E (t/q) + f (t/q) + (p-2)) / (p-1))
  ((List.range' 3 26).all
    (fun (q : ℕ) => if q.Prime then @decide _ (Nat.decLe (B q q 11 3000) (J q)) else true)) = true ∧
    B 29 31 11 3000 ≤ 2 ∧ B 32 272 11 3000 ≤ 2 ∧ B 273 1000 11 3000 ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 3500000 in

lemma cost_bound {D p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (A C : ℕ → ℝ)
    (h0 : C 0 = 0)
    (h : ∀ y, C y = (A (y/p)+C (y/p))/((p:ℝ)-1))
    (hA : ∀ x : ℕ, x ≤ D →
      1000 * A x ≤ ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ))
    {y : ℕ} (hl : 3000 ≤ y) (hu : y ≤ D) :
    1000 * C y ≤ ((2 + (if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
        else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 0) : ℕ) : ℝ) := by
  let E : ℕ → ℕ := fun x : ℕ => if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
    else if x < 11 then 84 else (26:ℕ)
  let J : ℕ → ℕ := fun p : ℕ => 2 + (if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ))
  let B : ℕ → ℕ → ℕ → ℕ → ℕ := fun (p q : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => (1000 : ℕ))
    (fun (_ : ℕ) (f : ℕ → ℕ) (t : ℕ) => (E (t/q) + f (t/q) + (p-2)) / (p-1))
  have he (t x : ℕ) (ht : t ≤ x) : E x ≤ E t := by
    unfold E
    split_ifs <;> omega
  have he' (x : ℕ) : E x ≤ 1000 := he 0 x (Nat.zero_le _)
  have hx (u : ℕ) (hu : u ≤ D) : u/p ≤ D :=
    le_trans (Nat.div_le_self u p) hu
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hbase (u : ℕ) (hup : u ≤ D) : 1000 * C u ≤ 1000 := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rcases eq_or_ne u 0 with rfl | hne
      · norm_num [h0]
      have hd := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (show 1 < p by omega)
      have hi := ih (u/p) hd (hd.le.trans hup)
      have ha : 1000 * A (u/p) ≤ 1000 := (hA _ (hx u hup)).trans
        (by exact_mod_cast he' (u/p))
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos]
      linarith
  have hout (r s : ℕ) (hr : 3 ≤ r) (hrp : r ≤ p) (hps : p ≤ s) (k t u : ℕ) (htu : t ≤ u) (hup : u ≤ D) :
      1000 * C u ≤ (Nat.cast (B r s k t) : ℝ) := by
    induction k generalizing t u with
    | zero => exact (hbase u hup).trans_eq (by simp [B])
    | succ k ih =>
      have hd : t/s ≤ u/p := (Nat.div_le_div_right htu).trans (Nat.div_le_div_left hps hp.pos)
      have hi := ih _ _ hd ((Nat.div_le_self _ _).trans hup)
      have ha : 1000 * A (u/p) ≤ (E (t/s):ℝ) :=
        (hA _ (hx u hup)).trans (Nat.cast_le.mpr (he _ _ hd))
      have hn : E (t/s) + B r s k (t/s) ≤ B r s (k+1) t * (p-1) := by
        refine le_trans ?_ (Nat.mul_le_mul_left (B r s (k+1) t) (Nat.sub_le_sub_right hrp 1))
        let a := E (t/s) + B r s k (t/s)
        change a ≤ (a+(r-2))/(r-1) * (r-1)
        have hm := Nat.mod_lt (a+(r-2)) (by omega : 0 < r-1)
        have hh := Nat.div_add_mod (a+(r-2)) (r-1)
        rw [Nat.mul_comm] at hh
        omega
      have hnr : (E (t/s):ℝ) + Nat.cast (B r s k (t/s)) ≤ (Nat.cast (B r s (k+1) t) : ℝ)*((p:ℝ)-1) := by
        have hm := (Nat.cast_le (α:=ℝ)).mpr hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hm
        exact hm
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos, mul_add]
      exact (add_le_add ha hi).trans hnr
  change 1000 * C y ≤ (J p:ℝ)
  have check : ((List.range' 3 26).all
      (fun (q : ℕ) => if q.Prime then @decide _ (Nat.decLe (B q q 11 3000) (J q)) else true)) = true ∧
      B 29 31 11 3000 ≤ 2 ∧ B 32 272 11 3000 ≤ 2 ∧ B 273 1000 11 3000 ≤ 2 := cap_table
  by_cases hlim : p < 29
  · have hval := List.all_eq_true.mp check.1 p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
    rw [if_pos hp] at hval
    have hw : B p p 11 3000 ≤ J p := @of_decide_eq_true _ (Nat.decLe _ _) hval
    exact (hout p p hp3 le_rfl le_rfl 11 _ _ hl hu).trans (Nat.cast_le.mpr hw)
  have hJ : 2 ≤ (J p:ℝ) := by exact_mod_cast (Nat.le_add_right 2 _ : 2 ≤ J p)
  apply le_trans _ hJ
  by_cases h31 : p ≤ 31
  · exact (hout 29 31 (by decide) (by omega) h31 11 _ _ hl hu).trans
      (by exact_mod_cast check.2.1)
  by_cases h272 : p ≤ 272
  · exact (hout 32 272 (by decide) (by omega) h272 11 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.1)
  by_cases h1000 : p ≤ 1000
  · exact (hout 273 1000 (by decide) (by omega) h1000 11 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2)
  have hbig : (1001:ℝ) ≤ p := by exact_mod_cast (show 1001 ≤ p by omega)
  have ha : 1000 * A (y/p) ≤ 1000 := (hA _ (hx y hu)).trans
    (by exact_mod_cast he' (y/p))
  have hi := hbase (y/p) ((Nat.div_le_self _ _).trans hu)
  rw [h y, ← mul_div_assoc, div_le_iff₀ hpos]
  linarith

end GoldbachSingular

namespace GoldbachSingular

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma log_up {m k : ℕ} (hm : 0 < m) (h : m < 10^k) :
    Real.log m ≤ k * ((693148:ℝ)/1000000 + 1609438/1000000) := by
  have he := Real.log_le_log (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
    (show (m:ℝ) ≤ 10^k by exact_mod_cast h.le)
  rw [Real.log_pow, Real.log_ten_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9,
    Real.log_five_lt_d9]) (Nat.cast_nonneg _))

lemma log_excess (P : Finset ℕ) :
    (∑ p ∈ P, Real.log p * ((if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
      else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 0 : ℕ):ℝ)) ≤ 96 := by
  let S : Finset ℕ := {3,5,7,11,13,17}
  let e := fun p : ℕ => if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ)
  have hz : (∑ p ∈ P, Real.log p * (e p : ℝ)) = ∑ p ∈ P ∩ S, Real.log p * (e p : ℝ) := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp h
    simp [hp,S] at h
    simp [e,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  change (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ _
  rw [hz]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg (e p)))).trans ?_
  have hb (x : ℝ) (hx : 0 < x) (h : x ≤ 18) : Real.log x ≤ 3 := by
    have e2 : (2.7:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num) e2.le 3
    rw [← Real.exp_nat_mul] at he
    exact (Real.log_le_iff_le_exp hx).mpr (by norm_num at he; linarith)
  have h7 : Real.log 7 ≤ 2 := by
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
      (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 2
    rw [← Real.exp_nat_mul] at he
    exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 7)).mpr (by norm_num at he; linarith)
  norm_num [S,e]
  linarith [Real.log_three_lt_d9, Real.log_five_lt_d9, hb 11 (by norm_num) (by norm_num),
    hb 13 (by norm_num) (by norm_num), hb 17 (by norm_num) (by norm_num)]

lemma large_prefix {D m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^25)
    (hl : 3000 ≤ y) (hu : y ≤ D)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hA : ∀ x : ℕ, x ≤ D →
      1000 * (∑ j ∈ Ioc 0 x, b j) ≤
        ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ))
    (hF : 0.3 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j)) :
    0 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p t : ℕ => -(∑ j ∈ (Ioc 0 t).filter (fun j => p ∣ j), b j)
  let P := m.primeFactors.erase 2
  let e := fun p : ℕ => if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ)
  have hcost : 1000 * (∑ p ∈ P, Real.log p * C p y) ≤
      (∑ p ∈ P, Real.log p)*2 + ∑ p ∈ P, Real.log p * (e p:ℝ) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hstep := cost_step p hpr h3 b hb (fun t => ∑ j ∈ Ioc 0 t, b j) (C p)
      (fun _ => rfl) (fun _ => rfl)
    have h : 1000 * C p y ≤ ((2+e p : ℕ):ℝ) :=
      cost_bound hpr h3 _ _ (by simp [C]) hstep hA hl hu
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)
  have hs : (∑ p ∈ P, Real.log p) ≤ 58 := by
    apply (mass hm).trans
    have h := log_up (k:=25) hm (by omega)
    norm_num at h
    linarith
  have he : (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ 96 := log_excess P
  change 0 ≤ _ - ∑ p ∈ P, Real.log p * C p y
  linarith only [hF,hcost,hs,he]

end GoldbachSingular
namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma split_primes {y N : ℕ} (hy : y ≤ N) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    -(∑ j ∈ Ioc 0 y, b j * Real.log j) =
    ∑ p ∈ (Icc 3 N).filter Nat.Prime,
      Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let S := (Icc 3 N).filter Nat.Prime
  have h := cost_identity S (fun _ hp => (mem_filter.mp hp).2) y b hb

  apply sub_eq_zero.mp
  rw [← h]
  apply neg_eq_zero.mpr
  refine sum_eq_zero fun j hj => ?_
  by_cases hc : j.Coprime 2
  · have hset : j.primeFactors ⊆ S := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun he => hp'.coprime_iff_not_dvd.mp
        (hc.coprime_dvd_left hd) (by rw [he])
      have h3 : 3 ≤ p := by have := hp'.two_le; omega
      obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,(Nat.le_of_dvd hj hd).trans (hu.trans hy)⟩,hp'⟩
    rw [sdiff_eq_empty_iff_subset.mpr hset, sum_empty, mul_zero]
  · simp [hb,hc]

lemma capped_lower {m y N : ℕ} (hm : 0 < m) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (v : ℝ) (hv : 0 ≤ v) :
    (∑ p ∈ (Icc 3 N).filter Nat.Prime,
      Real.log p * min v (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))) - v * Real.log m ≤
      -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
        ∑ p ∈ m.primeFactors.erase 2,
          Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p : ℕ => -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)
  let S := (Icc 3 N).filter Nat.Prime
  let P := m.primeFactors.erase 2
  have hzero (p : ℕ) (hp : p ∈ P) (hu : p ∉ S) : C p = 0 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    unfold C
    apply neg_eq_zero.mpr
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    obtain ⟨hj,h⟩ := mem_Ioc.mp hj
    exact (hu (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨h3,(Nat.le_of_dvd hj hd).trans (h.trans hy)⟩,hpr⟩)).elim
  have hcharge : (∑ p ∈ P, Real.log p * C p) - v * Real.log m ≤
      ∑ p ∈ S, (Real.log p * C p - Real.log p * min v (C p)) := by
    apply (sub_le_sub_left (mul_le_mul_of_nonneg_left (mass hm) hv) _).trans
    change (∑ p ∈ P, Real.log p * C p) - v * (∑ p ∈ P, Real.log p) ≤ _
    rw [mul_sum, ← sum_sub_distrib]
    refine le_trans (sum_le_sum (g:=fun (p : ℕ) => Real.log p * C p - Real.log p * min v (C p))
      (fun p _ => ?_)) ?_
    · rw [mul_comm v]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.log_natCast_nonneg p)) _
    · have hcut : (∑ p ∈ P, (Real.log p * C p - Real.log p * min v (C p))) =
          ∑ p ∈ P ∩ S, (Real.log p * C p - Real.log p * min v (C p)) := by
        symm
        apply sum_subset inter_subset_left
        intro p hp h
        have hu : p ∉ S := fun hh => h (mem_inter.mpr ⟨hp,hh⟩)
        simp [hzero p hp hu, min_eq_right hv]
      rw [hcut]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ =>
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.log_natCast_nonneg p)))
  rw [sum_sub_distrib] at hcharge
  rw [split_primes hy b hb]
  change (∑ p ∈ S, Real.log p * min v (C p)) - v * Real.log m ≤
    (∑ p ∈ S, Real.log p * C p) - ∑ p ∈ P, Real.log p * C p
  linarith only [hcharge]

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma cost_unit {d : ℕ} (hd : 0 < d)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    (((if d % 2 == 0 then 0 else
      (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)) : ℤ) : ℝ)
      ≤ -10000000 * b d := by
  have h2 : d.Coprime 2 ↔ ¬ d % 2 = 0 := by
    rw [Nat.coprime_two_right, ← Nat.not_even_iff_odd, Nat.even_iff]
  rw [hb]
  simp only [beq_iff_eq, h2]
  by_cases hh : d % 2 = 0
  · simp [hh]
  rw [if_neg hh, if_pos hh]
  by_cases hs : Squarefree d
  · have ht : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self hd, one_mul]
    rw [← ht, ← mul_div_assoc]
    have hφ := Nat.totient_pos.mpr hd
    apply (le_div_iff₀ (Nat.cast_pos.mpr hφ : (0:ℝ) < d.totient)).mpr
    exact_mod_cast Int.ediv_mul_le (-10000000 * μ d) (Int.ofNat_ne_zero.mpr hφ.ne')
  · simp [moebius_eq_zero_of_not_squarefree hs]

lemma multiples_list (p N : ℕ) (hp : 0 < p) (w : ℕ → ℤ) :
    ((List.range' 1 (N/p)).map (fun j => w (p*j))).sum =
      ∑ j ∈ (Ioc 0 N).filter (fun j => p ∣ j), w j := by
  rw [← List.sum_toFinset _ (List.nodup_range' 1)]
  refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    have hh := List.mem_range'_1.mp (List.mem_toFinset.mp hj)
    have hj' : j ≤ N/p := by omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hh.1,
      by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hj'⟩, dvd_mul_right p j⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  · intro j hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
    refine ⟨j/p, List.mem_toFinset.mpr (List.mem_range'_1.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hp, ?_⟩), Nat.mul_div_cancel' hd⟩
    have h : j/p ≤ N/p := Nat.div_le_div_right hu
    omega

lemma clipped_cost {a y N p : ℕ} (ha : a ≤ y) (hy : y ≤ N) (hp : 0 < p)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let w : ℕ → ℤ := fun d =>
      if d % 2 == 0 then 0 else
      (-10000000 * μ d) / ((∏ q ∈ d.primeFactors, (q-1) : ℕ):ℤ)
    let clip : ℕ → ℤ := fun d => if d ≤ a then w d else min 0 (w d)
    (((List.range' 1 (N/p)).map (fun j => clip (p*j))).sum : ℝ) ≤
      10000000 * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  intro w clip
  rw [multiples_list p N hp clip, Int.cast_sum, mul_neg, ← neg_mul, mul_sum]
  let S := (Ioc 0 N).filter (fun j => p ∣ j)
  have hset : (Ioc 0 y).filter (fun j => p ∣ j) = S.filter (fun j => j ≤ y) := by
    ext j
    simp only [S,mem_filter,mem_Ioc]
    omega
  rw [hset, sum_filter (s := S)]
  apply sum_le_sum
  intro j hj
  have h : (w j:ℝ) ≤ -10000000 * b j := cost_unit (mem_Ioc.mp (mem_filter.mp hj).1).1 b hb
  by_cases hjy : j ≤ y
  · rw [if_pos hjy]
    refine le_trans ?_ h
    apply Int.cast_le.mpr
    dsimp only [clip]
    split
    · exact le_rfl
    · exact min_le_right _ _
  · rw [if_neg hjy]
    dsimp only [clip]
    rw [if_neg (show ¬ j ≤ a by omega)]
    exact_mod_cast min_le_left (0:ℤ) (w j)

end GoldbachSingular

namespace GoldbachSingular
open Real

theorem bracket (F : ℕ → ℕ → ℕ)
    (h0 : ∀ x, F 0 x = 0)
    (hs : ∀ k x, F (k+1) x = (let q := x >>> (2^k); if q == 0 then F k x else 2^k + F k q))
    (k x : ℕ) (hx : 0 < x) (hu : x < 2^(2^k)) :
    2^(F k x) ≤ x ∧ x < 2^(F k x + 1) := by
  induction k generalizing x with
  | zero => simp only [h0, pow_zero, Nat.zero_add]; exact ⟨hx, hu⟩
  | succ k ih =>
    have hd : 0 < (2:ℕ)^(2^k) := by positivity
    rw [pow_succ, mul_two, pow_add] at hu
    rw [hs, Nat.shiftRight_eq_div_pow]
    simp only [beq_iff_eq]
    split_ifs with h
    · exact ih _ hx ((Nat.div_eq_zero_iff.mp h).resolve_left hd.ne')
    · have hlo := Nat.pos_of_ne_zero h
      have hh := (Nat.div_lt_iff_lt_mul hd).mpr hu
      obtain ⟨h₁,h₂⟩ := ih _ hlo hh
      rw [Nat.add_assoc, pow_add, pow_add]
      exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₁,
        by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

lemma short_power {n : ℕ} (h : n < 2^16) (e : ℕ) (he : e ≠ 0) :
    n^e < 2^(16 * e) :=
  lt_of_lt_of_eq (Nat.pow_lt_pow_left h he) (pow_mul 2 16 e).symm

lemma price_bound (bits : ℕ → ℕ → ℕ)
    (h0 : ∀ x, bits 0 x = 0)
    (hs : ∀ k x, bits (k+1) x = (let q := x >>> (2^k); if q == 0 then bits k x else 2^k + bits k q))
    (l u : ℕ → ℤ) (hl : ∀ p, l p = ((6931471803 * bits 16 (p^4096) : ℕ):ℤ))
    (hu : ∀ p, u p = ((6931471808 * (bits 16 (p^4096)+1) : ℕ):ℤ))
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ 3000) :
  ((l n):ℝ) ≤ 40960000000000 * log n ∧
    40960000000000 * log n ≤ ((u n):ℝ) := by
  have bound : n^4096 < 2^(2^16) := by
    rw [show (2:ℕ)^16 = 16 * 4096 by decide]
    exact short_power (by omega) 4096 (by decide)
  obtain ⟨hlo,hhi⟩ := bracket bits h0 hs 16 (n^4096)
    (by positivity) bound
  set v := bits 16 (n^4096)
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^v)
    (show (2:ℝ)^v ≤ (n:ℝ)^4096 by exact_mod_cast hlo)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^4096)
    (show (n:ℝ)^4096 ≤ 2^(v+1) by exact_mod_cast hhi.le)
  rw [log_pow, log_pow] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) v)
  have h4 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (v+1))
  rw [hl n, hu n]
  rw [← show bits 16 (n^4096) = v from rfl] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma price_single {p : ℕ} {v c l u : ℤ} {z : ℝ}
    (hc : (c:ℝ) ≤ 10000000*z) (hl : (l:ℝ) ≤ 40960000000000 * Real.log p)
    (hu : 40960000000000 * Real.log p ≤ (u:ℝ)) :
    (((min v c) * (if min v c < 0 then u else l):ℤ):ℝ) ≤
      (40960000000000 * 10000000) * (Real.log p * min ((v:ℝ)/10000000) z) := by
  have hm : ((min v c : ℤ):ℝ) ≤ 10000000 * min ((v:ℝ)/10000000) z := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10000000)]
    rw [mul_div_cancel₀ _ (by norm_num : (10000000:ℝ) ≠ 0)]
    exact le_min (Int.cast_le.mpr (min_le_left _ _)) ((Int.cast_le.mpr (min_le_right _ _)).trans hc)
  rw [Int.cast_mul]
  calc
    _ ≤ ((min v c : ℤ):ℝ) * (40960000000000 * Real.log p) := by
      split
      · next h => exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast h.le)
      · next h => exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast le_of_not_gt h)
    _ ≤ (10000000 * min ((v:ℝ)/10000000) z) * (40960000000000 * Real.log p) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
    _ = _ := by ring

lemma price_total {N : ℕ} (hN : 3 ≤ N) (v : ℤ) (f : ℕ → ℤ) (C : ℕ → ℝ)
    (h : ∀ p, 3 ≤ p → p ≤ N → (f p:ℝ) ≤ (40960000000000 * 10000000) *
      (Real.log p * min ((v:ℝ)/10000000) (C p))) :
    (((List.range' 3 (N-2)).map (fun p => if p.minFac == p then f p else 0)).sum:ℝ) ≤
    (40960000000000 * 10000000) * ∑ p ∈ (Icc 3 N).filter Nat.Prime,
      Real.log p * min ((v:ℝ)/10000000) (C p) := by
  have hs : (List.range' 3 (N-2)).toFinset = Icc 3 N := by
    ext p
    rw [List.mem_toFinset,List.mem_range'_1, mem_Icc]
    omega
  rw [← List.sum_toFinset _ (List.nodup_range' 1), hs, Int.cast_sum, mul_sum, sum_filter]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  have he : (p.minFac == p) = true ↔ p.Prime := by
    rw [beq_iff_eq, Nat.prime_def_minFac, and_iff_right (by omega : 2 ≤ p)]
  by_cases ht : p.Prime
  · simpa only [if_pos (he.mpr ht), if_pos ht] using h p hl hu
  · simp only [if_neg (mt he.mp ht),if_neg ht,Int.cast_zero,le_refl]

lemma finish_price (m N : ℕ) (v l u s : ℤ) (B : ℝ)
    (hv : 0 ≤ v)
    (hl : (l:ℝ) ≤ 40960000000000 * Real.log 2)
    (hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u:ℝ))
    (hm : 3 * Real.log m ≤ 8 * Real.log ((N+1:ℕ):ℝ) - 3 * Real.log 2)
    (hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B)
    (h : v * (8*u-3*l)+3*40960000000000*10050000 ≤ 3*s) :
    201/200 ≤ B - ((v:ℝ)/10000000) * Real.log m := by
  have he : (v:ℝ) * (8*u-3*l)+3*40960000000000*10050000 ≤ 3*s := by exact_mod_cast h
  have hm' : 3*(40960000000000 * Real.log m) ≤ 8*u-3*(l:ℝ) := by
    linarith only [hm,hl,hu]
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv
  linarith only [he,hs,mul_le_mul_of_nonneg_left hm' hv']

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma mass_condition {m N : ℕ} (hm : 0 < m) (h : (2*m)^3 < (N+1)^8) :
    3 * Real.log m ≤ 8 * Real.log ((N+1:ℕ):ℝ) - 3 * Real.log 2 := by
  have h0 : 0 < 2*(m:ℝ) := by positivity
  have hh := Real.log_le_log (pow_pos h0 3)
    (show (2*(m:ℝ))^3 ≤ ((N+1:ℕ):ℝ)^8 by exact_mod_cast h.le)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hh
  norm_num at hh ⊢
  linarith

lemma short_positive (a N : ℕ) (h3 : 3 ≤ N)
    (check :
      let w : ℕ → ℤ := fun d =>
        if d % 2 == 0 then 0 else
        (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
      let clip : ℕ → ℕ → ℤ := fun a d =>
        let n := w d
        if d ≤ a then n else min 0 n
      let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
        ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
      ((List.range' 3 (N-2)).all
        (fun p => if p.minFac == p then decide (0 ≤ c a N p) else true)) = true)
    {m y : ℕ} (hm : 0 < m) (ha : a ≤ y) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    0 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  apply le_trans _ (capped_lower hm hy b hb 0 le_rfl)
  rw [zero_mul,sub_zero]
  apply sum_nonneg
  intro p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hp3,hpn⟩ := mem_Icc.mp hi
  have hchk : ((List.range' 3 (N-2)).all
      (fun p => if p.minFac == p then decide (0 ≤ c a N p) else true)) = true := check
  have hval := List.all_eq_true.mp hchk p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
  rw [if_pos (beq_iff_eq.mpr hp.minFac_eq)] at hval
  have hh : 0 ≤ (c a N p : ℝ) := by exact_mod_cast (of_decide_eq_true hval : 0 ≤ c a N p)
  have hcost : (c a N p:ℝ) ≤
      10000000 * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) :=
    clipped_cost ha hy hp.pos b hb
  exact mul_nonneg (Real.log_natCast_nonneg p) (le_min le_rfl (by linarith only [hh,hcost]))

set_option maxHeartbeats 1500000 in
lemma short_interval (a N : ℕ) (v : ℤ) (h3 : 3 ≤ N) (hU : N < 3000)
    (hv : 0 ≤ v) (hv' : 143 ≤ N → v ≤ 170000)
    (check :
      let w : ℕ → ℤ := fun d =>
        if d % 2 == 0 then 0 else
        (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
      let clip : ℕ → ℕ → ℤ := fun a d =>
        let n := w d
        if d ≤ a then n else min 0 n
      let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
        ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
      let bits : ℕ → ℕ → ℕ :=
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
      let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
      let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
      let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
        if p.minFac == p then
          let v := min w (c a b p)
          v * (if v < 0 then u p else l p)
        else 0
      (v:ℤ) * (8*u (N+1)-3*l 2)+3*40960000000000*10050000 ≤
        3 * ((List.range' 3 (N-2)).map (score a N v)).sum)
    {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^25) (ha : a ≤ y) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 201/200 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  intro net
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  let C := fun p : ℕ => -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)
  let B := ∑ p ∈ (Icc 3 N).filter Nat.Prime, Real.log p * min ((v:ℝ)/10000000) (C p)
  let s := ((List.range' 3 (N-2)).map (score a N v)).sum
  have log_bounds := price_bound bits (fun _ => rfl) (fun _ _ => rfl) l u
    (fun _ => rfl) (fun _ => rfl)
  have hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B := by
    let f := fun p => let z := min v (c a N p)
                      z * (if z < 0 then u p else l p)
    apply price_total h3 v f C
    intro p hp hpn
    have pc : (c a N p:ℝ) ≤ 10000000 * C p :=
      clipped_cost ha hy (by omega : 0 < p) b hb
    have lp : (l p : ℝ) ≤ 40960000000000 * Real.log p ∧
        40960000000000 * Real.log p ≤ (u p : ℝ) := log_bounds p (by omega) (by omega)
    exact price_single pc lp.1 lp.2
  have hl : (l 2:ℝ) ≤ 40960000000000 * Real.log 2 :=
    by simpa only [Nat.cast_ofNat] using (show (l 2:ℝ) ≤ 40960000000000 * Real.log ((2:ℕ):ℝ) from
      (log_bounds 2 (by decide) (by decide)).1)
  have hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u (N+1):ℝ) :=
    (log_bounds (N+1) (by omega) (by omega)).2
  have hcalc : v * (8*u (N+1)-3*l 2)+3*40960000000000*10050000 ≤ 3*s := check
  have hv0 : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have base : B - ((v:ℝ)/10000000) * Real.log m ≤ net :=
    capped_lower hm hy b hb _ (by positivity)
  constructor
  · intro hw
    have hh := hw.trans_le (Nat.pow_le_pow_left (by omega : y+1 ≤ N+1) 8)
    exact (finish_price m N v _ _ _ B hv hl hu (mass_condition hm hh) hs hcalc).trans base
  · intro hy'
    have h1 : (2*1:ℕ)^3 < (N+1)^8 := lt_of_lt_of_le (by decide : (2*1:ℕ)^3 < 4^8)
      (Nat.pow_le_pow_left (by omega) _)
    have hB := finish_price 1 N v _ _ _ B hv hl hu (mass_condition (by decide) h1) hs hcalc
    rw [Nat.cast_one,Real.log_one,mul_zero,sub_zero] at hB
    have hvm : (v:ℝ) ≤ 170000 := by exact_mod_cast hv' (by omega)
    have hlm : Real.log m ≤ 58 := by
      have h := log_up (k:=25) hm (by omega)
      norm_num at h
      linarith only [h]
    have hx := mul_le_mul hvm hlm (Real.log_natCast_nonneg m) (by norm_num)
    exact le_trans (by linarith only [hx,hB]) base

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_1 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (14-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 1 14 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_15 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (50-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 15 50 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_51 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (114-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 51 114 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_115 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (142-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 115 142 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_68 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (333333:ℤ) * (8*u (76+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (76-2)).map (score 68 76 333333)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_77 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (277777:ℤ) * (8*u (86+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (86-2)).map (score 77 86 277777)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_87 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (238095:ℤ) * (8*u (94+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (94-2)).map (score 87 94 238095)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_95 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (238095:ℤ) * (8*u (97+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (97-2)).map (score 95 97 238095)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_98 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (217391:ℤ) * (8*u (114+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (114-2)).map (score 98 114 217391)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_115 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (170000:ℤ) * (8*u (144+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (144-2)).map (score 115 144 170000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_145 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (142857:ℤ) * (8*u (182+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (182-2)).map (score 145 182 142857)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_183 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (121951:ℤ) * (8*u (218+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (218-2)).map (score 183 218 121951)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_219 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (100000:ℤ) * (8*u (258+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (258-2)).map (score 219 258 100000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_259 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (89285:ℤ) * (8*u (318+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (318-2)).map (score 259 318 89285)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_319 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (66666:ℤ) * (8*u (394+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (394-2)).map (score 319 394 66666)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_395 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (56179:ℤ) * (8*u (480+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (480-2)).map (score 395 480 56179)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_481 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (45045:ℤ) * (8*u (580+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (580-2)).map (score 481 580 45045)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_581 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (40000:ℤ) * (8*u (688+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (688-2)).map (score 581 688 40000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_689 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (34246:ℤ) * (8*u (830+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (830-2)).map (score 689 830 34246)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_831 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (28409:ℤ) * (8*u (994+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (994-2)).map (score 831 994 28409)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_995 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (24509:ℤ) * (8*u (1166+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1166-2)).map (score 995 1166 24509)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1167 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (21459:ℤ) * (8*u (1364+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1364-2)).map (score 1167 1364 21459)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1365 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (17793:ℤ) * (8*u (1622+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1622-2)).map (score 1365 1622 17793)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1623 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (15151:ℤ) * (8*u (1936+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1936-2)).map (score 1623 1936 15151)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1937 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (13157:ℤ) * (8*u (2244+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2244-2)).map (score 1937 2244 13157)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_2245 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (11337:ℤ) * (8*u (2602+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2602-2)).map (score 2245 2602 11337)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_2603 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (9823:ℤ) * (8*u (2999+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2999-2)).map (score 2603 2999 9823)).sum := by
  decide +kernel

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma initial_nonneg {m y : ℕ} (hm : 0 < m) (hl : 1 ≤ y) (hu : y ≤ 142)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    0 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  by_cases cut : y < 51
  · by_cases cut : y < 15
    · exact short_positive 1 14 (by decide) positive_1 hm (by omega) (by omega) b hb
    · exact short_positive 15 50 (by decide) positive_15 hm (by omega) (by omega) b hb
  · by_cases cut : y < 115
    · exact short_positive 51 114 (by decide) positive_51 hm (by omega) (by omega) b hb
    · exact short_positive 115 142 (by decide) positive_115 hm (by omega) (by omega) b hb

set_option maxHeartbeats 2400000 in
lemma short_rows {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^25) (hl : 68 ≤ y) (hu : y < 3000)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 201/200 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  by_cases cut : y < 395
  · by_cases cut : y < 115
    · by_cases cut : y < 87
      · by_cases cut : y < 77
        · exact short_interval 68 76 333333 (by decide) (by decide) (by decide)
            (by decide) test_68 hm hm' (by omega) (by omega) b hb
        · exact short_interval 77 86 277777 (by decide) (by decide) (by decide)
            (by decide) test_77 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 95
        · exact short_interval 87 94 238095 (by decide) (by decide) (by decide)
            (by decide) test_87 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 98
          · exact short_interval 95 97 238095 (by decide) (by decide) (by decide)
              (by decide) test_95 hm hm' (by omega) (by omega) b hb
          · exact short_interval 98 114 217391 (by decide) (by decide) (by decide)
              (by decide) test_98 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 219
      · by_cases cut : y < 145
        · exact short_interval 115 144 170000 (by decide) (by decide) (by decide)
            (by decide) test_115 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 183
          · exact short_interval 145 182 142857 (by decide) (by decide) (by decide)
              (by decide) test_145 hm hm' (by omega) (by omega) b hb
          · exact short_interval 183 218 121951 (by decide) (by decide) (by decide)
              (by decide) test_183 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 259
        · exact short_interval 219 258 100000 (by decide) (by decide) (by decide)
            (by decide) test_219 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 319
          · exact short_interval 259 318 89285 (by decide) (by decide) (by decide)
              (by decide) test_259 hm hm' (by omega) (by omega) b hb
          · exact short_interval 319 394 66666 (by decide) (by decide) (by decide)
              (by decide) test_319 hm hm' (by omega) (by omega) b hb
  · by_cases cut : y < 1167
    · by_cases cut : y < 689
      · by_cases cut : y < 481
        · exact short_interval 395 480 56179 (by decide) (by decide) (by decide)
            (by decide) test_395 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 581
          · exact short_interval 481 580 45045 (by decide) (by decide) (by decide)
              (by decide) test_481 hm hm' (by omega) (by omega) b hb
          · exact short_interval 581 688 40000 (by decide) (by decide) (by decide)
              (by decide) test_581 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 831
        · exact short_interval 689 830 34246 (by decide) (by decide) (by decide)
            (by decide) test_689 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 995
          · exact short_interval 831 994 28409 (by decide) (by decide) (by decide)
              (by decide) test_831 hm hm' (by omega) (by omega) b hb
          · exact short_interval 995 1166 24509 (by decide) (by decide) (by decide)
              (by decide) test_995 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 1937
      · by_cases cut : y < 1365
        · exact short_interval 1167 1364 21459 (by decide) (by decide) (by decide)
            (by decide) test_1167 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 1623
          · exact short_interval 1365 1622 17793 (by decide) (by decide) (by decide)
              (by decide) test_1365 hm hm' (by omega) (by omega) b hb
          · exact short_interval 1623 1936 15151 (by decide) (by decide) (by decide)
              (by decide) test_1623 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 2245
        · exact short_interval 1937 2244 13157 (by decide) (by decide) (by decide)
            (by decide) test_1937 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 2603
          · exact short_interval 2245 2602 11337 (by decide) (by decide) (by decide)
              (by decide) test_2245 hm hm' (by omega) (by omega) b hb
          · exact short_interval 2603 2999 9823 (by decide) (by decide) (by decide)
              (by decide) test_2603 hm hm' (by omega) (by omega) b hb

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma little_prefix (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (x : ℕ) (hx : x < 11) :
    1000 * (∑ j ∈ Ioc 0 x, b j) ≤
        ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ) := by
  have h : ∀ t : Fin 11, 1000 * (∑ j ∈ Ioc 0 t.val,
      if j.Coprime 2 then (μ j : ℚ)/j.totient else 0) ≤
        ((if t.val < 3 then 1000 else if t.val < 5 then 500 else if t.val < 7 then 250
        else if t.val < 11 then 84 else 26 : ℕ) : ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr (h ⟨x,hx⟩)
  simp only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q:ℝ)), Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_zero, Rat.cast_ofNat] at hc
  simpa only [hb] using hc

end GoldbachSingular

end Medium
end

-- Charge
section
namespace Medium.GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def extras : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41}
def fee (p : ℕ) : ℕ :=
  if p ∈ extras then
    if p = 3 then 2010 else
    if p = 5 then 619 else
    if p = 7 then 351 else
    if p = 11 then 173 else
    if p = 13 then 133 else
    if p = 17 then 84 else
    if p = 19 then 68 else
    if p = 23 then 46 else
    if p = 29 then 25 else
    if p = 31 then 20 else
    if p = 37 then 8 else
    if p = 41 then 2 else 0
  else 0

def ceiling (x : ℕ) : ℕ :=
  if x < 3 then 100000 else if x < 5 then 50000 else if x < 7 then 25000
  else if x < 11 then 8400 else if x < 20 then 2600 else 2000

def recCap (p q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 100000)
    (fun _ f t => (ceiling (t/q) + f (t/q) + (p-2)) / (p-1))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
lemma cap_high :
    ((List.range' 3 40).all
      (fun q => if q.Prime then @decide _ (Nat.decLe (recCap q q 14 1048576) (50 + fee q))
        else true)) = true ∧
    recCap 43 70 14 1048576 ≤ 50 ∧ recCap 71 228 14 1048576 ≤ 50 ∧
    recCap 229 4001 14 1048576 ≤ 50 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma high_cost {D p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (A C : ℕ → ℝ)
    (h0 : C 0 = 0)
    (h : ∀ y, C y = (A (y/p)+C (y/p))/((p:ℝ)-1))
    (hA : ∀ x : ℕ, x ≤ D → 100000*A x ≤ (ceiling x:ℝ))
    {y : ℕ} (hl : 1048576 ≤ y) (hu : y ≤ D) :
    100000*C y ≤ ((50+fee p : ℕ):ℝ) := by
  let E := ceiling
  let B := recCap
  have he (t x : ℕ) (ht : t ≤ x) : E x ≤ E t := by
    unfold E ceiling
    split_ifs <;> omega
  have he' (x : ℕ) : E x ≤ 100000 := he 0 x (Nat.zero_le _)
  have hx (u : ℕ) (hu : u ≤ D) : u/p ≤ D :=
    le_trans (Nat.div_le_self u p) hu
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hbase (u : ℕ) (hup : u ≤ D) : 100000 * C u ≤ 100000 := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rcases eq_or_ne u 0 with rfl | hne
      · norm_num [h0]
      have hd := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (show 1 < p by omega)
      have hi := ih (u/p) hd (hd.le.trans hup)
      have ha : 100000 * A (u/p) ≤ 100000 := (hA _ (hx u hup)).trans
        (by exact_mod_cast he' (u/p))
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos]
      linarith
  have hout (r s : ℕ) (hr : 3 ≤ r) (hrp : r ≤ p) (hps : p ≤ s) (k t u : ℕ) (htu : t ≤ u) (hup : u ≤ D) :
      100000 * C u ≤ (Nat.cast (B r s k t) : ℝ) := by
    induction k generalizing t u with
    | zero => exact (hbase u hup).trans_eq (by simp [B, recCap])
    | succ k ih =>
      have hd : t/s ≤ u/p := (Nat.div_le_div_right htu).trans (Nat.div_le_div_left hps hp.pos)
      have hi := ih _ _ hd ((Nat.div_le_self _ _).trans hup)
      have ha : 100000 * A (u/p) ≤ (E (t/s):ℝ) :=
        (hA _ (hx u hup)).trans (Nat.cast_le.mpr (he _ _ hd))
      have hn : E (t/s) + B r s k (t/s) ≤ B r s (k+1) t * (p-1) := by
        refine le_trans ?_ (Nat.mul_le_mul_left (B r s (k+1) t) (Nat.sub_le_sub_right hrp 1))
        let a := E (t/s) + B r s k (t/s)
        change a ≤ (a+(r-2))/(r-1) * (r-1)
        have hm := Nat.mod_lt (a+(r-2)) (by omega : 0 < r-1)
        have hh := Nat.div_add_mod (a+(r-2)) (r-1)
        rw [Nat.mul_comm] at hh
        omega
      have hnr : (E (t/s):ℝ) + Nat.cast (B r s k (t/s)) ≤ (Nat.cast (B r s (k+1) t) : ℝ)*((p:ℝ)-1) := by
        have hm := (Nat.cast_le (α:=ℝ)).mpr hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hm
        exact hm
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos, mul_add]
      exact (add_le_add ha hi).trans hnr
  have check := cap_high
  by_cases hlim : p < 43
  · have hval := List.all_eq_true.mp check.1 p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
    rw [if_pos hp] at hval
    have hw : B p p 14 1048576 ≤ 50+fee p := @of_decide_eq_true _ (Nat.decLe _ _) hval
    exact (hout p p hp3 le_rfl le_rfl 14 _ _ hl hu).trans (Nat.cast_le.mpr hw)
  have hJ : (50:ℝ) ≤ ((50+fee p : ℕ):ℝ) := by exact_mod_cast Nat.le_add_right 50 (fee p)
  apply le_trans _ hJ
  by_cases h70 : p ≤ 70
  · exact (hout 43 70 (by decide) (by omega) h70 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.1)
  by_cases h228 : p ≤ 228
  · exact (hout 71 228 (by decide) (by omega) h228 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.1)
  by_cases h4001 : p ≤ 4001
  · exact (hout 229 4001 (by decide) (by omega) h4001 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2)
  have hbig : (4002:ℝ) ≤ p := by exact_mod_cast (show 4002 ≤ p by omega)
  have ha : 100000 * A (y/p) ≤ 100000 := (hA _ (hx y hu)).trans
    (by exact_mod_cast he' (y/p))
  have hi := hbase (y/p) ((Nat.div_le_self _ _).trans hu)
  rw [h y, ← mul_div_assoc, div_le_iff₀ hpos]
  linarith

set_option maxHeartbeats 1800000 in
lemma fees (P : Finset ℕ) : (∑ p ∈ P, Real.log p * (fee p:ℝ)) ≤ 5800 := by
  have hz : (∑ p ∈ P, Real.log p * (fee p : ℝ)) = ∑ p ∈ P ∩ extras, Real.log p * (fee p : ℝ) := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp h
    have h' : p ∉ extras := fun he => h (mem_inter.mpr ⟨hp,he⟩)
    simp [fee,h']
  rw [hz]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg (fee p)))).trans ?_
  have hb (n : ℕ) (x : ℝ) (hx : 0 < x) (h : x ≤ 2.7^n) : Real.log x ≤ n := by
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
      (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) n
    rw [← Real.exp_nat_mul,mul_one] at he
    exact (Real.log_le_iff_le_exp hx).mpr (h.trans he)
  norm_num [extras,fee]
  have h7 := hb 2 7 (by norm_num) (by norm_num)
  have h11 := hb 3 11 (by norm_num) (by norm_num)
  have h13 := hb 3 13 (by norm_num) (by norm_num)
  have h17 := hb 3 17 (by norm_num) (by norm_num)
  have h19 := hb 3 19 (by norm_num) (by norm_num)
  have h23 := hb 4 23 (by norm_num) (by norm_num)
  have h29 := hb 4 29 (by norm_num) (by norm_num)
  have h31 := hb 4 31 (by norm_num) (by norm_num)
  have h37 := hb 4 37 (by norm_num) (by norm_num)
  have h41 := hb 4 41 (by norm_num) (by norm_num)
  norm_num at h7 h11 h13 h17 h19 h23 h29 h31 h37 h41
  linarith [Real.log_three_lt_d9,Real.log_five_lt_d9]

lemma main_prefix {D m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^25)
    (hl : 1048576 ≤ y) (hu : y ≤ D)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hA : ∀ x : ℕ, x ≤ D →
      100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ))
    (hF : 1.09 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j)) :
    1.003 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p t : ℕ => -(∑ j ∈ (Ioc 0 t).filter (fun j => p ∣ j), b j)
  let P := m.primeFactors.erase 2
  let e := fee
  have hcost : 100000 * (∑ p ∈ P, Real.log p * C p y) ≤
      (∑ p ∈ P, Real.log p)*50 + ∑ p ∈ P, Real.log p * (e p:ℝ) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hstep := cost_step p hpr h3 b hb (fun t => ∑ j ∈ Ioc 0 t, b j) (C p)
      (fun _ => rfl) (fun _ => rfl)
    have h : 100000 * C p y ≤ ((50+e p : ℕ):ℝ) :=
      high_cost hpr h3 _ _ (by simp [C]) hstep hA hl hu
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)
  have hs : (∑ p ∈ P, Real.log p) ≤ 58 := by
    apply (mass hm).trans
    have h := log_up (k:=25) hm (by omega)
    norm_num at h
    linarith
  have he : (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ 5800 := fees P
  change 1.003 ≤ _ - ∑ p ∈ P, Real.log p * C p y
  linarith only [hF,hcost,hs,he]

end Medium.GoldbachSingular

namespace Medium.GoldbachSingular
open MainWeight Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma sub20 (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (x : ℕ) (hx : x < 20) :
    100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ) := by
  have h : ∀ t : Fin 20, 100000 * (∑ j ∈ Ioc 0 t.val,
      if j.Coprime 2 then (μ j : ℚ)/j.totient else 0) ≤ (ceiling t.val : ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr (h ⟨x,hx⟩)
  simp only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q:ℝ)), Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_zero, Rat.cast_ofNat] at hc
  simpa only [hb] using hc

def OddRows : Prop :=
  (∀ x : ℕ, 20 ≤ x → x < 250000 →
    ∑ j ∈ (Ioc 0 x).filter (fun j => j.Coprime 2), (μ j : ℝ)/j.totient ≤ 1/50) ∧
  (∀ y : ℕ, 3000 ≤ y → y < 10000 →
    61/50 ≤ -(∑ j ∈ (Ioc 0 y).filter (fun j => j.Coprime 2),
      (μ j : ℝ)/j.totient * Real.log j))

theorem medium (s : Small) (r : OddRows) (m D : ℕ) (hm : 0 < m) (hd : 1048576 ≤ D)
    (hu : D < 2000000000) (hsize : (2*m)^3 < (D+1)^8) (u : Limit D) :
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) := by
  have hlim : 2*m < 10^25 := by
    by_contra! hc
    have hi := Nat.pow_le_pow_left hc 3
    have hl := Nat.pow_le_pow_left (show D+1 ≤ 2000000000 by omega) 8
    omega
  let b : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime 2 then (μ j : ℝ)/j.totient else 0, by simp⟩
  let f : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0,by simp⟩
  have hb (j : ℕ) : b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0 := rfl
  have hf (j : ℕ) : f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0 := rfl
  obtain ⟨c,hc,hc0,hid⟩ := CoreEuler.remove_factors 2 (2*m) (dvd_mul_right _ _) b f hb hf
  have mass20 : ∀ x : ℕ, x ≤ D → 100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ) := by
    intro x hx
    by_cases hlow : x < 20
    · exact sub20 b hb x hlow
    have he : ceiling x = 2000 := by unfold ceiling; split_ifs <;> omega
    rw [he,Nat.cast_ofNat]
    by_cases hm1 : x < 250000
    · have hp := r.1 x (by omega) hm1
      rw [sum_filter] at hp
      change (∑ j ∈ Ioc 0 x, b j) ≤ 1/50 at hp
      linarith only [hp]
    · linarith only [Mo_odd s u (by omega : 250000 ≤ x) hx b hb]
  have he : -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) =
      -(∑ d ∈ Ioc 0 D, f d * Real.log d) := by
    rw [sum_filter,show Icc 1 D = Ioc 0 D by ext; simp; omega]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [hf]
    split <;> ring
  rw [he]
  apply lt_of_lt_of_le (show (1:ℝ) < 1.003 by norm_num)
  refine transfer m D hm (by omega) b f c hb hf hc hc0 hid _ ?_
  intro y hy hdy
  by_cases heq : y = D
  · subst y
    rw [if_pos rfl]
    exact main_prefix hm hlim hd le_rfl b hb mass20
      ((medium_main hd).trans (Vo_odd s u (by omega) le_rfl b hb))
  rw [if_neg heq]
  by_cases h3000 : 3000 ≤ y
  · apply large_prefix hm hlim h3000 hdy b hb
    · intro x hx
      by_cases h11 : x < 11
      · exact little_prefix b hb x h11
      rw [if_neg (by omega : ¬ x < 3), if_neg (by omega : ¬ x < 5),
        if_neg (by omega : ¬ x < 7), if_neg h11,Nat.cast_ofNat]
      have cap : ceiling x ≤ 2600 := by unfold ceiling; split_ifs <;> omega
      have hR : (ceiling x:ℝ) ≤ 2600 := by exact_mod_cast cap
      linarith only [mass20 x hx,hR]
    · by_cases h1 : y < 10000
      · have h := r.2 y h3000 h1
        refine le_trans (by norm_num : (0.3:ℝ) ≤ 61/50) ?_
        simpa only [hb,sum_filter,ite_mul,zero_mul] using h
      exact (medium_low (le_of_not_gt h1)).trans (Vo_odd s u h3000 hdy b hb)
  · by_cases h142 : y ≤ 142
    · exact initial_nonneg hm hy h142 b hb
    exact (short_rows hm hlim (by omega) (by omega) b hb).2 (by omega)
end Medium.GoldbachSingular
end

-- NewAnalytic
section
namespace MainWeight.Sharp
open Finset ArithmeticFunction CoreEuler
open scoped ArithmeticFunction.Moebius

lemma concentrate (s : Small) {D : ℕ} (u : Limit D) (k : ℕ) {y : ℝ}
    (hl : 5908 * 2^k ≤ y) (hd : y ≤ D) :
    |Mo y| ≤ 0.0066 + (0.708^k*1.74) / Real.sqrt y ∧
    |Mo y| * Real.log y ≤ 0.0646 + (0.708^k*1.74) / Real.sqrt y * Real.log y := by
  induction k generalizing y with
  | zero =>
    obtain ⟨h₁,h₂,_⟩ := odd_control s u (by norm_num at hl; linarith : 1 ≤ y) hd
    simpa using And.intro h₁ h₂
  | succ k ih =>
    have h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hl
    have h0 : 11815 ≤ y := by linarith
    have yp : 0 < y := by linarith
    have hy := Real.log_nonneg (by linarith : 1 ≤ y)
    obtain ⟨hm,hm'⟩ := upper_M u h0 hd
    obtain ⟨hp,hp'⟩ := ih (y:=y/2) (by linarith) (by linarith)
    have h : |Mo y| ≤ |M y| + |Mo (y/2)| / 2 := by
      rw [Mo_step y]
      simpa only [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] using abs_add_le (M y) (Mo (y/2)/2)
    have he := even_div yp (0.708^k*1.74) (by positivity)
    rw [pow_succ',mul_assoc (0.708:ℝ)]
    constructor
    · linarith only [h,hm,hp,he]
    rw [Real.log_div yp.ne' (by norm_num)] at hp'
    have hmul := mul_le_mul_of_nonneg_right hp (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [hm', Real.log_two_lt_d9, hp', hmul,
      mul_le_mul_of_nonneg_right he hy, mul_le_mul_of_nonneg_right h hy]

lemma delta_single (s : Small) {D x : ℕ} (u : Limit D) (hx : 1048576 ≤ x) (hd : x ≤ D) :
    |2 - Vo x + Real.log x * Mo x| ≤ 0.0712 + (6.9+0.16*Real.log x) / Real.sqrt x := by
  have xp : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have dx : (x:ℝ) ≤ D := by exact_mod_cast hd
  have hy : 5908 * (2:ℝ)^7 ≤ x := by
    exact le_trans (b:=1048576) (by norm_num) (by exact_mod_cast hx)
  have h := (concentrate s u 7 hy dx).2
  have h' := (odd_control s u xp dx).2.2
  refine (abs_add_le ..).trans ?_
  rw [abs_sub_comm,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  have he : ((0.708:ℝ)^7*1.74)/Real.sqrt x ≤ 0.16/Real.sqrt x := by gcongr; norm_num
  rw [add_div, mul_comm (0.16:ℝ),mul_div_assoc]
  linarith only [h,h',mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg x)]

lemma kernel_improved {x : ℕ} (hx : 3000 ≤ x) (F : ℕ → ℝ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : |F 1| ≤ a+c)
    (hu : ∀ r ∈ Ioc 0 x, |F r| ≤ a + Real.sqrt r * b) :
    (∑ r ∈ Ioc 0 x, kernel r * F r) ≤ 1.43*a + 2*b + c := by
  have h : (∑ r ∈ Ioc 0 x, kernel r * F r) + (b-c) ≤
      (∑ r ∈ Ioc 0 x, |kernel r|) * a + (∑ r ∈ Ioc 0 x, |kernel r| * Real.sqrt r) * b := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    have he : 1 ∈ Ioc 0 x := mem_Ioc.mpr ⟨Nat.one_pos,by omega⟩
    rw [← add_sum_erase _ _ he, add_right_comm, ← add_sum_erase _ (fun r =>
      |kernel r| * a + |kernel r| * Real.sqrt r * b) he]
    apply add_le_add
    · have hk : kernel 1 = 1 := by simp [kernel,mask,baseH]
      rw [hk,abs_one,one_mul,one_mul,one_mul,Nat.cast_one,Real.sqrt_one,one_mul]
      linarith only [h1,le_abs_self (F 1)]
    refine sum_le_sum fun r hr => ?_
    rw [mul_assoc,← mul_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu r (mem_of_mem_erase hr)) (abs_nonneg _)
  obtain ⟨_,h0,h2⟩ := kernel_bounds x hx
  linarith only [h,mul_le_mul_of_nonneg_right h0 ha,mul_le_mul_of_nonneg_right h2 hb]

lemma Vo_special (s : Small) {D x : ℕ} (u : Limit D) (hx : 1048576 ≤ x) (hd : x ≤ D)
    (b : ArithmeticFunction ℝ) (hb : ∀ j, b j = if j.Coprime 2 then (μ j:ℝ)/j.totient else 0) :
    1.1948 - (26.7+3.64*Real.log x)/Real.sqrt x ≤ -(∑ j ∈ Ioc 0 x, b j * Real.log j) := by
  let t := Real.log x
  have ht : 0 ≤ t := Real.log_natCast_nonneg _
  have h3 : 3000 ≤ x := by omega
  have h := kernel_improved h3 (fun r => 2 - Vo ((x:ℝ)/r) + t*Mo ((x:ℝ)/r))
    (by norm_num : (0:ℝ) ≤ 0.0712)
    (by positivity : (0:ℝ) ≤ 0.0066 + (6.9+1.74*t)/Real.sqrt x)
    (c:=(6.9+0.16*t)/Real.sqrt x)
    (by simpa using delta_single s u hx hd)
    (fun r hr => (cut_control s u h3 hd r hr).2)
  have hlow := (kernel_bounds x h3).1
  rw [← kernel_factor b hb,ramare_hyperbola]
  have hcore : 1.1948 - (26.7+3.64*t)/Real.sqrt x ≤
      ∑ r ∈ Ioc 0 x, kernel r * (Vo ((x:ℝ)/r) - t*Mo ((x:ℝ)/r)) := by
    have eq : (∑ r ∈ Ioc 0 x, kernel r * (2 - Vo ((x:ℝ)/r) + t*Mo ((x:ℝ)/r))) =
        (∑ r ∈ Ioc 0 x, kernel r)*2 - ∑ r ∈ Ioc 0 x, kernel r * (Vo ((x:ℝ)/r) - t*Mo ((x:ℝ)/r)) := by
      rw [sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq] at h
    simp only [div_eq_mul_inv] at h hlow ⊢
    linarith only [hlow,h]
  simp only [Vo,Mo,Nat.floor_div_natCast,Nat.floor_natCast] at hcore
  exact hcore
lemma tail_drop {b x : ℝ} (hb : 0 < b) (hx : b ≤ x)
    (hb' : 2 ≤ Real.log b) :
    (26.7+3.64*Real.log x)/Real.sqrt x ≤ (26.7+3.64*Real.log b)/Real.sqrt b := by
  have h : Real.log b ≤ Real.log x := Real.log_le_log hb hx
  have he := decay_endpoint (x:=26.7) (y:=3.64) (c:=1/2) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) h (by linarith)
  have eq (z : ℝ) (hz : 0 < z) : Real.exp (-(1/2 * Real.log z)) = 1/Real.sqrt z := by
    rw [show 1/2*Real.log z = Real.log z/2 by ring, Real.exp_neg,← Real.log_sqrt hz.le,
      Real.exp_log (Real.sqrt_pos.mpr hz),one_div]
  rw [eq x (hb.trans_le hx),eq b hb] at he
  simpa only [mul_one_div] using he

lemma sharp_main {x : ℕ} (hx : 1048576 ≤ x) :
    (1.119:ℝ) ≤ 1.1948 - (26.7+3.64*Real.log x)/Real.sqrt x := by
  have h : Real.log 1048576 = 20 * Real.log 2 := by
    rw [show (1048576:ℝ) = 2^20 by norm_num,Real.log_pow];norm_num
  have hl : 2 ≤ Real.log 1048576 := by linarith [Real.log_two_gt_d9]
  have he := tail_drop (by norm_num) (show (1048576:ℝ) ≤ x by exact_mod_cast hx) hl
  rw [show Real.sqrt 1048576 = 1024 by rw [show (1048576:ℝ)=1024^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
  linarith only [he,h,Real.log_two_lt_d9]

lemma sharp_low {x : ℕ} (hx : 10000 ≤ x) :
    (0.435:ℝ) ≤ 1.188 - 3*((8.9+1.74*Real.log x)/Real.sqrt x) := by
  have h : Real.log 10000 = 4 * Real.log 10 := by
    rw [show (10000:ℝ) = 10^4 by norm_num,Real.log_pow];norm_num
  rw [Real.log_ten_eq] at h
  have hl : 2 ≤ Real.log 10000 := by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have he := transfer_exp (by norm_num) (show (10000:ℝ) ≤ x by exact_mod_cast hx) hl
  rw [show Real.sqrt 10000 = 100 by rw [show (10000:ℝ)=100^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
  linarith only [he,h,Real.log_two_lt_d9, Real.log_five_lt_d9]

end MainWeight.Sharp
end

-- SharpLarge
section
namespace MainWeight.Sharp
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

open CoreEuler

lemma window {D : ℕ} (hD : 1000000000000000 ≤ D) :
    let t := Real.log (D:ℝ)
    (2+1.42*t)*Real.exp (-(5/12*t)) ≤ 0.00054 ∧
    (0.02+0.0033*t)*Real.exp (-(1/6*t)) ≤ 0.00054 := by
  intro t
  let b := Real.log 1000000000000000
  have be : b = 15*Real.log 10 := by
    change Real.log (1000000000000000:ℝ) = _
    rw [show (1000000000000000:ℝ) = 10^15 by norm_num,Real.log_pow]
    norm_num
  have b0 : 34 ≤ b := by rw [be,Real.log_ten_eq]; linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have b1 : b ≤ 35 := by rw [be,Real.log_ten_eq]; linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have tb : b ≤ t := Real.log_le_log (by norm_num) (by exact_mod_cast hD)
  have b6 : (300:ℝ) ≤ Real.exp (1/6*b) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : 6 ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((6:ℕ):ℝ)*(1/6*b)=b by push_cast; ring, Real.exp_log (by norm_num : (0:ℝ)<1000000000000000)]
    norm_num
  have b12 : (100000:ℝ) ≤ Real.exp (5/12*b) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : 12 ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((12:ℕ):ℝ)*(5/12*b) = ((5:ℕ):ℝ)*b by push_cast; ring,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<1000000000000000)]
    norm_num
  constructor
  · refine (decay_endpoint (by norm_num) (by norm_num) (by norm_num) (by linarith) tb
      (by linarith)).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [b1,b12]
  · refine (decay_endpoint (by norm_num) (by norm_num) (by norm_num) (by linarith) tb
      (by linarith)).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [b1,b6]

theorem large_scalar (s : Small) {D : ℕ} (u : Limit D) (hD : 1000000000000000 ≤ D)
    (r : ℕ) (hr : r ∈ Ioc 0 D) :
    let t := Real.log (D:ℝ)
    let y := (D:ℝ) / r
    |1 - V y + t*M y| ≤ 0.0633 + Real.sqrt r * (0.00054 * Real.exp (-(t/12))) := by
  intro t y
  have hr' := mem_Ioc.mp hr
  have rp : (0:ℝ) < r := by exact_mod_cast hr'.1
  have dt : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have t0 : 0 ≤ t := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hy : 1 ≤ y := (one_le_div rp).mpr (by exact_mod_cast hr'.2)
  have hy0 : 0 < y := by linarith
  have hu : y ≤ (D:ℝ) := div_le_self dt.le (by exact_mod_cast hr'.1)
  have vs := upper_V s u hy hu
  have sy := Real.sqrt_pos.mpr hy0
  have sr : Real.sqrt r = Real.exp ((t-Real.log y)/2) := by
    unfold t y
    rw [Real.log_div dt.ne' rp.ne',sub_sub_cancel,← Real.log_sqrt rp.le, Real.exp_log (Real.sqrt_pos.mpr rp)]
  obtain ⟨h1,h2⟩ := window hD
  have basic : (2 + 1.42*t) / Real.sqrt y ≤
      Real.sqrt r * (0.00054 * Real.exp (-(t/12))) := by
    have eq : Real.exp (-(5/12*t)) * Real.sqrt r * Real.exp (-(t/12)) = 1 / Real.sqrt y := by
      rw [sr, ← Real.exp_add,← Real.exp_add,
        show -(5/12*t) + (t-Real.log y)/2 + -(t/12) = -(Real.log y/2) by ring,
        Real.exp_neg, ← Real.log_sqrt hy0.le,Real.exp_log sy,one_div]
    rw [div_eq_mul_one_div,← eq]
    have hb : (2+1.42*t)*Real.exp (-(5/12*t)) ≤ 0.00054 := h1
    calc _ = (2+1.42*t)*Real.exp (-(5/12*t)) * (Real.sqrt r * Real.exp (-(t/12))) := by ring
         _ ≤ 0.00054 * (Real.sqrt r * Real.exp (-(t/12))) :=
              mul_le_mul_of_nonneg_right hb (by positivity)
         _ = _ := by ring
  apply (abs_add_le ..).trans
  rw [abs_sub_comm, abs_mul, abs_of_nonneg t0]
  by_cases low : y < 11815
  · have w := mul_le_mul_of_nonneg_left (short_m s hy low).1 t0
    rw [add_div,mul_comm (1.42:ℝ) t,mul_div_assoc t] at basic
    linarith only [vs,w,basic]
  obtain ⟨h,h'⟩ := upper_M u (le_of_not_gt low) hu
  by_cases hi : t ≤ 2 * Real.log y
  · have t1 := mul_le_mul_of_nonneg_right hi (abs_nonneg (M y))
    have aux : 2/Real.sqrt y ≤ (2+1.42*t)/Real.sqrt y := by gcongr; linarith
    linarith only [h',t1,aux,basic,vs]
  have hlarge : 0.02 + 0.0033*t ≤ Real.sqrt r * (0.00054 * Real.exp (-(t/12))) := by
    have eq := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1/6*t)).le
    rw [mul_assoc,← Real.exp_add] at eq
    have hx : -(1/6*Real.log (D:ℝ)) + 1/6*t = 0 := by dsimp [t]; ring
    rw [hx,Real.exp_zero,mul_one] at eq
    refine eq.trans ?_
    rw [sr, mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hi])) (by norm_num)
  have hsmall : 2/Real.sqrt y ≤ 0.02 := by
    rw [div_le_iff₀ sy]
    have hg : (100:ℝ) ≤ Real.sqrt y := by
      apply (sq_le_sq₀ (by norm_num) sy.le).mp
      rw [Real.sq_sqrt hy0.le]
      linarith only [low]
    linarith
  linarith only [hlarge,hsmall,vs,mul_le_mul_of_nonneg_left h t0]

theorem transfer_large (s : Small) (hh : H4) (m D : ℕ) (hm : 0 < m)
    (hD : 1000000000000000 ≤ D) (hsize : (2*m)^3 < (D+1)^8) (u : Limit D) :
    1.104 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => if d.Coprime (2*m) then (μ d : ℝ)/d.totient else 0,
    by simp⟩
  let F : ArithmeticFunction ℝ := ⟨fun d => f d * (d:ℝ), by simp⟩
  let ph : ℕ → ℝ := fun p => if p ∣ 2*m then 1 else -1/((p:ℝ)-1)
  let h : ArithmeticFunction ℝ := ⟨fun r => (∏ p ∈ r.primeFactors, ph p)/(r:ℝ), by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => (μ j : ℝ)/(j:ℝ), by simp⟩
  have hf (d : ℕ) : f d = if d.Coprime (2*m) then (μ d : ℝ) / (d.totient : ℝ) else 0 := rfl
  have eul : F * (ζ : ArithmeticFunction ℝ) = prodPrimeFactors ph := by
    apply local_factor (2*m)
    intro d
    change f d * (d:ℝ) = _
    rw [hf]; split_ifs <;> simp
  have fac : h*G = f := by
    apply mobius_factorization
    · intro r
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      have l := congrArg (fun z : ArithmeticFunction ℝ => z r) eul
      simp only [coe_mul_zeta_apply, prodPrimeFactors_apply hr] at l
      exact congrArg (· / (r:ℝ)) l.symm
    · intro d; rfl

  let T := Real.log (D:ℝ)
  let w := 0.00054 * Real.exp (-(T/12))
  have htr : 1.104 + (∑ r ∈ Ioc 0 D, |h r| * (0.0633 + Real.sqrt r * w)) < ∑ r ∈ Ioc 0 D, h r := by
    obtain ⟨h0,h1,h2⟩ := boxed_coefficients hh m D hm (by omega) hsize h (fun _ => rfl)
    have hw : 0 ≤ w := by unfold w; positivity
    have b := mul_le_mul_of_nonneg_right h2 hw
    have e : (20 * Real.exp (Real.log D/12)) * w = 0.0108 := by
      unfold w T
      rw [mul_mul_mul_comm,← Real.exp_add, add_neg_cancel,Real.exp_zero]
      norm_num
    rw [mul_right_comm (_ * Real.exp _) _ w,e] at b
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
    linarith only [h0,h1,b]
  have err : (∑ r ∈ Ioc 0 D, (h r - h r*(V ((D:ℝ)/r) - T*M ((D:ℝ)/r)))) ≤
      ∑ r ∈ Ioc 0 D, |h r| * (0.0633 + Real.sqrt r*w) := by
    refine sum_le_sum fun r hr => ?_
    rw [show h r - h r*(V ((D:ℝ)/r) - T*M ((D:ℝ)/r)) =
      h r*(1 - V ((D:ℝ)/r) + T*M ((D:ℝ)/r)) by ring]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (large_scalar s u hD r hr) (abs_nonneg _)
  rw [sum_sub_distrib] at err
  have hcore : 1.104 < ∑ r ∈ Ioc 0 D, h r*(V ((D:ℝ)/r)-T*M ((D:ℝ)/r)) := by
    linarith only [err,htr]
  have hf' : -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) =
      -(∑ d ∈ Ioc 0 D, f d * Real.log d) := by
    rw [sum_filter,show Icc 1 D = Ioc 0 D by ext; simp; omega]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [hf]
    split <;> ring
  rw [hf',← fac,ramare_hyperbola]
  simp only [M,V,T,Nat.floor_div_natCast,Nat.floor_natCast] at hcore
  exact hcore
end MainWeight.Sharp
end

-- ShortRows
section
namespace Medium.GoldbachSingular.PreciseRows
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma finish_tight (m N : ℕ) (v l u s : ℤ) (B : ℝ)
    (hv : 0 ≤ v)
    (hl : (l:ℝ) ≤ 40960000000000 * Real.log 2)
    (hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u:ℝ))
    (hm : 3 * Real.log m ≤ 8 * Real.log ((N+1:ℕ):ℝ) - 3 * Real.log 2)
    (hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B)
    (h : v * (8*u-3*l)+3*40960000000000*11040000 ≤ 3*s) :
    1.104 ≤ B - ((v:ℝ)/10000000) * Real.log m := by
  have he : (v:ℝ) * (8*u-3*l)+3*40960000000000*11040000 ≤ 3*s := by exact_mod_cast h
  have hm' : 3*(40960000000000 * Real.log m) ≤ 8*u-3*(l:ℝ) := by
    linarith only [hm,hl,hu]
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv
  linarith only [he,hs,mul_le_mul_of_nonneg_left hm' hv']

set_option maxHeartbeats 1500000 in
lemma windowOK (a N : ℕ) (v : ℤ) (h3 : 3 ≤ N) (hU : N < 3000)
    (hv : 0 ≤ v) (hv' : 143 ≤ N → v ≤ 170000)
    (check :
      let w : ℕ → ℤ := fun d =>
        if d % 2 == 0 then 0 else
        (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
      let clip : ℕ → ℕ → ℤ := fun a d =>
        let n := w d
        if d ≤ a then n else min 0 n
      let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
        ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
      let bits : ℕ → ℕ → ℕ :=
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
      let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
      let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
      let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
        if p.minFac == p then
          let v := min w (c a b p)
          v * (if v < 0 then u p else l p)
        else 0
      (v:ℤ) * (8*u (N+1)-3*l 2)+3*40960000000000*11040000 ≤
        3 * ((List.range' 3 (N-2)).map (score a N v)).sum)
    {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^25) (ha : a ≤ y) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 1.104 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  intro net
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  let C := fun p : ℕ => -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)
  let B := ∑ p ∈ (Icc 3 N).filter Nat.Prime, Real.log p * min ((v:ℝ)/10000000) (C p)
  let s := ((List.range' 3 (N-2)).map (score a N v)).sum
  have log_bounds := price_bound bits (fun _ => rfl) (fun _ _ => rfl) l u
    (fun _ => rfl) (fun _ => rfl)
  have hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B := by
    let f := fun p => let z := min v (c a N p)
                      z * (if z < 0 then u p else l p)
    apply price_total h3 v f C
    intro p hp hpn
    have pc : (c a N p:ℝ) ≤ 10000000 * C p :=
      clipped_cost ha hy (by omega : 0 < p) b hb
    have lp : (l p : ℝ) ≤ 40960000000000 * Real.log p ∧
        40960000000000 * Real.log p ≤ (u p : ℝ) := log_bounds p (by omega) (by omega)
    exact price_single pc lp.1 lp.2
  have hl : (l 2:ℝ) ≤ 40960000000000 * Real.log 2 :=
    by simpa only [Nat.cast_ofNat] using (show (l 2:ℝ) ≤ 40960000000000 * Real.log ((2:ℕ):ℝ) from
      (log_bounds 2 (by decide) (by decide)).1)
  have hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u (N+1):ℝ) :=
    (log_bounds (N+1) (by omega) (by omega)).2
  have hcalc : v * (8*u (N+1)-3*l 2)+3*40960000000000*11040000 ≤ 3*s := check
  have hv0 : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have base : B - ((v:ℝ)/10000000) * Real.log m ≤ net :=
    capped_lower hm hy b hb _ (by positivity)
  constructor
  · intro hw
    have hh := hw.trans_le (Nat.pow_le_pow_left (by omega : y+1 ≤ N+1) 8)
    exact (finish_tight m N v _ _ _ B hv hl hu (mass_condition hm hh) hs hcalc).trans base
  · intro hy'
    have h1 : (2*1:ℕ)^3 < (N+1)^8 := lt_of_lt_of_le (by decide : (2*1:ℕ)^3 < 4^8)
      (Nat.pow_le_pow_left (by omega) _)
    have hB := finish_tight 1 N v _ _ _ B hv hl hu (mass_condition (by decide) h1) hs hcalc
    rw [Nat.cast_one,Real.log_one,mul_zero,sub_zero] at hB
    have hvm : (v:ℝ) ≤ 170000 := by exact_mod_cast hv' (by omega)
    have hlm : Real.log m ≤ 58 := by
      have h := log_up (k:=25) hm (by omega)
      norm_num at h
      linarith only [h]
    have hx := mul_le_mul hvm hlm (Real.log_natCast_nonneg m) (by norm_num)
    exact le_trans (by linarith only [hx,hB]) base

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_103 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (217391:ℤ) * (8*u (111+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (111-2)).map (score 103 111 217391)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_112 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (192307:ℤ) * (8*u (128+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (128-2)).map (score 112 128 192307)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_129 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (172413:ℤ) * (8*u (142+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (142-2)).map (score 129 142 172413)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_143 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (166666:ℤ) * (8*u (154+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (154-2)).map (score 143 154 166666)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_155 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (151515:ℤ) * (8*u (160+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (160-2)).map (score 155 160 151515)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_161 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (142857:ℤ) * (8*u (182+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (182-2)).map (score 161 182 142857)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_183 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (128205:ℤ) * (8*u (208+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (208-2)).map (score 183 208 128205)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_209 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (113636:ℤ) * (8*u (234+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (234-2)).map (score 209 234 113636)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_235 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (100000:ℤ) * (8*u (264+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (264-2)).map (score 235 264 100000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_265 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (94339:ℤ) * (8*u (302+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (302-2)).map (score 265 302 94339)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_303 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (76923:ℤ) * (8*u (338+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (338-2)).map (score 303 338 76923)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_339 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (73529:ℤ) * (8*u (380+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (380-2)).map (score 339 380 73529)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_381 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (64102:ℤ) * (8*u (426+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (426-2)).map (score 381 426 64102)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_427 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (56179:ℤ) * (8*u (484+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (484-2)).map (score 427 484 56179)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_485 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (51020:ℤ) * (8*u (552+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (552-2)).map (score 485 552 51020)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_553 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (45045:ℤ) * (8*u (590+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (590-2)).map (score 553 590 45045)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_591 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (43103:ℤ) * (8*u (666+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (666-2)).map (score 591 666 43103)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_667 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (36231:ℤ) * (8*u (773+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (773-2)).map (score 667 773 36231)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_774 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (32051:ℤ) * (8*u (878+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (878-2)).map (score 774 878 32051)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_879 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (28735:ℤ) * (8*u (978+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (978-2)).map (score 879 978 28735)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_979 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (25773:ℤ) * (8*u (1114+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (1114-2)).map (score 979 1114 25773)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1115 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (22831:ℤ) * (8*u (1262+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (1262-2)).map (score 1115 1262 22831)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1263 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (20576:ℤ) * (8*u (1388+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (1388-2)).map (score 1263 1388 20576)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1389 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (18315:ℤ) * (8*u (1528+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (1528-2)).map (score 1389 1528 18315)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1529 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (16722:ℤ) * (8*u (1716+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (1716-2)).map (score 1529 1716 16722)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1717 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (15151:ℤ) * (8*u (1936+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (1936-2)).map (score 1717 1936 15151)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1937 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (13661:ℤ) * (8*u (2144+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (2144-2)).map (score 1937 2144 13661)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_2145 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (12195:ℤ) * (8*u (2414+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (2414-2)).map (score 2145 2414 12195)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_2415 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (10775:ℤ) * (8*u (2732+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (2732-2)).map (score 2415 2732 10775)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_2733 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (9823:ℤ) * (8*u (2999+1)-3*l 2)+3*40960000000000*11040000 ≤
    3 * ((List.range' 3 (2999-2)).map (score 2733 2999 9823)).sum := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma sufficient {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^25) (hl : 103 ≤ y) (hu : y < 3000)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 1.104 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  by_cases cut : y < 553
  · by_cases cut : y < 209
    · by_cases cut : y < 143
      · by_cases cut : y < 112
        · exact windowOK 103 111 217391 (by decide) (by decide) (by decide)
              (by decide) sample_103 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 129
          · exact windowOK 112 128 192307 (by decide) (by decide) (by decide)
                (by decide) sample_112 hm hm' (by omega) (by omega) b hb
          · exact windowOK 129 142 172413 (by decide) (by decide) (by decide)
                (by decide) sample_129 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 161
        · by_cases cut : y < 155
          · exact windowOK 143 154 166666 (by decide) (by decide) (by decide)
                (by decide) sample_143 hm hm' (by omega) (by omega) b hb
          · exact windowOK 155 160 151515 (by decide) (by decide) (by decide)
                (by decide) sample_155 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 183
          · exact windowOK 161 182 142857 (by decide) (by decide) (by decide)
                (by decide) sample_161 hm hm' (by omega) (by omega) b hb
          · exact windowOK 183 208 128205 (by decide) (by decide) (by decide)
                (by decide) sample_183 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 339
      · by_cases cut : y < 265
        · by_cases cut : y < 235
          · exact windowOK 209 234 113636 (by decide) (by decide) (by decide)
                (by decide) sample_209 hm hm' (by omega) (by omega) b hb
          · exact windowOK 235 264 100000 (by decide) (by decide) (by decide)
                (by decide) sample_235 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 303
          · exact windowOK 265 302 94339 (by decide) (by decide) (by decide)
                (by decide) sample_265 hm hm' (by omega) (by omega) b hb
          · exact windowOK 303 338 76923 (by decide) (by decide) (by decide)
                (by decide) sample_303 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 427
        · by_cases cut : y < 381
          · exact windowOK 339 380 73529 (by decide) (by decide) (by decide)
                (by decide) sample_339 hm hm' (by omega) (by omega) b hb
          · exact windowOK 381 426 64102 (by decide) (by decide) (by decide)
                (by decide) sample_381 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 485
          · exact windowOK 427 484 56179 (by decide) (by decide) (by decide)
                (by decide) sample_427 hm hm' (by omega) (by omega) b hb
          · exact windowOK 485 552 51020 (by decide) (by decide) (by decide)
                (by decide) sample_485 hm hm' (by omega) (by omega) b hb
  · by_cases cut : y < 1263
    · by_cases cut : y < 774
      · by_cases cut : y < 591
        · exact windowOK 553 590 45045 (by decide) (by decide) (by decide)
              (by decide) sample_553 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 667
          · exact windowOK 591 666 43103 (by decide) (by decide) (by decide)
                (by decide) sample_591 hm hm' (by omega) (by omega) b hb
          · exact windowOK 667 773 36231 (by decide) (by decide) (by decide)
                (by decide) sample_667 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 979
        · by_cases cut : y < 879
          · exact windowOK 774 878 32051 (by decide) (by decide) (by decide)
                (by decide) sample_774 hm hm' (by omega) (by omega) b hb
          · exact windowOK 879 978 28735 (by decide) (by decide) (by decide)
                (by decide) sample_879 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 1115
          · exact windowOK 979 1114 25773 (by decide) (by decide) (by decide)
                (by decide) sample_979 hm hm' (by omega) (by omega) b hb
          · exact windowOK 1115 1262 22831 (by decide) (by decide) (by decide)
                (by decide) sample_1115 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 1937
      · by_cases cut : y < 1529
        · by_cases cut : y < 1389
          · exact windowOK 1263 1388 20576 (by decide) (by decide) (by decide)
                (by decide) sample_1263 hm hm' (by omega) (by omega) b hb
          · exact windowOK 1389 1528 18315 (by decide) (by decide) (by decide)
                (by decide) sample_1389 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 1717
          · exact windowOK 1529 1716 16722 (by decide) (by decide) (by decide)
                (by decide) sample_1529 hm hm' (by omega) (by omega) b hb
          · exact windowOK 1717 1936 15151 (by decide) (by decide) (by decide)
                (by decide) sample_1717 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 2415
        · by_cases cut : y < 2145
          · exact windowOK 1937 2144 13661 (by decide) (by decide) (by decide)
                (by decide) sample_1937 hm hm' (by omega) (by omega) b hb
          · exact windowOK 2145 2414 12195 (by decide) (by decide) (by decide)
                (by decide) sample_2145 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 2733
          · exact windowOK 2415 2732 10775 (by decide) (by decide) (by decide)
                (by decide) sample_2415 hm hm' (by omega) (by omega) b hb
          · exact windowOK 2733 2999 9823 (by decide) (by decide) (by decide)
                (by decide) sample_2733 hm hm' (by omega) (by omega) b hb

end Medium.GoldbachSingular.PreciseRows
namespace Medium.GoldbachSingular.ExtendedRows
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 1500000 in
lemma windowOK (a N : ℕ) (v : ℤ) (h3 : 3 ≤ N) (hU : N < 3000)
    (hv : 0 ≤ v) (hv' : 143 ≤ N → v ≤ 108000)
    (check :
      let w : ℕ → ℤ := fun d =>
        if d % 2 == 0 then 0 else
        (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
      let clip : ℕ → ℕ → ℤ := fun a d =>
        let n := w d
        if d ≤ a then n else min 0 n
      let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
        ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
      let bits : ℕ → ℕ → ℕ :=
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
      let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
      let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
      let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
        if p.minFac == p then
          let v := min w (c a b p)
          v * (if v < 0 then u p else l p)
        else 0
      (v:ℤ) * (8*u (N+1)-3*l 2)+3*40960000000000*10050000 ≤
        3 * ((List.range' 3 (N-2)).map (score a N v)).sum)
    {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^40) (ha : a ≤ y) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 201/200 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  intro net
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  let C := fun p : ℕ => -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)
  let B := ∑ p ∈ (Icc 3 N).filter Nat.Prime, Real.log p * min ((v:ℝ)/10000000) (C p)
  let s := ((List.range' 3 (N-2)).map (score a N v)).sum
  have log_bounds := price_bound bits (fun _ => rfl) (fun _ _ => rfl) l u
    (fun _ => rfl) (fun _ => rfl)
  have hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B := by
    let f := fun p => let z := min v (c a N p)
                      z * (if z < 0 then u p else l p)
    apply price_total h3 v f C
    intro p hp hpn
    have pc : (c a N p:ℝ) ≤ 10000000 * C p :=
      clipped_cost ha hy (by omega : 0 < p) b hb
    have lp : (l p : ℝ) ≤ 40960000000000 * Real.log p ∧
        40960000000000 * Real.log p ≤ (u p : ℝ) := log_bounds p (by omega) (by omega)
    exact price_single pc lp.1 lp.2
  have hl : (l 2:ℝ) ≤ 40960000000000 * Real.log 2 :=
    by simpa only [Nat.cast_ofNat] using (show (l 2:ℝ) ≤ 40960000000000 * Real.log ((2:ℕ):ℝ) from
      (log_bounds 2 (by decide) (by decide)).1)
  have hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u (N+1):ℝ) :=
    (log_bounds (N+1) (by omega) (by omega)).2
  have hcalc : v * (8*u (N+1)-3*l 2)+3*40960000000000*10050000 ≤ 3*s := check
  have hv0 : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have base : B - ((v:ℝ)/10000000) * Real.log m ≤ net :=
    capped_lower hm hy b hb _ (by positivity)
  constructor
  · intro hw
    have hh := hw.trans_le (Nat.pow_le_pow_left (by omega : y+1 ≤ N+1) 8)
    exact (finish_price m N v _ _ _ B hv hl hu (mass_condition hm hh) hs hcalc).trans base
  · intro hy'
    have h1 : (2*1:ℕ)^3 < (N+1)^8 := lt_of_lt_of_le (by decide : (2*1:ℕ)^3 < 4^8)
      (Nat.pow_le_pow_left (by omega) _)
    have hB := finish_price 1 N v _ _ _ B hv hl hu (mass_condition (by decide) h1) hs hcalc
    rw [Nat.cast_one,Real.log_one,mul_zero,sub_zero] at hB
    have hvm : (v:ℝ) ≤ 108000 := by exact_mod_cast hv' (by omega)
    have hlm : Real.log m ≤ 93 := by
      have h := log_up (k:=40) hm (by omega)
      norm_num at h
      linarith only [h]
    have hx := mul_le_mul hvm hlm (Real.log_natCast_nonneg m) (by norm_num)
    exact le_trans (by linarith only [hx,hB]) base

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_143 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (108000:ℤ) * (8*u (154+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (154-2)).map (score 143 154 108000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_155 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (108000:ℤ) * (8*u (184+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (184-2)).map (score 155 184 108000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_185 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (108000:ℤ) * (8*u (216+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (216-2)).map (score 185 216 108000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_217 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (100000:ℤ) * (8*u (258+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (258-2)).map (score 217 258 100000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_259 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (89285:ℤ) * (8*u (318+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (318-2)).map (score 259 318 89285)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_319 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (66666:ℤ) * (8*u (394+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (394-2)).map (score 319 394 66666)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_395 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (56179:ℤ) * (8*u (480+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (480-2)).map (score 395 480 56179)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_481 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (45045:ℤ) * (8*u (580+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (580-2)).map (score 481 580 45045)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_581 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (40000:ℤ) * (8*u (688+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (688-2)).map (score 581 688 40000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_689 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (34246:ℤ) * (8*u (830+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (830-2)).map (score 689 830 34246)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_831 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (28409:ℤ) * (8*u (994+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (994-2)).map (score 831 994 28409)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_995 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (24509:ℤ) * (8*u (1166+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1166-2)).map (score 995 1166 24509)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1167 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (21459:ℤ) * (8*u (1364+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1364-2)).map (score 1167 1364 21459)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1365 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (17793:ℤ) * (8*u (1622+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1622-2)).map (score 1365 1622 17793)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1623 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (15151:ℤ) * (8*u (1936+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1936-2)).map (score 1623 1936 15151)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_1937 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (13157:ℤ) * (8*u (2244+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2244-2)).map (score 1937 2244 13157)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_2245 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (11337:ℤ) * (8*u (2602+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2602-2)).map (score 2245 2602 11337)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma sample_2603 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (9823:ℤ) * (8*u (2999+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2999-2)).map (score 2603 2999 9823)).sum := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma sufficient {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^40) (hl : 143 ≤ y) (hu : y < 3000)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 201/200 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  by_cases cut : y < 689
  · by_cases cut : y < 259
    · by_cases cut : y < 185
      · by_cases cut : y < 155
        · exact windowOK 143 154 108000 (by decide) (by decide) (by decide)
              (by decide) sample_143 hm hm' (by omega) (by omega) b hb
        · exact windowOK 155 184 108000 (by decide) (by decide) (by decide)
              (by decide) sample_155 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 217
        · exact windowOK 185 216 108000 (by decide) (by decide) (by decide)
              (by decide) sample_185 hm hm' (by omega) (by omega) b hb
        · exact windowOK 217 258 100000 (by decide) (by decide) (by decide)
              (by decide) sample_217 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 395
      · by_cases cut : y < 319
        · exact windowOK 259 318 89285 (by decide) (by decide) (by decide)
              (by decide) sample_259 hm hm' (by omega) (by omega) b hb
        · exact windowOK 319 394 66666 (by decide) (by decide) (by decide)
              (by decide) sample_319 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 481
        · exact windowOK 395 480 56179 (by decide) (by decide) (by decide)
              (by decide) sample_395 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 581
          · exact windowOK 481 580 45045 (by decide) (by decide) (by decide)
                (by decide) sample_481 hm hm' (by omega) (by omega) b hb
          · exact windowOK 581 688 40000 (by decide) (by decide) (by decide)
                (by decide) sample_581 hm hm' (by omega) (by omega) b hb
  · by_cases cut : y < 1365
    · by_cases cut : y < 995
      · by_cases cut : y < 831
        · exact windowOK 689 830 34246 (by decide) (by decide) (by decide)
              (by decide) sample_689 hm hm' (by omega) (by omega) b hb
        · exact windowOK 831 994 28409 (by decide) (by decide) (by decide)
              (by decide) sample_831 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 1167
        · exact windowOK 995 1166 24509 (by decide) (by decide) (by decide)
              (by decide) sample_995 hm hm' (by omega) (by omega) b hb
        · exact windowOK 1167 1364 21459 (by decide) (by decide) (by decide)
              (by decide) sample_1167 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 1937
      · by_cases cut : y < 1623
        · exact windowOK 1365 1622 17793 (by decide) (by decide) (by decide)
              (by decide) sample_1365 hm hm' (by omega) (by omega) b hb
        · exact windowOK 1623 1936 15151 (by decide) (by decide) (by decide)
              (by decide) sample_1623 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 2245
        · exact windowOK 1937 2244 13157 (by decide) (by decide) (by decide)
              (by decide) sample_1937 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 2603
          · exact windowOK 2245 2602 11337 (by decide) (by decide) (by decide)
                (by decide) sample_2245 hm hm' (by omega) (by omega) b hb
          · exact windowOK 2603 2999 9823 (by decide) (by decide) (by decide)
                (by decide) sample_2603 hm hm' (by omega) (by omega) b hb

end Medium.GoldbachSingular.ExtendedRows
end

-- TinyCosts
section
namespace Medium.GoldbachSingular.Light
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def extras : Finset ℕ := {3,5,7,11,13}
def fee (p : ℕ) : ℕ :=
  if p ∈ extras then
    if p = 3 then 3213 else
    if p = 5 then 504 else
    if p = 7 then 176 else
    if p = 11 then 72 else
    if p = 13 then 15 else 0
  else 0

def ceiling (x : ℕ) : ℕ :=
  if x < 3 then 100000 else if x < 5 then 50000 else if x < 7 then 25000
  else if x < 11 then 8400 else if x < 20 then 2600 else 1000

def recCap (p q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 100000)
    (fun _ f t => (ceiling (t/q) + f (t/q) + (p-2)) / (p-1))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
lemma cap_high :
    ((List.range' 3 11).all
      (fun q => if q.Prime then @decide _ (Nat.decLe (recCap q q 14 3000) (150 + fee q))
        else true)) = true ∧
    recCap 14 16 14 3000 ≤ 150 ∧
    recCap 17 20 14 3000 ≤ 150 ∧
    recCap 21 24 14 3000 ≤ 150 ∧
    recCap 25 31 14 3000 ≤ 150 ∧
    recCap 32 150 14 3000 ≤ 150 ∧
    recCap 151 428 14 3000 ≤ 150 ∧
    recCap 429 1000 14 3000 ≤ 150 ∧
    recCap 1001 1336 14 3000 ≤ 150 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma high_cost {D p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (A C : ℕ → ℝ)
    (h0 : C 0 = 0)
    (h : ∀ y, C y = (A (y/p)+C (y/p))/((p:ℝ)-1))
    (hA : ∀ x : ℕ, x ≤ D → 100000*A x ≤ (ceiling x:ℝ))
    {y : ℕ} (hl : 3000 ≤ y) (hu : y ≤ D) :
    100000*C y ≤ ((150+fee p : ℕ):ℝ) := by
  let E := ceiling
  let B := recCap
  have he (t x : ℕ) (ht : t ≤ x) : E x ≤ E t := by
    unfold E ceiling
    split_ifs <;> omega
  have he' (x : ℕ) : E x ≤ 100000 := he 0 x (Nat.zero_le _)
  have hx (u : ℕ) (hu : u ≤ D) : u/p ≤ D :=
    le_trans (Nat.div_le_self u p) hu
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hbase (u : ℕ) (hup : u ≤ D) : 100000 * C u ≤ 100000 := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rcases eq_or_ne u 0 with rfl | hne
      · norm_num [h0]
      have hd := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (show 1 < p by omega)
      have hi := ih (u/p) hd (hd.le.trans hup)
      have ha : 100000 * A (u/p) ≤ 100000 := (hA _ (hx u hup)).trans
        (by exact_mod_cast he' (u/p))
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos]
      linarith
  have hout (r s : ℕ) (hr : 3 ≤ r) (hrp : r ≤ p) (hps : p ≤ s) (k t u : ℕ) (htu : t ≤ u) (hup : u ≤ D) :
      100000 * C u ≤ (Nat.cast (B r s k t) : ℝ) := by
    induction k generalizing t u with
    | zero => exact (hbase u hup).trans_eq (by simp [B, recCap])
    | succ k ih =>
      have hd : t/s ≤ u/p := (Nat.div_le_div_right htu).trans (Nat.div_le_div_left hps hp.pos)
      have hi := ih _ _ hd ((Nat.div_le_self _ _).trans hup)
      have ha : 100000 * A (u/p) ≤ (E (t/s):ℝ) :=
        (hA _ (hx u hup)).trans (Nat.cast_le.mpr (he _ _ hd))
      have hn : E (t/s) + B r s k (t/s) ≤ B r s (k+1) t * (p-1) := by
        refine le_trans ?_ (Nat.mul_le_mul_left (B r s (k+1) t) (Nat.sub_le_sub_right hrp 1))
        let a := E (t/s) + B r s k (t/s)
        change a ≤ (a+(r-2))/(r-1) * (r-1)
        have hm := Nat.mod_lt (a+(r-2)) (by omega : 0 < r-1)
        have hh := Nat.div_add_mod (a+(r-2)) (r-1)
        rw [Nat.mul_comm] at hh
        omega
      have hnr : (E (t/s):ℝ) + Nat.cast (B r s k (t/s)) ≤ (Nat.cast (B r s (k+1) t) : ℝ)*((p:ℝ)-1) := by
        have hm := (Nat.cast_le (α:=ℝ)).mpr hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hm
        exact hm
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos, mul_add]
      exact (add_le_add ha hi).trans hnr
  have check := cap_high
  by_cases hlim : p < 14
  · have hval := List.all_eq_true.mp check.1 p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
    rw [if_pos hp] at hval
    have hw : B p p 14 3000 ≤ 150+fee p := @of_decide_eq_true _ (Nat.decLe _ _) hval
    exact (hout p p hp3 le_rfl le_rfl 14 _ _ hl hu).trans (Nat.cast_le.mpr hw)
  have hJ : (150:ℝ) ≤ ((150+fee p : ℕ):ℝ) := by exact_mod_cast Nat.le_add_right 150 (fee p)
  apply le_trans _ hJ
  by_cases h16 : p ≤ 16
  · exact (hout 14 16 (by decide) (by omega) h16 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.1)
  by_cases h20 : p ≤ 20
  · exact (hout 17 20 (by decide) (by omega) h20 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.1)
  by_cases h24 : p ≤ 24
  · exact (hout 21 24 (by decide) (by omega) h24 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2.1)
  by_cases h31 : p ≤ 31
  · exact (hout 25 31 (by decide) (by omega) h31 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2.2.1)
  by_cases h150 : p ≤ 150
  · exact (hout 32 150 (by decide) (by omega) h150 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2.2.2.1)
  by_cases h428 : p ≤ 428
  · exact (hout 151 428 (by decide) (by omega) h428 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2.2.2.2.1)
  by_cases h1000 : p ≤ 1000
  · exact (hout 429 1000 (by decide) (by omega) h1000 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2.2.2.2.2.1)
  by_cases h1336 : p ≤ 1336
  · exact (hout 1001 1336 (by decide) (by omega) h1336 14 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2.2.2.2.2.2)
  have hbig : (1337:ℝ) ≤ p := by exact_mod_cast (show 1337 ≤ p by omega)
  have ha : 100000 * A (y/p) ≤ 100000 := (hA _ (hx y hu)).trans
    (by exact_mod_cast he' (y/p))
  have hi := hbase (y/p) ((Nat.div_le_self _ _).trans hu)
  rw [h y, ← mul_div_assoc, div_le_iff₀ hpos]
  linarith

set_option maxHeartbeats 1800000 in
lemma fees (P : Finset ℕ) : (∑ p ∈ P, Real.log p * (fee p:ℝ)) ≤ 5000 := by
  have hz : (∑ p ∈ P, Real.log p * (fee p : ℝ)) = ∑ p ∈ P ∩ extras, Real.log p * (fee p : ℝ) := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp h
    have h' : p ∉ extras := fun he => h (mem_inter.mpr ⟨hp,he⟩)
    simp [fee,h']
  rw [hz]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg (fee p)))).trans ?_
  have hb (n : ℕ) (x : ℝ) (hx : 0 < x) (h : x ≤ 2.7^n) : Real.log x ≤ n := by
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
      (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) n
    rw [← Real.exp_nat_mul,mul_one] at he
    exact (Real.log_le_iff_le_exp hx).mpr (h.trans he)
  norm_num [extras,fee]
  have h7 := hb 2 7 (by norm_num) (by norm_num)
  have h11 := hb 3 11 (by norm_num) (by norm_num)
  have h13 := hb 3 13 (by norm_num) (by norm_num)
  norm_num at h7 h11 h13
  linarith [Real.log_three_lt_d9,Real.log_five_lt_d9]
lemma main_prefix {D m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^17)
    (hl : 3000 ≤ y) (hu : y ≤ D)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hA : ∀ x : ℕ, x ≤ D →
      100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ))
    (hF : 61/50 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j)) :
    1.104 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p t : ℕ => -(∑ j ∈ (Ioc 0 t).filter (fun j => p ∣ j), b j)
  let P := m.primeFactors.erase 2
  let e := fee
  have hcost : 100000 * (∑ p ∈ P, Real.log p * C p y) ≤
      (∑ p ∈ P, Real.log p)*150 + ∑ p ∈ P, Real.log p * (e p:ℝ) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hstep := cost_step p hpr h3 b hb (fun t => ∑ j ∈ Ioc 0 t, b j) (C p)
      (fun _ => rfl) (fun _ => rfl)
    have h : 100000 * C p y ≤ ((150+e p : ℕ):ℝ) :=
      high_cost hpr h3 _ _ (by simp [C]) hstep hA hl hu
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)
  have hs : (∑ p ∈ P, Real.log p) ≤ 40 := by
    apply (mass hm).trans
    have h := log_up (k:=17) hm (by omega)
    norm_num at h
    linarith
  have he : (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ 5000 := fees P
  change 1.104 ≤ _ - ∑ p ∈ P, Real.log p * C p y
  linarith only [hF,hcost,hs,he]

lemma sub20 (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (x : ℕ) (hx : x < 20) :
    100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ) := by
  have h : ∀ t : Fin 20, 100000 * (∑ j ∈ Ioc 0 t.val,
      if j.Coprime 2 then (μ j : ℚ)/j.totient else 0) ≤ (ceiling t.val : ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr (h ⟨x,hx⟩)
  simp only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q:ℝ)), Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_zero, Rat.cast_ofNat] at hc
  simpa only [hb] using hc

def OddRows : Prop :=
  (∀ x : ℕ, 20 ≤ x → x < 1048576 →
    ∑ j ∈ (Ioc 0 x).filter (fun j => j.Coprime 2), (μ j : ℝ)/j.totient ≤ 1/100) ∧
  (∀ y : ℕ, 3000 ≤ y → y < 1048576 →
    61/50 ≤ -(∑ j ∈ (Ioc 0 y).filter (fun j => j.Coprime 2),
      (μ j : ℝ)/j.totient * Real.log j))

theorem finite_band (r : OddRows) (m D : ℕ) (hm : 0 < m) (hd : 103 ≤ D)
    (hu : D < 1048576) (hsize : (2*m)^3 < (D+1)^8) :
    1.104 ≤ -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) := by
  have hlim : 2*m < 10^17 := by
    by_contra! hc
    have hi := Nat.pow_le_pow_left hc 3
    have hl := Nat.pow_le_pow_left (show D+1 ≤ 1048576 by omega) 8
    omega
  let b : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime 2 then (μ j : ℝ)/j.totient else 0, by simp⟩
  let f : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0,by simp⟩
  have hb (j : ℕ) : b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0 := rfl
  have hf (j : ℕ) : f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0 := rfl
  obtain ⟨c,hc,hc0,hid⟩ := CoreEuler.remove_factors 2 (2*m) (dvd_mul_right _ _) b f hb hf
  have mass20 : ∀ x : ℕ, x ≤ D → 100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ) := by
    intro x hx
    by_cases hlow : x < 20
    · exact sub20 b hb x hlow
    have he : ceiling x = 1000 := by unfold ceiling; split_ifs <;> omega
    rw [he,Nat.cast_ofNat]
    have hp := r.1 x (by omega) (by omega)
    rw [sum_filter] at hp
    change (∑ j ∈ Ioc 0 x, b j) ≤ 1/100 at hp
    linarith only [hp]
  have he : -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) =
      -(∑ d ∈ Ioc 0 D, f d * Real.log d) := by
    rw [sum_filter,show Icc 1 D = Ioc 0 D by ext; simp; omega]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [hf]
    split <;> ring
  rw [he]
  refine transfer m D hm (by omega) b f c hb hf hc hc0 hid _ ?_
  intro y hy hdy
  by_cases he : 3000 ≤ y
  · apply le_trans (show (if y = D then (1.104:ℝ) else 0) ≤ 1.104 by split <;> norm_num)
    apply main_prefix hm hlim he hdy b hb mass20
    simpa only [hb,sum_filter,ite_mul,zero_mul] using (r.2 y he (by omega))
  by_cases heq : y = D
  · subst y
    rw [if_pos rfl]
    exact (PreciseRows.sufficient hm (by omega) hd (by omega) b hb).1 hsize
  rw [if_neg heq]
  by_cases h142 : y ≤ 142
  · exact initial_nonneg hm hy h142 b hb
  exact (PreciseRows.sufficient hm (by omega) (by omega) (by omega) b hb).2 (by omega)
end Medium.GoldbachSingular.Light
end

-- ExactCharges
section
namespace Medium.GoldbachSingular.Exact
open MainWeight Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def refund (p : ℕ) : ℝ := if p ≤ 200 then 0.15 / ((p:ℝ)-1) else 0

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
lemma cap_top :
    ((List.range' 4 197).all
      (fun q => if q.Prime then @decide _ (Nat.decLe (recCap q q 14 1048576 * (q-1)) 2676)
        else true)) = true ∧
    recCap 201 20000 14 1048576 ≤ 13 ∧
    recCap 3 3 14 1048576 * (3-1) ≤ 4200 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma charge {D p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (A C : ℕ → ℝ)
    (h0 : C 0 = 0)
    (h : ∀ y, C y = (A (y/p)+C (y/p))/((p:ℝ)-1))
    (hA : ∀ x : ℕ, x ≤ D → 100000*A x ≤ (ceiling x:ℝ))
    {y : ℕ} (hl : 1048576 ≤ y) (hu : y ≤ D) :
    Real.log p*C y ≤ Real.log p*0.00013 + refund p := by
  let E := ceiling
  let B := recCap
  have he (t x : ℕ) (ht : t ≤ x) : E x ≤ E t := by
    unfold E ceiling
    split_ifs <;> omega
  have he' (x : ℕ) : E x ≤ 100000 := he 0 x (Nat.zero_le _)
  have hx (u : ℕ) (hu : u ≤ D) : u/p ≤ D :=
    le_trans (Nat.div_le_self u p) hu
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hbase (u : ℕ) (hup : u ≤ D) : 100000 * C u ≤ 100000 := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rcases eq_or_ne u 0 with rfl | hne
      · norm_num [h0]
      have hd := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (show 1 < p by omega)
      have hi := ih (u/p) hd (hd.le.trans hup)
      have ha : 100000 * A (u/p) ≤ 100000 := (hA _ (hx u hup)).trans
        (by exact_mod_cast he' (u/p))
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos]
      linarith
  have hout (r s : ℕ) (hr : 3 ≤ r) (hrp : r ≤ p) (hps : p ≤ s) (k t u : ℕ) (htu : t ≤ u) (hup : u ≤ D) :
      100000 * C u ≤ (Nat.cast (B r s k t) : ℝ) := by
    induction k generalizing t u with
    | zero => exact (hbase u hup).trans_eq (by simp [B, recCap])
    | succ k ih =>
      have hd : t/s ≤ u/p := (Nat.div_le_div_right htu).trans (Nat.div_le_div_left hps hp.pos)
      have hi := ih _ _ hd ((Nat.div_le_self _ _).trans hup)
      have ha : 100000 * A (u/p) ≤ (E (t/s):ℝ) :=
        (hA _ (hx u hup)).trans (Nat.cast_le.mpr (he _ _ hd))
      have hn : E (t/s) + B r s k (t/s) ≤ B r s (k+1) t * (p-1) := by
        refine le_trans ?_ (Nat.mul_le_mul_left (B r s (k+1) t) (Nat.sub_le_sub_right hrp 1))
        let a := E (t/s) + B r s k (t/s)
        change a ≤ (a+(r-2))/(r-1) * (r-1)
        have hm := Nat.mod_lt (a+(r-2)) (by omega : 0 < r-1)
        have hh := Nat.div_add_mod (a+(r-2)) (r-1)
        rw [Nat.mul_comm] at hh
        omega
      have hnr : (E (t/s):ℝ) + Nat.cast (B r s k (t/s)) ≤ (Nat.cast (B r s (k+1) t) : ℝ)*((p:ℝ)-1) := by
        have hm := (Nat.cast_le (α:=ℝ)).mpr hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hm
        exact hm
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos, mul_add]
      exact (add_le_add ha hi).trans hnr
  have check := cap_top
  have logn : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  by_cases hlim : p ≤ 200
  · rw [refund,if_pos hlim]
    apply le_add_of_nonneg_of_le (mul_nonneg logn (by norm_num))
    rw [le_div_iff₀ hpos,mul_assoc]
    have cost : 100000 * (C y*((p:ℝ)-1)) ≤ (↑(B p p 14 1048576*(p-1)) : ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hout p p hp3 le_rfl le_rfl 14 _ _ hl hu) hpos.le
    by_cases low : p = 3
    · have bound : B p p 14 1048576*(p-1) ≤ 4200 := by rw [low]; exact check.2.2
      have num : 100000 * (C y*((p:ℝ)-1)) ≤ 4200 := cost.trans (by exact_mod_cast bound)
      have logp : Real.log p ≤ 2 := by rw [low,Nat.cast_ofNat]; linarith [Real.log_three_lt_d9]
      linarith only [logp,mul_le_mul_of_nonneg_left num logn]
    have hval := List.all_eq_true.mp check.1 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    rw [if_pos hp] at hval
    have bound : B p p 14 1048576*(p-1) ≤ 2676 := @of_decide_eq_true _ (Nat.decLe _ _) hval
    have num : 100000 * (C y*((p:ℝ)-1)) ≤ 2676 := cost.trans (by exact_mod_cast bound)
    have logp : Real.log p ≤ 5.55 := by
      have lm := Real.log_le_log (by positivity : 0 < (p:ℝ))
        (show (p:ℝ) ≤ 2^8 by exact_mod_cast (show p ≤ 2^8 by omega))
      rw [Real.log_pow,Nat.cast_ofNat] at lm
      linarith only [lm,Real.log_two_lt_d9]
    linarith only [logp,mul_le_mul_of_nonneg_left num logn]
  rw [refund,if_neg hlim,add_zero]
  apply mul_le_mul_of_nonneg_left _ logn
  by_cases h20 : p ≤ 20000
  · have hcap : 100000*C y ≤ 13 :=
      (hout 201 20000 (by decide) (by omega) h20 14 _ _ hl hu).trans (by exact_mod_cast check.2.1)
    linarith only [hcap]
  have hbig : (20001:ℝ) ≤ p := by exact_mod_cast (show 20001 ≤ p by omega)
  have ha : 100000 * A (y/p) ≤ 100000 := (hA _ (hx y hu)).trans
    (by exact_mod_cast he' (y/p))
  have hi := hbase (y/p) ((Nat.div_le_self _ _).trans hu)
  rw [h y, div_le_iff₀ hpos]
  linarith only [hbig,ha,hi]

lemma lower_b {D m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^40)
    (hl : 3000 ≤ y) (hu : y ≤ D)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hA : ∀ x : ℕ, x ≤ D →
      1000 * (∑ j ∈ Ioc 0 x, b j) ≤
        ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ))
    (hF : 0.435 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j)) :
    0.15 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p t : ℕ => -(∑ j ∈ (Ioc 0 t).filter (fun j => p ∣ j), b j)
  let P := m.primeFactors.erase 2
  let e := fun p : ℕ => if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ)
  have hcost : 1000 * (∑ p ∈ P, Real.log p * C p y) ≤
      (∑ p ∈ P, Real.log p)*2 + ∑ p ∈ P, Real.log p * (e p:ℝ) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hstep := cost_step p hpr h3 b hb (fun t => ∑ j ∈ Ioc 0 t, b j) (C p)
      (fun _ => rfl) (fun _ => rfl)
    have h : 1000 * C p y ≤ ((2+e p : ℕ):ℝ) :=
      cost_bound hpr h3 _ _ (by simp [C]) hstep hA hl hu
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)
  have hs : (∑ p ∈ P, Real.log p) ≤ 93 := by
    apply (mass hm).trans
    have h := log_up (k:=40) hm (by omega)
    norm_num at h
    linarith
  have he : (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ 96 := log_excess P
  change 0.15 ≤ _ - ∑ p ∈ P, Real.log p * C p y
  linarith only [hF,hcost,hs,he]
end Medium.GoldbachSingular.Exact
end

-- ExactLift
section
namespace Medium.GoldbachSingular.Exact
open MainWeight Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def net (m y : ℕ) (b : ArithmeticFunction ℝ) :=
  -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
    ∑ p ∈ m.primeFactors.erase 2,
      Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))

lemma primary {D m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^40)
    (hl : 1048576 ≤ y) (hu : y ≤ D)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hA : ∀ x : ℕ, x ≤ D →
      100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ))
    (hF : 1.119 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j)) :
    1.104 - ∑ p ∈ m.primeFactors.erase 2, refund p ≤ net m y b := by
  let C := fun p t : ℕ => -(∑ j ∈ (Ioc 0 t).filter (fun j => p ∣ j), b j)
  let P := m.primeFactors.erase 2
  have hcost : (∑ p ∈ P, Real.log p * C p y) ≤
      (∑ p ∈ P, Real.log p)*0.00013 + ∑ p ∈ P, refund p := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hstep := cost_step p hpr h3 b hb (fun t => ∑ j ∈ Ioc 0 t, b j) (C p)
      (fun _ => rfl) (fun _ => rfl)
    exact charge hpr h3 _ _ (by simp [C]) hstep hA hl hu
  have hs : (∑ p ∈ P, Real.log p) ≤ 93 := by
    apply (mass hm).trans
    have h := log_up (k:=40) hm (by omega)
    norm_num at h
    linarith
  change 1.104 - ∑ p ∈ P, refund p ≤ _ - ∑ p ∈ P, Real.log p * C p y
  linarith only [hF,hcost,hs]

set_option maxHeartbeats 1100000 in
lemma reinstate (m D : ℕ) (hm : 0 < m) (hD : 1048576 ≤ D)
    (b f c : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hf : ∀ j, f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0)
    (hc : ∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
      if p ∣ 2*m ∧ ¬p ∣ 2 then 1/((p:ℝ)-1) else 0)).prod)
    (hc0 : ∀ r, 0 ≤ c r) (hid : c*b = f)
    (hmain : 1.104 - ∑ p ∈ m.primeFactors.erase 2, refund p ≤ net m D b)
    (hall : ∀ y, 1 ≤ y → y ≤ D → (if 3000 ≤ y then (0.15:ℝ) else 0) ≤ net m y b) :
    1.104 ≤ -(∑ j ∈ Ioc 0 D, f j * Real.log j) := by
  let P := m.primeFactors.erase 2
  let T := fun y : ℕ => -(∑ j ∈ Ioc 0 y, b j * ∑ p ∈ j.primeFactors \ P, Real.log p)
  have hp : ∀ p ∈ P, p.Prime := fun _ hh => Nat.prime_of_mem_primeFactors (mem_erase.mp hh).2
  have hT (y : ℕ) : T y = net m y b := cost_identity P hp y b hb
  let Q := P.filter (fun p => p ≤ 200)
  have hm1 : 1.104 ≤ T D + ∑ p ∈ Q, 0.15 / ((p:ℝ)-1) := by
    rw [hT, show Q = P.filter (fun p => p ≤ 200) by rfl, sum_filter,← sub_le_iff_le_add]
    exact hmain
  have inc : Q ⊆ (Ioc 0 D).erase 1 := by
    intro p hp'
    obtain ⟨hpP,hu⟩ := mem_filter.mp hp'
    have := (hp p hpP).two_le
    exact mem_erase.mpr ⟨by omega,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have plus : (∑ p ∈ Q, 0.15 / ((p:ℝ)-1)) ≤ ∑ p ∈ Q, c p * T (D/p) := by
    refine sum_le_sum fun p hq => ?_
    obtain ⟨hpP,hu⟩ := mem_filter.mp hq
    have hpr := hp p hpP
    have hdiv : 3000 ≤ D/p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by omega)
    have pos := hall (D/p) (by omega) (Nat.div_le_self _ _)
    rw [if_pos hdiv, ← hT] at pos
    have cval : c p = 1/((p:ℝ)-1) := by
      have hu1 : p ∣ 2*m := dvd_mul_of_dvd_right
        (Nat.dvd_of_mem_primeFactors (mem_erase.mp hpP).2) 2
      have hu2 : ¬ p ∣ 2 := by
        intro hh
        have := Nat.le_of_dvd (by decide : 0 < 2) hh
        have := (mem_erase.mp hpP).1
        have := hpr.two_le
        omega
      have hc' := hc (p^1) (pow_ne_zero 1 hpr.ne_zero)
      rw [hpr.primeFactorsList_pow] at hc'
      simpa [hu1,hu2] using hc'
    have pos' := mul_le_mul_of_nonneg_left pos (hc0 p)
    rw [show (0.15:ℝ)/((p:ℝ)-1) = c p * 0.15 by rw [cval];ring]
    exact pos'
  have rest : (∑ p ∈ Q, c p * T (D/p)) ≤ ∑ r ∈ (Ioc 0 D).erase 1, c r * T (D/r) := by
    apply sum_le_sum_of_subset_of_nonneg inc
    intro r hr _
    obtain ⟨lr,ur⟩ := mem_Ioc.mp (mem_erase.mp hr).2
    apply mul_nonneg (hc0 r)
    rw [hT]
    refine le_trans ?_ (hall (D/r) (Nat.div_pos ur lr) (Nat.div_le_self D r))
    split <;> norm_num
  rw [masked_log m D f hf, ← hid, erase_support P c b (fun _ hr hn => support hm c hc hr hn),
    ← sum_neg_distrib]
  simp_rw [← mul_neg]
  change 1.104 ≤ ∑ r ∈ Ioc 0 D, c r * T (D/r)
  have c1 : c 1 = 1 := by simp [hc]
  rw [← add_sum_erase _ _ (mem_Ioc.mpr ⟨Nat.one_pos,by omega⟩),c1,one_mul,Nat.div_one]
  exact hm1.trans (add_le_add le_rfl (plus.trans rest))

set_option maxHeartbeats 1000000 in
theorem extended (s : Small) (r : OddRows) (m D : ℕ) (hm : 0 < m) (hd : 1048576 ≤ D)
    (hu : D < 1000000000000000) (hsize : (2*m)^3 < (D+1)^8) (u : Limit D) :
    1.104 ≤ -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) := by
  have hlim : 2*m < 10^40 := by
    by_contra! hc
    have hi := Nat.pow_le_pow_left hc 3
    have hl := Nat.pow_le_pow_left (show D+1 ≤ 1000000000000000 by omega) 8
    omega
  let b : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime 2 then (μ j : ℝ)/j.totient else 0, by simp⟩
  let f : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0,by simp⟩
  have hb (j : ℕ) : b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0 := rfl
  have hf (j : ℕ) : f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0 := rfl
  obtain ⟨c,hc,hc0,hid⟩ := CoreEuler.remove_factors 2 (2*m) (dvd_mul_right _ _) b f hb hf
  have mass20 : ∀ x : ℕ, x ≤ D → 100000 * (∑ j ∈ Ioc 0 x, b j) ≤ (ceiling x:ℝ) := by
    intro x hx
    by_cases hlow : x < 20
    · exact sub20 b hb x hlow
    have he : ceiling x = 2000 := by unfold ceiling; split_ifs <;> omega
    rw [he,Nat.cast_ofNat]
    by_cases hm1 : x < 250000
    · have hp := r.1 x (by omega) hm1
      rw [sum_filter] at hp
      change (∑ j ∈ Ioc 0 x, b j) ≤ 1/50 at hp
      linarith only [hp]
    · linarith only [Mo_odd s u (by omega : 250000 ≤ x) hx b hb]
  have he : -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime (2*m)),
      (μ d : ℝ) * Real.log d / (d.totient:ℝ)) =
      -(∑ d ∈ Ioc 0 D, f d * Real.log d) := by
    rw [sum_filter,show Icc 1 D = Ioc 0 D by ext; simp; omega]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [hf]
    split <;> ring
  rw [he]
  apply reinstate m D hm hd b f c hb hf hc hc0 hid
  · exact primary hm hlim hd le_rfl b hb mass20
      ((MainWeight.Sharp.sharp_main hd).trans (MainWeight.Sharp.Vo_special s u hd le_rfl b hb))
  intro y hy hdy
  unfold net
  split_ifs with h3000
  · apply lower_b hm hlim h3000 hdy b hb
    · intro x hx
      by_cases h11 : x < 11
      · exact little_prefix b hb x h11
      rw [if_neg (by omega : ¬ x < 3), if_neg (by omega : ¬ x < 5),
        if_neg (by omega : ¬ x < 7), if_neg h11,Nat.cast_ofNat]
      have cap : ceiling x ≤ 2600 := by unfold ceiling; split_ifs <;> omega
      have hR : (ceiling x:ℝ) ≤ 2600 := by exact_mod_cast cap
      linarith only [mass20 x hx,hR]
    · by_cases h1 : y < 10000
      · have h := r.2 y h3000 h1
        refine le_trans (by norm_num : (0.435:ℝ) ≤ 61/50) ?_
        simpa only [hb,sum_filter,ite_mul,zero_mul] using h
      exact (MainWeight.Sharp.sharp_low (le_of_not_gt h1)).trans (Vo_odd s u h3000 hdy b hb)
  · by_cases h142 : y ≤ 142
    · exact initial_nonneg hm hy h142 b hb
    exact (ExtendedRows.sufficient hm hlim (by omega) (by omega) b hb).2 (by omega)
end Medium.GoldbachSingular.Exact
end

-- StrongTotals
section
namespace CertifiedTotals
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def f0 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 1013) 1 then (bif Nat.beq (Nat.gcd n 1019) 1 then 1021 else 1019) else 1013)
def f1 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 991) 1 then (bif Nat.beq (Nat.gcd n 997) 1 then 1009 else 997) else 991)
def f2 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 996919243) 1 then (f0 n) else (f1 n))
def f3 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 971) 1 then (bif Nat.beq (Nat.gcd n 977) 1 then 983 else 977) else 971)
def f4 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 921551) 1 then (f3 n) else (bif Nat.beq (Nat.gcd n 953) 1 then 967 else 953))
def f5 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 859382857134211) 1 then (f2 n) else (f4 n))
def f6 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 937) 1 then (bif Nat.beq (Nat.gcd n 941) 1 then 947 else 941) else 937)
def f7 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 911) 1 then (bif Nat.beq (Nat.gcd n 919) 1 then 929 else 919) else 911)
def f8 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 777767161) 1 then (f6 n) else (f7 n))
def f9 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 883) 1 then (bif Nat.beq (Nat.gcd n 887) 1 then 907 else 887) else 883)
def f10 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 772637) 1 then (f9 n) else (bif Nat.beq (Nat.gcd n 877) 1 then 881 else 877))
def f11 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 548866990065739) 1 then (f8 n) else (f10 n))
def f12 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 356447774829108054946076881897021) 1 then (f5 n) else (f11 n))
def f13 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 857) 1 then (bif Nat.beq (Nat.gcd n 859) 1 then 863 else 859) else 857)
def f14 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 829) 1 then (bif Nat.beq (Nat.gcd n 839) 1 then 853 else 839) else 829)
def f15 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 593287943) 1 then (f13 n) else (f14 n))
def f16 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 821) 1 then (bif Nat.beq (Nat.gcd n 823) 1 then 827 else 823) else 821)
def f17 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 656099) 1 then (f16 n) else (bif Nat.beq (Nat.gcd n 809) 1 then 811 else 809))
def f18 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 366621455890259) 1 then (f15 n) else (f17 n))
def f19 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 773) 1 then (bif Nat.beq (Nat.gcd n 787) 1 then 797 else 787) else 773)
def f20 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 585209) 1 then (f19 n) else (bif Nat.beq (Nat.gcd n 761) 1 then 769 else 761))
def f21 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 743) 1 then (bif Nat.beq (Nat.gcd n 751) 1 then 757 else 751) else 743)
def f22 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 541687) 1 then (f21 n) else (bif Nat.beq (Nat.gcd n 733) 1 then 739 else 733))
def f23 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 228808968522587) 1 then (f20 n) else (f22 n))
def f24 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 64922702184452111207538880201) 1 then (f18 n) else (f23 n))
def f25 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 8971493963886917634046298139508007571653956528949696185948153) 1 then (f12 n) else (f24 n))
def f26 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 709) 1 then (bif Nat.beq (Nat.gcd n 719) 1 then 727 else 719) else 709)
def f27 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 683) 1 then (bif Nat.beq (Nat.gcd n 691) 1 then 701 else 691) else 683)
def f28 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 330839053) 1 then (f26 n) else (f27 n))
def f29 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 661) 1 then (bif Nat.beq (Nat.gcd n 673) 1 then 677 else 673) else 661)
def f30 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 430327) 1 then (f29 n) else (bif Nat.beq (Nat.gcd n 653) 1 then 659 else 653))
def f31 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 129599637942287) 1 then (f28 n) else (f30 n))
def f32 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 641) 1 then (bif Nat.beq (Nat.gcd n 643) 1 then 647 else 643) else 641)
def f33 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 617) 1 then (bif Nat.beq (Nat.gcd n 619) 1 then 631 else 619) else 617)
def f34 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 240993413) 1 then (f32 n) else (f33 n))
def f35 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 601) 1 then (bif Nat.beq (Nat.gcd n 607) 1 then 613 else 607) else 601)
def f36 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 355207) 1 then (f35 n) else (bif Nat.beq (Nat.gcd n 593) 1 then 599 else 593))
def f37 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 79433766030037) 1 then (f34 n) else (f36 n))
def f38 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 5104857327435744863699172424541) 1 then (f31 n) else (f37 n))
def f39 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 571) 1 then (bif Nat.beq (Nat.gcd n 577) 1 then 587 else 577) else 571)
def f40 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 557) 1 then (bif Nat.beq (Nat.gcd n 563) 1 then 569 else 563) else 557)
def f41 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 178433279) 1 then (f39 n) else (f40 n))
def f42 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 523) 1 then (bif Nat.beq (Nat.gcd n 541) 1 then 547 else 541) else 523)
def f43 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 265189) 1 then (f42 n) else (bif Nat.beq (Nat.gcd n 509) 1 then 521 else 509))
def f44 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 41043254061169) 1 then (f41 n) else (f43 n))
def f45 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 491) 1 then (bif Nat.beq (Nat.gcd n 499) 1 then 503 else 499) else 491)
def f46 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 233273) 1 then (f45 n) else (bif Nat.beq (Nat.gcd n 479) 1 then 487 else 479))
def f47 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 461) 1 then (bif Nat.beq (Nat.gcd n 463) 1 then 467 else 463) else 461)
def f48 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 205193) 1 then (f47 n) else (bif Nat.beq (Nat.gcd n 449) 1 then 457 else 449))
def f49 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 20453203436033) 1 then (f46 n) else (f48 n))
def f50 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 587997981853281205096757743) 1 then (f44 n) else (f49 n))
def f51 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 832805338574149148129491655422221426798982468726332517897) 1 then (f38 n) else (f50 n))
def f52 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 67554954057001250591945080378291467170179019772280747747245497014128664372594414443985563559843654700153742086936534099) 1 then (f25 n) else (f51 n))
def f53 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 433) 1 then (bif Nat.beq (Nat.gcd n 439) 1 then 443 else 439) else 433)
def f54 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 419) 1 then (bif Nat.beq (Nat.gcd n 421) 1 then 431 else 421) else 419)
def f55 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 76027969) 1 then (f53 n) else (f54 n))
def f56 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 397) 1 then (bif Nat.beq (Nat.gcd n 401) 1 then 409 else 401) else 397)
def f57 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 148987) 1 then (f56 n) else (bif Nat.beq (Nat.gcd n 383) 1 then 389 else 383))
def f58 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 9700777926551) 1 then (f55 n) else (f57 n))
def f59 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 367) 1 then (bif Nat.beq (Nat.gcd n 373) 1 then 379 else 373) else 367)
def f60 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 349) 1 then (bif Nat.beq (Nat.gcd n 353) 1 then 359 else 353) else 349)
def f61 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 44227723) 1 then (f59 n) else (f60 n))
def f62 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 331) 1 then (bif Nat.beq (Nat.gcd n 337) 1 then 347 else 337) else 331)
def f63 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 99221) 1 then (f62 n) else (bif Nat.beq (Nat.gcd n 313) 1 then 317 else 313))
def f64 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 3840528295789) 1 then (f61 n) else (f63 n))
def f65 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 8812510676534505336762176983) 1 then (f58 n) else (f64 n))
def f66 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 293) 1 then (bif Nat.beq (Nat.gcd n 307) 1 then 311 else 307) else 293)
def f67 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 277) 1 then (bif Nat.beq (Nat.gcd n 281) 1 then 283 else 281) else 277)
def f68 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 22027871) 1 then (f66 n) else (f67 n))
def f69 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 263) 1 then (bif Nat.beq (Nat.gcd n 269) 1 then 271 else 269) else 263)
def f70 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 64507) 1 then (f69 n) else (bif Nat.beq (Nat.gcd n 251) 1 then 257 else 251))
def f71 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 1236756393559) 1 then (f68 n) else (f70 n))
def f72 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 233) 1 then (bif Nat.beq (Nat.gcd n 239) 1 then 241 else 239) else 233)
def f73 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 51983) 1 then (f72 n) else (bif Nat.beq (Nat.gcd n 227) 1 then 229 else 227))
def f74 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 199) 1 then (bif Nat.beq (Nat.gcd n 211) 1 then 223 else 211) else 199)
def f75 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 38021) 1 then (f74 n) else (bif Nat.beq (Nat.gcd n 193) 1 then 197 else 193))
def f76 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 356011420487) 1 then (f73 n) else (f75 n))
def f77 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 248368282436305732453807) 1 then (f71 n) else (f76 n))
def f78 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 189286311082174043599632845507861432743917066611903) 1 then (f65 n) else (f77 n))
def f79 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 179) 1 then (bif Nat.beq (Nat.gcd n 181) 1 then 191 else 181) else 179)
def f80 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 163) 1 then (bif Nat.beq (Nat.gcd n 167) 1 then 173 else 167) else 163)
def f81 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 4709233) 1 then (f79 n) else (f80 n))
def f82 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 149) 1 then (bif Nat.beq (Nat.gcd n 151) 1 then 157 else 151) else 149)
def f83 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 19043) 1 then (f82 n) else (bif Nat.beq (Nat.gcd n 137) 1 then 139 else 137))
def f84 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 67266407749) 1 then (f81 n) else (f83 n))
def f85 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 113) 1 then (bif Nat.beq (Nat.gcd n 127) 1 then 131 else 127) else 113)
def f86 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 103) 1 then (bif Nat.beq (Nat.gcd n 107) 1 then 109 else 107) else 103)
def f87 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 1201289) 1 then (f85 n) else (f86 n))
def f88 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 89) 1 then (bif Nat.beq (Nat.gcd n 97) 1 then 101 else 97) else 89)
def f89 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 6557) 1 then (f88 n) else (bif Nat.beq (Nat.gcd n 79) 1 then 83 else 79))
def f90 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 5717264681) 1 then (f87 n) else (f89 n))
def f91 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 12911873388526504817629) 1 then (f84 n) else (f90 n))
def f92 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 67) 1 then (bif Nat.beq (Nat.gcd n 71) 1 then 73 else 71) else 67)
def f93 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 53) 1 then (bif Nat.beq (Nat.gcd n 59) 1 then 61 else 59) else 53)
def f94 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 190747) 1 then (f92 n) else (f93 n))
def f95 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 41) 1 then (bif Nat.beq (Nat.gcd n 43) 1 then 47 else 43) else 41)
def f96 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 1147) 1 then (f95 n) else (bif Nat.beq (Nat.gcd n 31) 1 then 37 else 31))
def f97 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 95041567) 1 then (f94 n) else (f96 n))
def f98 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 19) 1 then (bif Nat.beq (Nat.gcd n 23) 1 then 29 else 23) else 19)
def f99 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 221) 1 then (f98 n) else (bif Nat.beq (Nat.gcd n 13) 1 then 17 else 13))
def f100 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 5) 1 then (bif Nat.beq (Nat.gcd n 7) 1 then 11 else 7) else 5)
def f101 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 6) 1 then (f100 n) else (bif Nat.beq (Nat.gcd n 2) 1 then 3 else 2))
def f102 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 2310) 1 then (f99 n) else (f101 n))
def f103 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 6469693230) 1 then (f97 n) else (f102 n))
def f104 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 40729680599249024150621323470) 1 then (f91 n) else (f103 n))
def f105 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 1030893141925860008499560888835674370998623848299590975192766715520279329390) 1 then (f78 n) else (f104 n))
def f106 (n : Nat) : Nat := (bif Nat.beq (Nat.gcd n 106799349783510324633088196370154963001649294985563231205816767298822135097700082617263814630462281610668318462376243299771362029792038518622755267843677086440779983634954128409675690) 1 then (f52 n) else (f105 n))
def mf (n : Nat) : Nat := bif Nat.beq (Nat.gcd n 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530) 1 then n else (f106 n)

def checkPrime (n : ℕ) : Bool :=
  bif Nat.ble n 32 then decide n.Prime
  else bif Nat.ble n 1024 then Nat.beq (Nat.gcd n (Nat.factorial 32)) 1
  else Nat.beq (Nat.gcd n 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530) 1

lemma test_sound {n k : ℕ} (h : k < n) (u : n ≤ k^2)
    (e : Nat.beq (Nat.gcd n (Nat.factorial k)) 1 = true) : n.Prime := by
  have hk : 1 ≤ k := by
    by_contra! hx
    have : k = 0 := by omega
    subst k
    simp at u
    omega
  have hc : n.Coprime k.factorial := Nat.eq_of_beq_eq_true e
  have ht := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
  by_contra hf
  have hl := Nat.minFac_sq_le_self (show 0 < n by omega) hf
  nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma covers : ∀ q : Fin 1025, (q : ℕ).Prime → (q:ℕ) ∣ 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530 := by
  intro q hp
  have hdiv : Nat.factorial 1024 ∣ (20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530 : ℕ)^1024 := by
    decide +kernel
  exact hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos (by omega : q.val ≤ 1024)).trans hdiv)

lemma checkPrime_ok {n : ℕ} (u : n ≤ 1048576) (e : checkPrime n = true) : n.Prime := by
  unfold checkPrime at e
  by_cases hl : n ≤ 32
  · simp [Nat.ble_eq, hl] at e
    exact e
  by_cases hm : n ≤ 1024
  · apply test_sound (k := 32) (by omega) (by omega)
    simpa [Nat.ble_eq, hl, hm] using e
  · have hc : Nat.gcd n 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530 = 1 :=
      by simpa [hl, hm] using e
    by_contra hf
    have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hf
    have hq : n.minFac < 1025 := by nlinarith
    have hpr := Nat.minFac_prime (by omega : n ≠ 1)
    have dv := Nat.dvd_gcd (Nat.minFac_dvd n) (covers ⟨n.minFac,hq⟩ hpr)
    rw [hc] at dv
    exact hpr.not_dvd_one dv

def tab (n : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686667790100524637178534164048044 n) 2) 1

def smallPrime (n : ℕ) : Bool :=
  bif Nat.ble n 1024 then tab n else Nat.beq (Nat.gcd n 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530) 1

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
lemma tab_ok :
    (List.range' 0 1025).all (fun i => !tab i || checkPrime i) = true := by
  decide +kernel

lemma smallPrime_ok {n : ℕ} (u : n ≤ 1048576) (e : smallPrime n = true) : n.Prime := by
  apply checkPrime_ok u
  by_cases hm : n ≤ 1024
  · have he : tab n = true := by simpa [smallPrime, Nat.ble_eq, hm] using e
    have h := List.all_eq_true.mp tab_ok n (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    simpa [he] using h
  · simpa [smallPrime,checkPrime,Nat.ble_eq,hm,show ¬ n ≤ 32 by omega] using e

def signedPhi : ℕ → ℕ → ℤ := Nat.rec (motive := fun _ => ℕ → ℤ)
  (fun n => μ n * n.totient)
  (fun _ f n =>
    bif Nat.beq n 1 then 1 else
    bif smallPrime n then Int.sub 1 (Int.ofNat n) else
    let p := mf n
    bif (smallPrime p && Nat.beq (Nat.mod n p) 0 && Nat.ble p n) then
      let m := Nat.div n p
      bif Nat.beq (Nat.mod m p) 0 then 0 else Int.mul (Int.sub 1 (Int.ofNat p)) (f m)
    else μ n * n.totient)

lemma signedPhi_ok (k n : ℕ) (u : n ≤ 1048576) :
    signedPhi k n = μ n * n.totient := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change (bif Nat.beq n 1 then 1 else
      bif smallPrime n then Int.sub 1 (Int.ofNat n) else
      let p := mf n
      bif (smallPrime p && Nat.beq (Nat.mod n p) 0 && Nat.ble p n) then
        let m := Nat.div n p
        bif Nat.beq (Nat.mod m p) 0 then 0 else
          Int.mul (Int.sub 1 (Int.ofNat p)) (signedPhi k m)
      else μ n * n.totient) = _
    by_cases hn : n = 1
    · subst n
      simp
    have hne : Nat.beq n 1 = false := by
      cases e : Nat.beq n 1
      · rfl
      · exact (hn (Nat.eq_of_beq_eq_true e)).elim
    rw [hne, Bool.cond_false]
    cases hp : smallPrime n with
    | true =>
      have h := smallPrime_ok u hp
      change (1:ℤ) - n = _
      rw [moebius_apply_prime h, Nat.totient_prime h, Nat.cast_sub h.pos]
      push_cast
      ring
    | false =>
      rw [Bool.cond_false]
      set p := mf n
      dsimp only
      cases hc : (smallPrime p && Nat.beq (Nat.mod n p) 0 && Nat.ble p n) with
      | false => rfl
      | true =>
        rw [Bool.cond_true]
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
        have pp := smallPrime_ok (hc.2.trans u) hc.1.1
        have hd : p ∣ n := Nat.dvd_of_mod_eq_zero hc.1.2
        have he : n = p * (n/p) := (Nat.mul_div_cancel' hd).symm
        have recu := ih (n/p) ((Nat.div_le_self _ _).trans u)
        change (bif Nat.beq ((n/p) % p) 0 then (0:ℤ) else (1 - (p:ℤ)) * signedPhi k (n/p)) = _
        cases hdiv : Nat.beq ((n/p) % p) 0 with
        | true =>
          have hd' := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hdiv)
          have hsq : ¬ Squarefree n := by
            intro hs
            have hco := Nat.coprime_of_squarefree_mul (he ▸ hs : Squarefree (p*(n/p)))
            exact (pp.coprime_iff_not_dvd.mp hco) hd'
          simp [moebius_eq_zero_of_not_squarefree hsq]
        | false =>
          have co : p.Coprime (n/p) := pp.coprime_iff_not_dvd.mpr (by
            intro h
            simp [Nat.mod_eq_zero_of_dvd h] at hdiv)
          rw [Bool.cond_false, recu]
          conv_rhs => rw [he, isMultiplicative_moebius.map_mul_of_coprime co,
            Nat.totient_mul co, moebius_apply_prime pp, Nat.totient_prime pp]
          rw [Nat.cast_mul, Nat.cast_sub pp.pos]
          push_cast
          ring
end CertifiedTotals

namespace CertifiedTotals
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

def bits : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
 (fun _ => 0) (fun k f x =>
   let a := Nat.pow 2 k
   let q := Nat.shiftRight x a
   bif Nat.beq q 0 then f x else Nat.add a (f q))

lemma bracket (k x : ℕ) (hx : 0 < x) (hu : x < 2^(2^k)) :
    2^(bits k x) ≤ x ∧ x < 2^(bits k x + 1) := by
  induction k generalizing x with
  | zero =>
    change 2^0 ≤ x ∧ x < 2^(0+1)
    exact ⟨hx, hu⟩
  | succ k ih =>
    have hd : 0 < (2:ℕ)^(2^k) := by positivity
    rw [pow_succ, mul_two, pow_add] at hu
    have hs : bits (k+1) x =
        (let q := x >>> (2^k); bif Nat.beq q 0 then bits k x else 2^k + bits k q) := rfl
    rw [hs, Nat.shiftRight_eq_div_pow]
    dsimp only
    cases e : Nat.beq (x / 2^2^k) 0 with
    | true =>
      exact ih _ hx ((Nat.div_eq_zero_iff.mp (Nat.eq_of_beq_eq_true e)).resolve_left hd.ne')
    | false =>
      have hlo : 0 < x / (2:ℕ)^2^k := Nat.pos_of_ne_zero (by
        intro h
        simp [h] at e)
      have hh := (Nat.div_lt_iff_lt_mul hd).mpr hu
      obtain ⟨h₁,h₂⟩ := ih _ hlo hh
      rw [Bool.cond_false, Nat.add_assoc, pow_add, pow_add]
      exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₁,
        by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

def wt (n : ℕ) : ℤ := Int.add (Int.ediv 10000000000 (signedPhi 20 n)) 1

def wlog (n : ℕ) : ℤ :=
  let b := wt n
  let z := bits 12 (Nat.pow n 128)
  Int.mul b (Int.ofNat (if b ≤ 0 then Nat.mul 6931471803 z
    else Nat.mul 6931471808 (Nat.add z 1)))

lemma wt_bound (n : ℕ) (hp : 0 < n) (hu : n ≤ 1048576) :
    10000000000 * ((μ n : ℝ) / n.totient) ≤ (wt n : ℝ) := by
  change _ ≤ (((10000000000 : ℤ) / signedPhi 20 n + 1 : ℤ) : ℝ)
  rw [signedPhi_ok _ _ hu]
  have hφ := Nat.totient_pos.mpr hp
  have h' : 0 < (n.totient:ℤ) := by exact_mod_cast hφ
  have h'' : 0 < (n.totient:ℝ) := by exact_mod_cast hφ
  have h1 := Int.emod_add_mul_ediv 10000000000 (n.totient:ℤ)
  have h2 := Int.emod_lt_of_pos 10000000000 h'
  have h3 := Int.emod_nonneg 10000000000 h'.ne'
  rw [← mul_div_assoc, div_le_iff₀ h'']
  rcases moebius_eq_or n with h|h|h
  · simp [h]
  · rw [h, one_mul]
    have e : (10000000000:ℤ) * 1 ≤ (10000000000 / (n.totient:ℤ) + 1) * n.totient := by
      nlinarith only [h1,h2]
    exact_mod_cast e
  · rw [h, neg_one_mul, Int.ediv_neg]
    have e : (10000000000:ℤ) * (-1) ≤ (-(10000000000 / (n.totient:ℤ)) + 1) * n.totient := by
      nlinarith only [h1,h3,h']
    exact_mod_cast e

lemma logs (n : ℕ) (hp : 0 < n) (hu : n ≤ 1048576) :
    let k := bits 12 (n^128)
    ((6931471803*k : ℕ) : ℝ) ≤ 1280000000000 * Real.log n ∧
    1280000000000 * Real.log n ≤ ((6931471808*(k+1) : ℕ) : ℝ) := by
  intro k
  have hb : n^128 < 2^(2^12) := by
    calc
      _ ≤ 1048576^128 := Nat.pow_le_pow_left hu _
      _ < _ := by decide +kernel
  obtain ⟨hn1,hn2⟩ := bracket 12 (n^128) (by positivity) hb
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^k)
    (show (2:ℝ)^k ≤ (n:ℝ)^128 by exact_mod_cast hn1)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^128)
    (show (n:ℝ)^128 ≤ 2^(k+1) by exact_mod_cast hn2.le)
  rw [log_pow, log_pow] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  push_cast at h2 ⊢
  have h3 : 6931471803 ≤ 10000000000 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : 10000000000 * Real.log 2 ≤ 6931471808 := by linarith [Real.log_two_lt_d9]
  exact ⟨by nlinarith only [h1, mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg k)],
    by nlinarith only [h2, mul_le_mul_of_nonneg_right h4 (add_nonneg (Nat.cast_nonneg k) zero_le_one)]⟩

lemma wlog_bound (n : ℕ) (hp : 0 < n) (hu : n ≤ 1048576) :
    12800000000000000000000 * ((μ n : ℝ) / n.totient * Real.log n) ≤ (wlog n : ℝ) := by
  have h := wt_bound n hp hu
  have hl : 0 ≤ Real.log n := log_nonneg (by exact_mod_cast hp)
  calc
    _ = (10000000000 * ((μ n : ℝ) / n.totient)) * (1280000000000 * Real.log n) := by ring
    _ ≤ (wt n:ℝ) * (1280000000000 * Real.log n) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      unfold wlog
      dsimp only
      have cast (x : ℕ) : ((Int.ofNat x : ℤ) : ℝ) = (x:ℝ) := Int.cast_natCast x
      rw [Int.mul_def, Int.cast_mul, cast]
      split_ifs with e
      · exact mul_le_mul_of_nonpos_left (logs n hp hu).1 (by exact_mod_cast e)
      · exact mul_le_mul_of_nonneg_left (logs n hp hu).2 (by exact_mod_cast (not_le.mp e).le)
end CertifiedTotals

namespace CertifiedTotals
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

def scan (ub ua : ℤ) : ℕ → ℕ → ℤ → ℤ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℤ → ℤ → Bool)
  (fun _ b a => decide (b ≤ ub) && decide (a ≤ ua))
  (fun _ f n b a =>
    let u := Int.add b (wt n)
    let v := Int.add a (wlog n)
    (Nat.ble n 18 || decide (u ≤ 100000000)) &&
    (Nat.ble n 2998 || decide (v ≤ -15616000000000000000000)) &&
    f (Nat.add n 2) u v)

noncomputable def mass (x : ℕ) := ∑ j ∈ (Ioc 0 x).filter (fun i => i.Coprime 2), (μ j : ℝ) / j.totient
noncomputable def moment (x : ℕ) := ∑ j ∈ (Ioc 0 x).filter (fun i => i.Coprime 2), (μ j : ℝ) / j.totient * Real.log j

def Good (i : ℕ) (b a : ℤ) : Prop :=
  10000000000 * mass (2*i) ≤ (b:ℝ) ∧
  12800000000000000000000 * moment (2*i) ≤ (a:ℝ) ∧
  (∀ x : ℕ, 20 ≤ x → x ≤ 2*i → mass x ≤ 1/100) ∧
  (∀ y : ℕ, 3000 ≤ y → y ≤ 2*i → 61/50 ≤ -moment y)

lemma start : Good 0 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [mass]
  · simp [moment]
  · intro x hx h
    omega
  · intro x hx h
    omega

lemma odd_step (f : ℕ → ℝ) (i : ℕ) :
    let S := fun x : ℕ => ∑ j ∈ (Ioc 0 x).filter (fun t => t.Coprime 2), f j
    S (2*i+1) = S (2*i) + f (2*i+1) ∧ S (2*i+2) = S (2*i+1) := by
  intro S
  have eq (x : ℕ) : S (x+1) = S x + if (x+1).Coprime 2 then f (x+1) else 0 := by
    dsimp only [S]
    rw [sum_filter, sum_filter, sum_Ioc_succ_top (Nat.zero_le x)]
  constructor
  · rw [eq, if_pos]
    rw [Nat.coprime_two_right]
    exact ⟨i,rfl⟩
  · rw [show 2*i+2=2*i+1+1 by omega,eq (2*i+1),if_neg,add_zero]
    rw [Nat.coprime_two_right,Nat.odd_iff]
    omega

lemma advance (i : ℕ) (b a : ℤ) (h : Good i b a) (limit : 2*i+1 ≤ 1048576)
    (hb : 2*i+1 ≤ 18 ∨ b + wt (2*i+1) ≤ 100000000)
    (ha : 2*i+1 ≤ 2998 ∨ a + wlog (2*i+1) ≤ -15616000000000000000000) :
    Good (i+1) (b + wt (2*i+1)) (a + wlog (2*i+1)) := by
  obtain ⟨u,v,w,z⟩ := h
  have hm := odd_step (fun j => (μ j : ℝ) / j.totient) i
  have hl := odd_step (fun j => (μ j : ℝ) / j.totient * Real.log j) i
  change mass (2*i+1) = mass (2*i) + _ ∧ mass (2*i+2) = mass (2*i+1) at hm
  change moment (2*i+1) = moment (2*i) + _ ∧ moment (2*i+2) = moment (2*i+1) at hl
  have e : 10000000000 * mass (2*i+1) ≤ ((b + wt (2*i+1) : ℤ) : ℝ) := by
    rw [hm.1,mul_add,Int.cast_add]
    exact add_le_add u (wt_bound _ (by omega) limit)
  have f : 12800000000000000000000 * moment (2*i+1) ≤ ((a + wlog (2*i+1) : ℤ) : ℝ) := by
    rw [hl.1,mul_add,Int.cast_add]
    exact add_le_add v (wlog_bound _ (by omega) limit)
  unfold Good
  rw [show 2*(i+1) = 2*i+2 by omega,hm.2,hl.2]
  refine ⟨e,f,?_,?_⟩
  · intro x hx hxx
    by_cases old : x ≤ 2*i
    · exact w x hx old
    have p := hb.resolve_left (by omega)
    have r : ((b + wt (2*i+1) : ℤ) : ℝ) ≤ 100000000 := by exact_mod_cast p
    have : mass x = mass (2*i+1) := by
      rcases (show x = 2*i+1 ∨ x = 2*i+2 by omega) with rfl|rfl
      · rfl
      · exact hm.2
    rw [this]
    linarith only [e,r]
  · intro y hy hyy
    by_cases old : y ≤ 2*i
    · exact z y hy old
    have p := ha.resolve_left (by omega)
    have r : ((a + wlog (2*i+1) : ℤ) : ℝ) ≤ -15616000000000000000000 := by exact_mod_cast p
    have : moment y = moment (2*i+1) := by
      rcases (show y = 2*i+1 ∨ y = 2*i+2 by omega) with rfl|rfl
      · rfl
      · exact hl.2
    rw [this]
    linarith only [f,r]

lemma block (i k : ℕ) (b a ub ua : ℤ) (h : Good i b a) (lim : i + k ≤ 524288)
    (e : scan ub ua k (2*i+1) b a = true) : Good (i+k) ub ua := by
  induction k generalizing i b a with
  | zero =>
    change (decide (b ≤ ub) && decide (a ≤ ua)) = true at e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨h.1.trans (by exact_mod_cast e.1),h.2.1.trans (by exact_mod_cast e.2),h.2.2⟩
  | succ k ih =>
    change ((Nat.ble (2*i+1) 18 || decide (b + wt (2*i+1) ≤ 100000000)) &&
      (Nat.ble (2*i+1) 2998 || decide (a + wlog (2*i+1) ≤ -15616000000000000000000)) &&
      scan ub ua k (2*i+1+2) (b + wt (2*i+1)) (a + wlog (2*i+1))) = true at e
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.ble_eq] at e
    rw [show i+k.succ = (i+1)+k by omega]
    apply ih _ _ _ (advance i b a h (by omega) e.1.1 e.1.2) (by omega)
    rw [show 2*(i+1)+1=2*i+1+2 by omega]
    exact e.2
end CertifiedTotals
namespace CertifiedTotals

open scoped ArithmeticFunction.Moebius

def Bound (i : ℕ) (b : ℤ) : Prop :=
  0 ≤ b ∧
  10000000000 * mass (2*i) + 20000000 ≤ (b:ℝ) ∧
  10000000000 * moment (2*i) ≤ -12800000000 + (b:ℝ) * Real.log (↑(2*i+1) : ℝ) ∧
  (∀ x : ℕ, 20 ≤ x → x ≤ 2*i → mass x ≤ 1/100) ∧
  (∀ y : ℕ, 3000 ≤ y → y ≤ 2*i → 61/50 ≤ -moment y)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma begin_tail (h : Good 16384 5464520 (-16568736712241978922345)) :
    Bound 16384 25464520 := by
  refine ⟨by decide, ?_, ?_, h.2.2⟩
  · have hb := h.1
    norm_num only [Int.cast_ofNat] at hb ⊢
    linarith only [hb]
  · have ha := h.2.1
    have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ (↑(25464520:ℤ):ℝ))
      (Real.log_natCast_nonneg (2*16384+1))
    norm_num only [Int.cast_neg,Int.cast_ofNat] at ha h0 ⊢
    linarith only [ha,h0]

set_option maxHeartbeats 550000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma next_bound (i : ℕ) (b : ℤ) (h : Bound i b) (limit : 2*i+1 ≤ 1048576)
    (lo : 0 ≤ b + wt (2*i+1)) (hi : b + wt (2*i+1) ≤ 40000000) :
    Bound (i+1) (b + wt (2*i+1)) := by
  obtain ⟨_,u,v,w,z⟩ := h
  have hm := odd_step (fun j => (μ j : ℝ) / j.totient) i
  have hl := odd_step (fun j => (μ j : ℝ) / j.totient * Real.log j) i
  change mass (2*i+1) = mass (2*i) + _ ∧ mass (2*i+2) = mass (2*i+1) at hm
  change moment (2*i+1) = moment (2*i) + _ ∧ moment (2*i+2) = moment (2*i+1) at hl
  have hb0 : (0:ℝ) ≤ ((b + wt (2*i+1):ℤ):ℝ) := by exact_mod_cast lo
  have hb1 : ((b + wt (2*i+1):ℤ):ℝ) ≤ 40000000 := by exact_mod_cast hi
  have hwt := wt_bound _ (by omega) limit
  have lp := Real.log_natCast_nonneg (2*i+1)
  have e : 10000000000 * mass (2*i+1) + 20000000 ≤ ((b + wt (2*i+1):ℤ):ℝ) := by
    rw [hm.1, Int.cast_add]
    linarith only [u,hwt]
  have f : 10000000000 * moment (2*i+1) ≤
      -12800000000 + ((b + wt (2*i+1):ℤ):ℝ) * Real.log (↑(2*i+1) : ℝ) := by
    rw [hl.1, Int.cast_add]
    linarith only [v, mul_le_mul_of_nonneg_right hwt lp]
  have ll : Real.log (↑(2*i+1) : ℝ) ≤ 14 := by
    have t := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*i+1))
      (show (↑(2*i+1):ℝ) ≤ 2^20 by exact_mod_cast (show 2*i+1 ≤ 2^20 by omega))
    rw [Real.log_pow] at t
    norm_num only [Nat.cast_ofNat] at t
    linarith only [t,Real.log_two_lt_d9]
  have hlog : Real.log (↑(2*i+1) : ℝ) ≤ Real.log (↑(2*i+2+1):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show 2*i+1 ≤ 2*i+2+1 by omega))
  unfold Bound
  rw [show 2*(i+1) = 2*i+2 by omega,hm.2,hl.2]
  refine ⟨lo,e, f.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hb0)), ?_, ?_⟩
  · intro x hx hxx
    by_cases old : x ≤ 2*i
    · exact w x hx old
    have : mass x = mass (2*i+1) := by
      rcases (show x = 2*i+1 ∨ x = 2*i+2 by omega) with rfl|rfl
      · rfl
      · exact hm.2
    rw [this]
    linarith only [e,hb1]
  · intro y hy hyy
    by_cases old : y ≤ 2*i
    · exact z y hy old
    have : moment y = moment (2*i+1) := by
      rcases (show y = 2*i+1 ∨ y = 2*i+2 by omega) with rfl|rfl
      · rfl
      · exact hl.2
    rw [this]
    linarith only [f,mul_le_mul hb1 ll lp (by norm_num : (0:ℝ) ≤ 40000000)]

def through (ub : ℤ) : ℕ → ℕ → ℤ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℤ → Bool)
  (fun _ b => decide (b = ub))
  (fun _ f n b =>
    let s := Int.add b (wt n)
    decide (0 ≤ s) && decide (s ≤ 40000000) && f (Nat.add n 2) s)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma interval (i k : ℕ) (b ub : ℤ) (h : Bound i b) (lim : i + k ≤ 524288)
    (e : through ub k (2*i+1) b = true) : Bound (i+k) ub := by
  induction k generalizing i b with
  | zero =>
    change decide (b = ub) = true at e
    rw [← of_decide_eq_true e]
    exact h
  | succ k ih =>
    change (decide (0 ≤ b + wt (2*i+1)) && decide (b + wt (2*i+1) ≤ 40000000) &&
      through ub k (2*i+1+2) (b + wt (2*i+1))) = true at e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    rw [show i+k.succ = (i+1)+k by omega]
    apply ih _ _ (next_bound i b h (by omega) e.1.1 e.1.2) (by omega)
    rw [show 2*(i+1)+1=2*i+1+2 by omega]
    exact e.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg0 : scan (-92171119) (-17565909157154972962451) 512 1 0 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg1 : scan 22310218 (-16487650267267550469286) 512 1025 (-92171119) (-17565909157154972962451) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg2 : scan (-13025142) (-16821436195012583603879) 512 2049 22310218 (-16487650267267550469286) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg3 : scan (-44583496) (-17158049840856660844481) 512 3073 (-13025142) (-16821436195012583603879) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg4 : scan 1509856 (-16659926627144518034442) 512 4097 (-44583496) (-17158049840856660844481) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg5 : scan (-14617270) (-16836472847654714547377) 512 5121 1509856 (-16659926627144518034442) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg6 : scan (-6143584) (-16737440692772998803567) 512 6145 (-14617270) (-16836472847654714547377) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg7 : scan 17434603 (-16464173261134082450581) 512 7169 (-6143584) (-16737440692772998803567) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg8 : scan 1216689 (-16651590231414250579646) 512 8193 17434603 (-16464173261134082450581) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg9 : scan (-20629005) (-16905038735997854250229) 512 9217 1216689 (-16651590231414250579646) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg10 : scan 8395800 (-16557831370606390449016) 512 10241 (-20629005) (-16905038735997854250229) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg11 : scan 21697095 (-16396924320027734674523) 512 11265 8395800 (-16557831370606390449016) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg12 : scan (-12067524) (-16803791674332044239970) 512 12289 21697095 (-16396924320027734674523) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg13 : scan 7004325 (-16569926622175102926874) 512 13313 (-12067524) (-16803791674332044239970) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg14 : scan (-4468591) (-16710182832062480843567) 512 14337 7004325 (-16569926622175102926874) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg15 : scan (-15287810) (-16842367667965382156848) 512 15361 (-4468591) (-16710182832062480843567) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg16 : scan 1035106 (-16638028189771549048619) 512 16385 (-15287810) (-16842367667965382156848) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg17 : scan (-10017094) (-16775700059837048643378) 512 17409 1035106 (-16638028189771549048619) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg18 : scan 18104999 (-16420558573702657739860) 512 18433 (-10017094) (-16775700059837048643378) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg19 : scan 7095858 (-16558875726905718129927) 512 19457 18104999 (-16420558573702657739860) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg20 : scan 13023009 (-16482851532265038659796) 512 20481 7095858 (-16558875726905718129927) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg21 : scan (-8168454) (-16753000895688156463744) 512 21505 13023009 (-16482851532265038659796) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg22 : scan (-1819688) (-16670535038610579877957) 512 22529 (-8168454) (-16753000895688156463744) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg23 : scan (-17644753) (-16873905881847756000258) 512 23553 (-1819688) (-16670535038610579877957) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg24 : scan (-4410134) (-16701848989396044561445) 512 24577 (-17644753) (-16873905881847756000258) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg25 : scan (-20667) (-16643888747455801874918) 512 25601 (-4410134) (-16701848989396044561445) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg26 : scan 6475545 (-16557968633513859265515) 512 26625 (-20667) (-16643888747455801874918) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg27 : scan 2815028 (-16605222375769753324770) 512 27649 6475545 (-16557968633513859265515) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg28 : scan 12706200 (-16474258141637527234232) 512 28673 2815028 (-16605222375769753324770) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg29 : scan 10343786 (-16504852420308464103666) 512 29697 12706200 (-16474258141637527234232) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg30 : scan 8116891 (-16533900049001965415695) 512 30721 10343786 (-16504852420308464103666) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma seg31 : scan 5464520 (-16568736712241978922345) 512 31745 8116891 (-16533900049001965415695) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma pass32 : Good 16384 5464520 (-16568736712241978922345) := by
  have h0 := start
  have h1 := block 0 512 _ _ _ _ h0 (by decide) seg0
  have h2 := block 512 512 _ _ _ _ h1 (by decide) seg1
  have h3 := block 1024 512 _ _ _ _ h2 (by decide) seg2
  have h4 := block 1536 512 _ _ _ _ h3 (by decide) seg3
  have h5 := block 2048 512 _ _ _ _ h4 (by decide) seg4
  have h6 := block 2560 512 _ _ _ _ h5 (by decide) seg5
  have h7 := block 3072 512 _ _ _ _ h6 (by decide) seg6
  have h8 := block 3584 512 _ _ _ _ h7 (by decide) seg7
  have h9 := block 4096 512 _ _ _ _ h8 (by decide) seg8
  have h10 := block 4608 512 _ _ _ _ h9 (by decide) seg9
  have h11 := block 5120 512 _ _ _ _ h10 (by decide) seg10
  have h12 := block 5632 512 _ _ _ _ h11 (by decide) seg11
  have h13 := block 6144 512 _ _ _ _ h12 (by decide) seg12
  have h14 := block 6656 512 _ _ _ _ h13 (by decide) seg13
  have h15 := block 7168 512 _ _ _ _ h14 (by decide) seg14
  have h16 := block 7680 512 _ _ _ _ h15 (by decide) seg15
  have h17 := block 8192 512 _ _ _ _ h16 (by decide) seg16
  have h18 := block 8704 512 _ _ _ _ h17 (by decide) seg17
  have h19 := block 9216 512 _ _ _ _ h18 (by decide) seg18
  have h20 := block 9728 512 _ _ _ _ h19 (by decide) seg19
  have h21 := block 10240 512 _ _ _ _ h20 (by decide) seg20
  have h22 := block 10752 512 _ _ _ _ h21 (by decide) seg21
  have h23 := block 11264 512 _ _ _ _ h22 (by decide) seg22
  have h24 := block 11776 512 _ _ _ _ h23 (by decide) seg23
  have h25 := block 12288 512 _ _ _ _ h24 (by decide) seg24
  have h26 := block 12800 512 _ _ _ _ h25 (by decide) seg25
  have h27 := block 13312 512 _ _ _ _ h26 (by decide) seg26
  have h28 := block 13824 512 _ _ _ _ h27 (by decide) seg27
  have h29 := block 14336 512 _ _ _ _ h28 (by decide) seg28
  have h30 := block 14848 512 _ _ _ _ h29 (by decide) seg29
  have h31 := block 15360 512 _ _ _ _ h30 (by decide) seg30
  have h32 := block 15872 512 _ _ _ _ h31 (by decide) seg31
  exact h32


lemma grow {i : ℕ} {u v : ℤ} (h : Bound i u)
    (e : through v 512 (2*i+1) u = true := by decide +kernel) (lim : i + 512 ≤ 524288 := by decide) :
    Bound (i+512) v := interval i 512 u v h lim e

lemma z32 : Bound 16384 25464520 := begin_tail pass32
lemma z33 : Bound 16896 12976229 := grow z32
lemma z34 : Bound 17408 10609982 := grow z33
lemma z35 : Bound 17920 18037126 := grow z34
lemma z36 : Bound 18432 11238219 := grow z35
lemma z37 : Bound 18944 15679725 := grow z36
lemma z38 : Bound 19456 24182104 := grow z37
lemma z39 : Bound 19968 22516024 := grow z38
lemma z40 : Bound 20480 21598718 := grow z39
lemma z41 : Bound 20992 17351902 := grow z40
lemma z42 : Bound 21504 3362165 := grow z41
lemma z43 : Bound 22016 11000105 := grow z42
lemma z44 : Bound 22528 17396423 := grow z43
lemma z45 : Bound 23040 25291439 := grow z44
lemma z46 : Bound 23552 34025142 := grow z45
lemma z47 : Bound 24064 31944737 := grow z46
lemma z48 : Bound 24576 33637284 := grow z47
lemma z49 : Bound 25088 23616204 := grow z48
lemma z50 : Bound 25600 24643058 := grow z49
lemma z51 : Bound 26112 20585295 := grow z50
lemma z52 : Bound 26624 25212986 := grow z51
lemma z53 : Bound 27136 26523975 := grow z52
lemma z54 : Bound 27648 28090457 := grow z53
lemma z55 : Bound 28160 20863694 := grow z54
lemma z56 : Bound 28672 7639220 := grow z55
lemma z57 : Bound 29184 5546460 := grow z56
lemma z58 : Bound 29696 5918079 := grow z57
lemma z59 : Bound 30208 7594683 := grow z58
lemma z60 : Bound 30720 13355063 := grow z59
lemma z61 : Bound 31232 13055825 := grow z60
lemma z62 : Bound 31744 15904494 := grow z61
lemma z63 : Bound 32256 18536030 := grow z62
lemma z64 : Bound 32768 24818129 := grow z63
lemma z65 : Bound 33280 25878509 := grow z64
lemma z66 : Bound 33792 21692634 := grow z65
lemma z67 : Bound 34304 25263816 := grow z66
lemma z68 : Bound 34816 32981705 := grow z67
lemma z69 : Bound 35328 24003972 := grow z68
lemma z70 : Bound 35840 26284315 := grow z69
lemma z71 : Bound 36352 27418418 := grow z70
lemma z72 : Bound 36864 24897278 := grow z71
lemma z73 : Bound 37376 23159692 := grow z72
lemma z74 : Bound 37888 18490513 := grow z73
lemma z75 : Bound 38400 23187168 := grow z74
lemma z76 : Bound 38912 21300900 := grow z75
lemma z77 : Bound 39424 23301968 := grow z76
lemma z78 : Bound 39936 22378176 := grow z77
lemma z79 : Bound 40448 24008055 := grow z78
lemma z80 : Bound 40960 19312953 := grow z79
lemma z81 : Bound 41472 15270781 := grow z80
lemma z82 : Bound 41984 18427455 := grow z81
lemma z83 : Bound 42496 18695544 := grow z82
lemma z84 : Bound 43008 21462897 := grow z83
lemma z85 : Bound 43520 21254856 := grow z84
lemma z86 : Bound 44032 20935420 := grow z85
lemma z87 : Bound 44544 21320442 := grow z86
lemma z88 : Bound 45056 17927891 := grow z87
lemma z89 : Bound 45568 21514480 := grow z88
lemma z90 : Bound 46080 22272669 := grow z89
lemma z91 : Bound 46592 16865714 := grow z90
lemma z92 : Bound 47104 17541837 := grow z91
lemma z93 : Bound 47616 11260120 := grow z92
lemma z94 : Bound 48128 9747271 := grow z93
lemma z95 : Bound 48640 13735636 := grow z94
lemma z96 : Bound 49152 16171776 := grow z95
lemma z97 : Bound 49664 17235113 := grow z96
lemma z98 : Bound 50176 19076761 := grow z97
lemma z99 : Bound 50688 20174592 := grow z98
lemma z100 : Bound 51200 16673119 := grow z99
lemma z101 : Bound 51712 20203029 := grow z100
lemma z102 : Bound 52224 20248261 := grow z101
lemma z103 : Bound 52736 18608983 := grow z102
lemma z104 : Bound 53248 18905137 := grow z103
lemma z105 : Bound 53760 18995356 := grow z104
lemma z106 : Bound 54272 22485931 := grow z105
lemma z107 : Bound 54784 21385371 := grow z106
lemma z108 : Bound 55296 24494865 := grow z107
lemma z109 : Bound 55808 26103570 := grow z108
lemma z110 : Bound 56320 25536333 := grow z109
lemma z111 : Bound 56832 26525523 := grow z110
lemma z112 : Bound 57344 24046210 := grow z111
lemma z113 : Bound 57856 23831799 := grow z112
lemma z114 : Bound 58368 23751437 := grow z113
lemma z115 : Bound 58880 23072230 := grow z114
lemma z116 : Bound 59392 24938947 := grow z115
lemma z117 : Bound 59904 25463165 := grow z116
lemma z118 : Bound 60416 26306938 := grow z117
lemma z119 : Bound 60928 21910943 := grow z118
lemma z120 : Bound 61440 21576202 := grow z119
lemma z121 : Bound 61952 20484918 := grow z120
lemma z122 : Bound 62464 20262337 := grow z121
lemma z123 : Bound 62976 20795775 := grow z122
lemma z124 : Bound 63488 22424099 := grow z123
lemma z125 : Bound 64000 25402230 := grow z124
lemma z126 : Bound 64512 26206987 := grow z125
lemma z127 : Bound 65024 23877754 := grow z126
lemma z128 : Bound 65536 21472086 := grow z127
lemma z129 : Bound 66048 22453843 := grow z128
lemma z130 : Bound 66560 19658284 := grow z129
lemma z131 : Bound 67072 22638481 := grow z130
lemma z132 : Bound 67584 21553225 := grow z131
lemma z133 : Bound 68096 19393972 := grow z132
lemma z134 : Bound 68608 17893926 := grow z133
lemma z135 : Bound 69120 16561726 := grow z134
lemma z136 : Bound 69632 18127482 := grow z135
lemma z137 : Bound 70144 18432057 := grow z136
lemma z138 : Bound 70656 14318659 := grow z137
lemma z139 : Bound 71168 14336632 := grow z138
lemma z140 : Bound 71680 17458346 := grow z139
lemma z141 : Bound 72192 18099077 := grow z140
lemma z142 : Bound 72704 17822135 := grow z141
lemma z143 : Bound 73216 17285083 := grow z142
lemma z144 : Bound 73728 15994187 := grow z143
lemma z145 : Bound 74240 16705172 := grow z144
lemma z146 : Bound 74752 15117550 := grow z145
lemma z147 : Bound 75264 15590029 := grow z146
lemma z148 : Bound 75776 16124225 := grow z147
lemma z149 : Bound 76288 13906746 := grow z148
lemma z150 : Bound 76800 14205384 := grow z149
lemma z151 : Bound 77312 15214524 := grow z150
lemma z152 : Bound 77824 15303291 := grow z151
lemma z153 : Bound 78336 18065821 := grow z152
lemma z154 : Bound 78848 15866917 := grow z153
lemma z155 : Bound 79360 16857799 := grow z154
lemma z156 : Bound 79872 15214850 := grow z155
lemma z157 : Bound 80384 16178217 := grow z156
lemma z158 : Bound 80896 17554886 := grow z157
lemma z159 : Bound 81408 17531172 := grow z158
lemma z160 : Bound 81920 19489981 := grow z159
lemma z161 : Bound 82432 18718289 := grow z160
lemma z162 : Bound 82944 20402702 := grow z161
lemma z163 : Bound 83456 20496385 := grow z162
lemma z164 : Bound 83968 22593409 := grow z163
lemma z165 : Bound 84480 26426131 := grow z164
lemma z166 : Bound 84992 26047640 := grow z165
lemma z167 : Bound 85504 26953025 := grow z166
lemma z168 : Bound 86016 27415667 := grow z167
lemma z169 : Bound 86528 26040602 := grow z168
lemma z170 : Bound 87040 27116144 := grow z169
lemma z171 : Bound 87552 27966469 := grow z170
lemma z172 : Bound 88064 28225622 := grow z171
lemma z173 : Bound 88576 26628199 := grow z172
lemma z174 : Bound 89088 28305286 := grow z173
lemma z175 : Bound 89600 26733804 := grow z174
lemma z176 : Bound 90112 25025405 := grow z175
lemma z177 : Bound 90624 26522726 := grow z176
lemma z178 : Bound 91136 25048189 := grow z177
lemma z179 : Bound 91648 25313827 := grow z178
lemma z180 : Bound 92160 23697810 := grow z179
lemma z181 : Bound 92672 24295706 := grow z180
lemma z182 : Bound 93184 21775379 := grow z181
lemma z183 : Bound 93696 21158269 := grow z182
lemma z184 : Bound 94208 21936491 := grow z183
lemma z185 : Bound 94720 21643024 := grow z184
lemma z186 : Bound 95232 19935861 := grow z185
lemma z187 : Bound 95744 21176580 := grow z186
lemma z188 : Bound 96256 19708002 := grow z187
lemma z189 : Bound 96768 17270292 := grow z188
lemma z190 : Bound 97280 18429270 := grow z189
lemma z191 : Bound 97792 18897595 := grow z190
lemma z192 : Bound 98304 18622137 := grow z191
lemma z193 : Bound 98816 20092651 := grow z192
lemma z194 : Bound 99328 18361423 := grow z193
lemma z195 : Bound 99840 18431968 := grow z194
lemma z196 : Bound 100352 19570304 := grow z195
lemma z197 : Bound 100864 20647209 := grow z196
lemma z198 : Bound 101376 20941669 := grow z197
lemma z199 : Bound 101888 21679646 := grow z198
lemma z200 : Bound 102400 22048369 := grow z199
lemma z201 : Bound 102912 19723139 := grow z200
lemma z202 : Bound 103424 19022329 := grow z201
lemma z203 : Bound 103936 17444321 := grow z202
lemma z204 : Bound 104448 15546588 := grow z203
lemma z205 : Bound 104960 15881873 := grow z204
lemma z206 : Bound 105472 15413461 := grow z205
lemma z207 : Bound 105984 16604046 := grow z206
lemma z208 : Bound 106496 18013774 := grow z207
lemma z209 : Bound 107008 18930977 := grow z208
lemma z210 : Bound 107520 20136489 := grow z209
lemma z211 : Bound 108032 20586038 := grow z210
lemma z212 : Bound 108544 20418141 := grow z211
lemma z213 : Bound 109056 20635693 := grow z212
lemma z214 : Bound 109568 21259276 := grow z213
lemma z215 : Bound 110080 20207912 := grow z214
lemma z216 : Bound 110592 20326405 := grow z215
lemma z217 : Bound 111104 18257223 := grow z216
lemma z218 : Bound 111616 17973670 := grow z217
lemma z219 : Bound 112128 18135077 := grow z218
lemma z220 : Bound 112640 18902864 := grow z219
lemma z221 : Bound 113152 19007594 := grow z220
lemma z222 : Bound 113664 20183650 := grow z221
lemma z223 : Bound 114176 19957655 := grow z222
lemma z224 : Bound 114688 16891947 := grow z223
lemma z225 : Bound 115200 14476871 := grow z224
lemma z226 : Bound 115712 15081196 := grow z225
lemma z227 : Bound 116224 15298127 := grow z226
lemma z228 : Bound 116736 18276293 := grow z227
lemma z229 : Bound 117248 17934067 := grow z228
lemma z230 : Bound 117760 17683204 := grow z229
lemma z231 : Bound 118272 19116680 := grow z230
lemma z232 : Bound 118784 19990855 := grow z231
lemma z233 : Bound 119296 19666284 := grow z232
lemma z234 : Bound 119808 20345341 := grow z233
lemma z235 : Bound 120320 21400029 := grow z234
lemma z236 : Bound 120832 19993152 := grow z235
lemma z237 : Bound 121344 19263544 := grow z236
lemma z238 : Bound 121856 20877361 := grow z237
lemma z239 : Bound 122368 20300671 := grow z238
lemma z240 : Bound 122880 19410441 := grow z239
lemma z241 : Bound 123392 20368840 := grow z240
lemma z242 : Bound 123904 21313460 := grow z241
lemma z243 : Bound 124416 19075152 := grow z242
lemma z244 : Bound 124928 19009485 := grow z243
lemma z245 : Bound 125440 20071854 := grow z244
lemma z246 : Bound 125952 19663603 := grow z245
lemma z247 : Bound 126464 19631855 := grow z246
lemma z248 : Bound 126976 20439333 := grow z247
lemma z249 : Bound 127488 20205527 := grow z248
lemma z250 : Bound 128000 19032405 := grow z249
lemma z251 : Bound 128512 20393296 := grow z250
lemma z252 : Bound 129024 19958703 := grow z251
lemma z253 : Bound 129536 21058940 := grow z252
lemma z254 : Bound 130048 21610225 := grow z253
lemma z255 : Bound 130560 21118507 := grow z254
lemma z256 : Bound 131072 21668253 := grow z255
lemma z257 : Bound 131584 22511944 := grow z256
lemma z258 : Bound 132096 21481061 := grow z257
lemma z259 : Bound 132608 20641256 := grow z258
lemma z260 : Bound 133120 19250490 := grow z259
lemma z261 : Bound 133632 20181404 := grow z260
lemma z262 : Bound 134144 18810942 := grow z261
lemma z263 : Bound 134656 19146675 := grow z262
lemma z264 : Bound 135168 18709554 := grow z263
lemma z265 : Bound 135680 17294993 := grow z264
lemma z266 : Bound 136192 17265594 := grow z265
lemma z267 : Bound 136704 17781594 := grow z266
lemma z268 : Bound 137216 18666577 := grow z267
lemma z269 : Bound 137728 17954491 := grow z268
lemma z270 : Bound 138240 16670081 := grow z269
lemma z271 : Bound 138752 17525003 := grow z270
lemma z272 : Bound 139264 18749336 := grow z271
lemma z273 : Bound 139776 19869600 := grow z272
lemma z274 : Bound 140288 20848165 := grow z273
lemma z275 : Bound 140800 19690835 := grow z274
lemma z276 : Bound 141312 19791979 := grow z275
lemma z277 : Bound 141824 20981104 := grow z276
lemma z278 : Bound 142336 21223220 := grow z277
lemma z279 : Bound 142848 22259214 := grow z278
lemma z280 : Bound 143360 23629961 := grow z279
lemma z281 : Bound 143872 24130517 := grow z280
lemma z282 : Bound 144384 25181181 := grow z281
lemma z283 : Bound 144896 24795723 := grow z282
lemma z284 : Bound 145408 24822669 := grow z283
lemma z285 : Bound 145920 23813525 := grow z284
lemma z286 : Bound 146432 23579293 := grow z285
lemma z287 : Bound 146944 24646162 := grow z286
lemma z288 : Bound 147456 24850667 := grow z287
lemma z289 : Bound 147968 25195767 := grow z288
lemma z290 : Bound 148480 25803379 := grow z289
lemma z291 : Bound 148992 27440278 := grow z290
lemma z292 : Bound 149504 27758599 := grow z291
lemma z293 : Bound 150016 28002470 := grow z292
lemma z294 : Bound 150528 26592864 := grow z293
lemma z295 : Bound 151040 26686951 := grow z294
lemma z296 : Bound 151552 25398998 := grow z295
lemma z297 : Bound 152064 24723472 := grow z296
lemma z298 : Bound 152576 25119033 := grow z297
lemma z299 : Bound 153088 24238180 := grow z298
lemma z300 : Bound 153600 24966762 := grow z299
lemma z301 : Bound 154112 25438945 := grow z300
lemma z302 : Bound 154624 25438177 := grow z301
lemma z303 : Bound 155136 24467564 := grow z302
lemma z304 : Bound 155648 23798822 := grow z303
lemma z305 : Bound 156160 24101724 := grow z304
lemma z306 : Bound 156672 24461397 := grow z305
lemma z307 : Bound 157184 23532654 := grow z306
lemma z308 : Bound 157696 23697578 := grow z307
lemma z309 : Bound 158208 23750979 := grow z308
lemma z310 : Bound 158720 23149532 := grow z309
lemma z311 : Bound 159232 22289590 := grow z310
lemma z312 : Bound 159744 22586253 := grow z311
lemma z313 : Bound 160256 21474152 := grow z312
lemma z314 : Bound 160768 20491377 := grow z313
lemma z315 : Bound 161280 19081890 := grow z314
lemma z316 : Bound 161792 18738804 := grow z315
lemma z317 : Bound 162304 17611193 := grow z316
lemma z318 : Bound 162816 17492279 := grow z317
lemma z319 : Bound 163328 17479923 := grow z318
lemma z320 : Bound 163840 17011058 := grow z319
lemma z321 : Bound 164352 17548278 := grow z320
lemma z322 : Bound 164864 17398363 := grow z321
lemma z323 : Bound 165376 15796220 := grow z322
lemma z324 : Bound 165888 16094327 := grow z323
lemma z325 : Bound 166400 16821454 := grow z324
lemma z326 : Bound 166912 16563019 := grow z325
lemma z327 : Bound 167424 16449599 := grow z326
lemma z328 : Bound 167936 16405190 := grow z327
lemma z329 : Bound 168448 16844605 := grow z328
lemma z330 : Bound 168960 17034892 := grow z329
lemma z331 : Bound 169472 16283666 := grow z330
lemma z332 : Bound 169984 17834337 := grow z331
lemma z333 : Bound 170496 16337897 := grow z332
lemma z334 : Bound 171008 16547207 := grow z333
lemma z335 : Bound 171520 16831635 := grow z334
lemma z336 : Bound 172032 16721790 := grow z335
lemma z337 : Bound 172544 15947011 := grow z336
lemma z338 : Bound 173056 15613227 := grow z337
lemma z339 : Bound 173568 15580990 := grow z338
lemma z340 : Bound 174080 15671542 := grow z339
lemma z341 : Bound 174592 16326123 := grow z340
lemma z342 : Bound 175104 15796591 := grow z341
lemma z343 : Bound 175616 16371498 := grow z342
lemma z344 : Bound 176128 16331501 := grow z343
lemma z345 : Bound 176640 16467996 := grow z344
lemma z346 : Bound 177152 16004111 := grow z345
lemma z347 : Bound 177664 15111393 := grow z346
lemma z348 : Bound 178176 15429100 := grow z347
lemma z349 : Bound 178688 16422871 := grow z348
lemma z350 : Bound 179200 15433978 := grow z349
lemma z351 : Bound 179712 14705610 := grow z350
lemma z352 : Bound 180224 16078502 := grow z351
lemma z353 : Bound 180736 16195196 := grow z352
lemma z354 : Bound 181248 16177341 := grow z353
lemma z355 : Bound 181760 17834159 := grow z354
lemma z356 : Bound 182272 17992810 := grow z355
lemma z357 : Bound 182784 17508349 := grow z356
lemma z358 : Bound 183296 17287163 := grow z357
lemma z359 : Bound 183808 17462589 := grow z358
lemma z360 : Bound 184320 17486263 := grow z359
lemma z361 : Bound 184832 18525979 := grow z360
lemma z362 : Bound 185344 19309774 := grow z361
lemma z363 : Bound 185856 20276955 := grow z362
lemma z364 : Bound 186368 20545201 := grow z363
lemma z365 : Bound 186880 20694639 := grow z364
lemma z366 : Bound 187392 20926827 := grow z365
lemma z367 : Bound 187904 20858410 := grow z366
lemma z368 : Bound 188416 20626742 := grow z367
lemma z369 : Bound 188928 20861308 := grow z368
lemma z370 : Bound 189440 21329332 := grow z369
lemma z371 : Bound 189952 20285132 := grow z370
lemma z372 : Bound 190464 20815917 := grow z371
lemma z373 : Bound 190976 20475522 := grow z372
lemma z374 : Bound 191488 20684515 := grow z373
lemma z375 : Bound 192000 19730958 := grow z374
lemma z376 : Bound 192512 19520156 := grow z375
lemma z377 : Bound 193024 19307528 := grow z376
lemma z378 : Bound 193536 19386173 := grow z377
lemma z379 : Bound 194048 20243869 := grow z378
lemma z380 : Bound 194560 20978353 := grow z379
lemma z381 : Bound 195072 20826130 := grow z380
lemma z382 : Bound 195584 20446202 := grow z381
lemma z383 : Bound 196096 20856735 := grow z382
lemma z384 : Bound 196608 19498955 := grow z383
lemma z385 : Bound 197120 18817890 := grow z384
lemma z386 : Bound 197632 18606316 := grow z385
lemma z387 : Bound 198144 19233589 := grow z386
lemma z388 : Bound 198656 19540394 := grow z387
lemma z389 : Bound 199168 20108435 := grow z388
lemma z390 : Bound 199680 20457572 := grow z389
lemma z391 : Bound 200192 20180990 := grow z390
lemma z392 : Bound 200704 20855803 := grow z391
lemma z393 : Bound 201216 20783496 := grow z392
lemma z394 : Bound 201728 21334002 := grow z393
lemma z395 : Bound 202240 21092535 := grow z394
lemma z396 : Bound 202752 22255888 := grow z395
lemma z397 : Bound 203264 23398621 := grow z396
lemma z398 : Bound 203776 23917681 := grow z397
lemma z399 : Bound 204288 24068238 := grow z398
lemma z400 : Bound 204800 23756424 := grow z399
lemma z401 : Bound 205312 24258853 := grow z400
lemma z402 : Bound 205824 24386365 := grow z401
lemma z403 : Bound 206336 24442050 := grow z402
lemma z404 : Bound 206848 24969612 := grow z403
lemma z405 : Bound 207360 24335198 := grow z404
lemma z406 : Bound 207872 24004742 := grow z405
lemma z407 : Bound 208384 23915634 := grow z406
lemma z408 : Bound 208896 22715266 := grow z407
lemma z409 : Bound 209408 23122118 := grow z408
lemma z410 : Bound 209920 22136323 := grow z409
lemma z411 : Bound 210432 22331187 := grow z410
lemma z412 : Bound 210944 22998897 := grow z411
lemma z413 : Bound 211456 23526030 := grow z412
lemma z414 : Bound 211968 22472901 := grow z413
lemma z415 : Bound 212480 22451868 := grow z414
lemma z416 : Bound 212992 23258334 := grow z415
lemma z417 : Bound 213504 23610996 := grow z416
lemma z418 : Bound 214016 23405524 := grow z417
lemma z419 : Bound 214528 22767905 := grow z418
lemma z420 : Bound 215040 21301338 := grow z419
lemma z421 : Bound 215552 21877967 := grow z420
lemma z422 : Bound 216064 21385524 := grow z421
lemma z423 : Bound 216576 20619515 := grow z422
lemma z424 : Bound 217088 20321892 := grow z423
lemma z425 : Bound 217600 19754759 := grow z424
lemma z426 : Bound 218112 19006142 := grow z425
lemma z427 : Bound 218624 19563047 := grow z426
lemma z428 : Bound 219136 20271491 := grow z427
lemma z429 : Bound 219648 20529543 := grow z428
lemma z430 : Bound 220160 19751414 := grow z429
lemma z431 : Bound 220672 19777882 := grow z430
lemma z432 : Bound 221184 19508665 := grow z431
lemma z433 : Bound 221696 19419014 := grow z432
lemma z434 : Bound 222208 18776833 := grow z433
lemma z435 : Bound 222720 18941278 := grow z434
lemma z436 : Bound 223232 19151067 := grow z435
lemma z437 : Bound 223744 20195136 := grow z436
lemma z438 : Bound 224256 21602065 := grow z437
lemma z439 : Bound 224768 21439271 := grow z438
lemma z440 : Bound 225280 21419211 := grow z439
lemma z441 : Bound 225792 21578522 := grow z440
lemma z442 : Bound 226304 20662952 := grow z441
lemma z443 : Bound 226816 20955729 := grow z442
lemma z444 : Bound 227328 21492150 := grow z443
lemma z445 : Bound 227840 21538925 := grow z444
lemma z446 : Bound 228352 22317062 := grow z445
lemma z447 : Bound 228864 22233185 := grow z446
lemma z448 : Bound 229376 22651049 := grow z447
lemma z449 : Bound 229888 22663920 := grow z448
lemma z450 : Bound 230400 23425501 := grow z449
lemma z451 : Bound 230912 23663723 := grow z450
lemma z452 : Bound 231424 24076515 := grow z451
lemma z453 : Bound 231936 23917493 := grow z452
lemma z454 : Bound 232448 23568647 := grow z453
lemma z455 : Bound 232960 23713321 := grow z454
lemma z456 : Bound 233472 24515091 := grow z455
lemma z457 : Bound 233984 23916534 := grow z456
lemma z458 : Bound 234496 23334039 := grow z457
lemma z459 : Bound 235008 22928158 := grow z458
lemma z460 : Bound 235520 22636072 := grow z459
lemma z461 : Bound 236032 23367334 := grow z460
lemma z462 : Bound 236544 23590313 := grow z461
lemma z463 : Bound 237056 22791694 := grow z462
lemma z464 : Bound 237568 23445484 := grow z463
lemma z465 : Bound 238080 22341668 := grow z464
lemma z466 : Bound 238592 22582526 := grow z465
lemma z467 : Bound 239104 22483871 := grow z466
lemma z468 : Bound 239616 22311018 := grow z467
lemma z469 : Bound 240128 22767647 := grow z468
lemma z470 : Bound 240640 22007908 := grow z469
lemma z471 : Bound 241152 22133117 := grow z470
lemma z472 : Bound 241664 21391379 := grow z471
lemma z473 : Bound 242176 21433745 := grow z472
lemma z474 : Bound 242688 22298893 := grow z473
lemma z475 : Bound 243200 22172903 := grow z474
lemma z476 : Bound 243712 20985203 := grow z475
lemma z477 : Bound 244224 21387304 := grow z476
lemma z478 : Bound 244736 20649605 := grow z477
lemma z479 : Bound 245248 21025146 := grow z478
lemma z480 : Bound 245760 20676554 := grow z479
lemma z481 : Bound 246272 20916575 := grow z480
lemma z482 : Bound 246784 21222060 := grow z481
lemma z483 : Bound 247296 20812013 := grow z482
lemma z484 : Bound 247808 19254363 := grow z483
lemma z485 : Bound 248320 19600884 := grow z484
lemma z486 : Bound 248832 19246334 := grow z485
lemma z487 : Bound 249344 19680568 := grow z486
lemma z488 : Bound 249856 19219886 := grow z487
lemma z489 : Bound 250368 18942161 := grow z488
lemma z490 : Bound 250880 18575701 := grow z489
lemma z491 : Bound 251392 19320490 := grow z490
lemma z492 : Bound 251904 19291223 := grow z491
lemma z493 : Bound 252416 18312362 := grow z492
lemma z494 : Bound 252928 17729386 := grow z493
lemma z495 : Bound 253440 17189761 := grow z494
lemma z496 : Bound 253952 17800665 := grow z495
lemma z497 : Bound 254464 17959211 := grow z496
lemma z498 : Bound 254976 18384257 := grow z497
lemma z499 : Bound 255488 19231561 := grow z498
lemma z500 : Bound 256000 19314169 := grow z499
lemma z501 : Bound 256512 19373545 := grow z500
lemma z502 : Bound 257024 19086784 := grow z501
lemma z503 : Bound 257536 19469735 := grow z502
lemma z504 : Bound 258048 19530673 := grow z503
lemma z505 : Bound 258560 18296223 := grow z504
lemma z506 : Bound 259072 17728177 := grow z505
lemma z507 : Bound 259584 17565143 := grow z506
lemma z508 : Bound 260096 17419296 := grow z507
lemma z509 : Bound 260608 17610527 := grow z508
lemma z510 : Bound 261120 17463264 := grow z509
lemma z511 : Bound 261632 17143351 := grow z510
lemma z512 : Bound 262144 18110003 := grow z511
lemma z513 : Bound 262656 17894965 := grow z512
lemma z514 : Bound 263168 17387451 := grow z513
lemma z515 : Bound 263680 16748354 := grow z514
lemma z516 : Bound 264192 17127114 := grow z515
lemma z517 : Bound 264704 17703259 := grow z516
lemma z518 : Bound 265216 17949832 := grow z517
lemma z519 : Bound 265728 18172851 := grow z518
lemma z520 : Bound 266240 17933935 := grow z519
lemma z521 : Bound 266752 17732327 := grow z520
lemma z522 : Bound 267264 17638955 := grow z521
lemma z523 : Bound 267776 18026856 := grow z522
lemma z524 : Bound 268288 18074207 := grow z523
lemma z525 : Bound 268800 18088333 := grow z524
lemma z526 : Bound 269312 17807171 := grow z525
lemma z527 : Bound 269824 18569837 := grow z526
lemma z528 : Bound 270336 18174211 := grow z527
lemma z529 : Bound 270848 18291579 := grow z528
lemma z530 : Bound 271360 18095365 := grow z529
lemma z531 : Bound 271872 17798269 := grow z530
lemma z532 : Bound 272384 18229795 := grow z531
lemma z533 : Bound 272896 18842078 := grow z532
lemma z534 : Bound 273408 19297598 := grow z533
lemma z535 : Bound 273920 19604325 := grow z534
lemma z536 : Bound 274432 19207923 := grow z535
lemma z537 : Bound 274944 19361162 := grow z536
lemma z538 : Bound 275456 19450437 := grow z537
lemma z539 : Bound 275968 19144361 := grow z538
lemma z540 : Bound 276480 19474329 := grow z539
lemma z541 : Bound 276992 18676791 := grow z540
lemma z542 : Bound 277504 19334906 := grow z541
lemma z543 : Bound 278016 19882739 := grow z542
lemma z544 : Bound 278528 19872943 := grow z543
lemma z545 : Bound 279040 20755897 := grow z544
lemma z546 : Bound 279552 20664911 := grow z545
lemma z547 : Bound 280064 20451240 := grow z546
lemma z548 : Bound 280576 19741827 := grow z547
lemma z549 : Bound 281088 20894238 := grow z548
lemma z550 : Bound 281600 20449372 := grow z549
lemma z551 : Bound 282112 19759996 := grow z550
lemma z552 : Bound 282624 19857794 := grow z551
lemma z553 : Bound 283136 20005316 := grow z552
lemma z554 : Bound 283648 20593005 := grow z553
lemma z555 : Bound 284160 20168476 := grow z554
lemma z556 : Bound 284672 20890824 := grow z555
lemma z557 : Bound 285184 20762243 := grow z556
lemma z558 : Bound 285696 20610651 := grow z557
lemma z559 : Bound 286208 21133385 := grow z558
lemma z560 : Bound 286720 20889414 := grow z559
lemma z561 : Bound 287232 20986900 := grow z560
lemma z562 : Bound 287744 20980663 := grow z561
lemma z563 : Bound 288256 20798061 := grow z562
lemma z564 : Bound 288768 20695748 := grow z563
lemma z565 : Bound 289280 20795758 := grow z564
lemma z566 : Bound 289792 21282444 := grow z565
lemma z567 : Bound 290304 21452869 := grow z566
lemma z568 : Bound 290816 21054337 := grow z567
lemma z569 : Bound 291328 21010651 := grow z568
lemma z570 : Bound 291840 20013527 := grow z569
lemma z571 : Bound 292352 19749359 := grow z570
lemma z572 : Bound 292864 20078571 := grow z571
lemma z573 : Bound 293376 19618684 := grow z572
lemma z574 : Bound 293888 19353825 := grow z573
lemma z575 : Bound 294400 19014510 := grow z574
lemma z576 : Bound 294912 19205441 := grow z575
lemma z577 : Bound 295424 19587182 := grow z576
lemma z578 : Bound 295936 19899783 := grow z577
lemma z579 : Bound 296448 19610127 := grow z578
lemma z580 : Bound 296960 19572495 := grow z579
lemma z581 : Bound 297472 19664356 := grow z580
lemma z582 : Bound 297984 19590407 := grow z581
lemma z583 : Bound 298496 19455693 := grow z582
lemma z584 : Bound 299008 18802522 := grow z583
lemma z585 : Bound 299520 19066089 := grow z584
lemma z586 : Bound 300032 19449154 := grow z585
lemma z587 : Bound 300544 19132112 := grow z586
lemma z588 : Bound 301056 18569218 := grow z587
lemma z589 : Bound 301568 17835983 := grow z588
lemma z590 : Bound 302080 17999140 := grow z589
lemma z591 : Bound 302592 18757169 := grow z590
lemma z592 : Bound 303104 18892609 := grow z591
lemma z593 : Bound 303616 18518676 := grow z592
lemma z594 : Bound 304128 18752415 := grow z593
lemma z595 : Bound 304640 18204232 := grow z594
lemma z596 : Bound 305152 18440455 := grow z595
lemma z597 : Bound 305664 17904472 := grow z596
lemma z598 : Bound 306176 17860320 := grow z597
lemma z599 : Bound 306688 17887528 := grow z598
lemma z600 : Bound 307200 18052353 := grow z599
lemma z601 : Bound 307712 18342981 := grow z600
lemma z602 : Bound 308224 18553073 := grow z601
lemma z603 : Bound 308736 17991114 := grow z602
lemma z604 : Bound 309248 18060075 := grow z603
lemma z605 : Bound 309760 18267587 := grow z604
lemma z606 : Bound 310272 18207570 := grow z605
lemma z607 : Bound 310784 18400630 := grow z606
lemma z608 : Bound 311296 19190204 := grow z607
lemma z609 : Bound 311808 19744443 := grow z608
lemma z610 : Bound 312320 19093523 := grow z609
lemma z611 : Bound 312832 19483304 := grow z610
lemma z612 : Bound 313344 20491277 := grow z611
lemma z613 : Bound 313856 20503145 := grow z612
lemma z614 : Bound 314368 21442929 := grow z613
lemma z615 : Bound 314880 21022256 := grow z614
lemma z616 : Bound 315392 22139353 := grow z615
lemma z617 : Bound 315904 21795095 := grow z616
lemma z618 : Bound 316416 21549177 := grow z617
lemma z619 : Bound 316928 21489902 := grow z618
lemma z620 : Bound 317440 20940658 := grow z619
lemma z621 : Bound 317952 20704865 := grow z620
lemma z622 : Bound 318464 20507876 := grow z621
lemma z623 : Bound 318976 20159432 := grow z622
lemma z624 : Bound 319488 20825529 := grow z623
lemma z625 : Bound 320000 21523677 := grow z624
lemma z626 : Bound 320512 21149461 := grow z625
lemma z627 : Bound 321024 21291231 := grow z626
lemma z628 : Bound 321536 21549153 := grow z627
lemma z629 : Bound 322048 21502295 := grow z628
lemma z630 : Bound 322560 20865559 := grow z629
lemma z631 : Bound 323072 21331641 := grow z630
lemma z632 : Bound 323584 20856074 := grow z631
lemma z633 : Bound 324096 21353268 := grow z632
lemma z634 : Bound 324608 21642119 := grow z633
lemma z635 : Bound 325120 21150814 := grow z634
lemma z636 : Bound 325632 21354276 := grow z635
lemma z637 : Bound 326144 22199747 := grow z636
lemma z638 : Bound 326656 22017907 := grow z637
lemma z639 : Bound 327168 21724184 := grow z638
lemma z640 : Bound 327680 21390462 := grow z639
lemma z641 : Bound 328192 21216331 := grow z640
lemma z642 : Bound 328704 21777392 := grow z641
lemma z643 : Bound 329216 21667366 := grow z642
lemma z644 : Bound 329728 22006374 := grow z643
lemma z645 : Bound 330240 21574445 := grow z644
lemma z646 : Bound 330752 21581382 := grow z645
lemma z647 : Bound 331264 21597643 := grow z646
lemma z648 : Bound 331776 21930370 := grow z647
lemma z649 : Bound 332288 21790242 := grow z648
lemma z650 : Bound 332800 21816839 := grow z649
lemma z651 : Bound 333312 22295231 := grow z650
lemma z652 : Bound 333824 22517216 := grow z651
lemma z653 : Bound 334336 22868468 := grow z652
lemma z654 : Bound 334848 22493337 := grow z653
lemma z655 : Bound 335360 22571021 := grow z654
lemma z656 : Bound 335872 23036000 := grow z655
lemma z657 : Bound 336384 22697319 := grow z656
lemma z658 : Bound 336896 22320275 := grow z657
lemma z659 : Bound 337408 22405136 := grow z658
lemma z660 : Bound 337920 22373602 := grow z659
lemma z661 : Bound 338432 22311187 := grow z660
lemma z662 : Bound 338944 22859757 := grow z661
lemma z663 : Bound 339456 22708885 := grow z662
lemma z664 : Bound 339968 22152699 := grow z663
lemma z665 : Bound 340480 21803002 := grow z664
lemma z666 : Bound 340992 21629248 := grow z665
lemma z667 : Bound 341504 21994757 := grow z666
lemma z668 : Bound 342016 21764811 := grow z667
lemma z669 : Bound 342528 21860396 := grow z668
lemma z670 : Bound 343040 21960563 := grow z669
lemma z671 : Bound 343552 22264078 := grow z670
lemma z672 : Bound 344064 22120225 := grow z671
lemma z673 : Bound 344576 22333566 := grow z672
lemma z674 : Bound 345088 22250605 := grow z673
lemma z675 : Bound 345600 22911564 := grow z674
lemma z676 : Bound 346112 22566210 := grow z675
lemma z677 : Bound 346624 23145999 := grow z676
lemma z678 : Bound 347136 22946747 := grow z677
lemma z679 : Bound 347648 22706543 := grow z678
lemma z680 : Bound 348160 22471103 := grow z679
lemma z681 : Bound 348672 22687214 := grow z680
lemma z682 : Bound 349184 22583888 := grow z681
lemma z683 : Bound 349696 22590355 := grow z682
lemma z684 : Bound 350208 22055174 := grow z683
lemma z685 : Bound 350720 22188543 := grow z684
lemma z686 : Bound 351232 21948631 := grow z685
lemma z687 : Bound 351744 22388407 := grow z686
lemma z688 : Bound 352256 21971928 := grow z687
lemma z689 : Bound 352768 21556414 := grow z688
lemma z690 : Bound 353280 21526397 := grow z689
lemma z691 : Bound 353792 21160099 := grow z690
lemma z692 : Bound 354304 21453481 := grow z691
lemma z693 : Bound 354816 20980871 := grow z692
lemma z694 : Bound 355328 20866028 := grow z693
lemma z695 : Bound 355840 20641195 := grow z694
lemma z696 : Bound 356352 20071835 := grow z695
lemma z697 : Bound 356864 19831883 := grow z696
lemma z698 : Bound 357376 20700133 := grow z697
lemma z699 : Bound 357888 20370436 := grow z698
lemma z700 : Bound 358400 20323173 := grow z699
lemma z701 : Bound 358912 20308292 := grow z700
lemma z702 : Bound 359424 20816277 := grow z701
lemma z703 : Bound 359936 20656419 := grow z702
lemma z704 : Bound 360448 20771816 := grow z703
lemma z705 : Bound 360960 20197298 := grow z704
lemma z706 : Bound 361472 20495785 := grow z705
lemma z707 : Bound 361984 20034031 := grow z706
lemma z708 : Bound 362496 20109180 := grow z707
lemma z709 : Bound 363008 20363621 := grow z708
lemma z710 : Bound 363520 20226566 := grow z709
lemma z711 : Bound 364032 20718588 := grow z710
lemma z712 : Bound 364544 20281653 := grow z711
lemma z713 : Bound 365056 20182942 := grow z712
lemma z714 : Bound 365568 20617459 := grow z713
lemma z715 : Bound 366080 20136583 := grow z714
lemma z716 : Bound 366592 20155485 := grow z715
lemma z717 : Bound 367104 20648601 := grow z716
lemma z718 : Bound 367616 20493686 := grow z717
lemma z719 : Bound 368128 20357411 := grow z718
lemma z720 : Bound 368640 21122172 := grow z719
lemma z721 : Bound 369152 20615086 := grow z720
lemma z722 : Bound 369664 20668492 := grow z721
lemma z723 : Bound 370176 21127701 := grow z722
lemma z724 : Bound 370688 21292735 := grow z723
lemma z725 : Bound 371200 21005988 := grow z724
lemma z726 : Bound 371712 21033011 := grow z725
lemma z727 : Bound 372224 21799773 := grow z726
lemma z728 : Bound 372736 22581262 := grow z727
lemma z729 : Bound 373248 22769485 := grow z728
lemma z730 : Bound 373760 23149276 := grow z729
lemma z731 : Bound 374272 23368592 := grow z730
lemma z732 : Bound 374784 23087305 := grow z731
lemma z733 : Bound 375296 23478399 := grow z732
lemma z734 : Bound 375808 22855372 := grow z733
lemma z735 : Bound 376320 22611316 := grow z734
lemma z736 : Bound 376832 22497982 := grow z735
lemma z737 : Bound 377344 22310734 := grow z736
lemma z738 : Bound 377856 22086788 := grow z737
lemma z739 : Bound 378368 21998598 := grow z738
lemma z740 : Bound 378880 22456866 := grow z739
lemma z741 : Bound 379392 22709813 := grow z740
lemma z742 : Bound 379904 22104630 := grow z741
lemma z743 : Bound 380416 22042920 := grow z742
lemma z744 : Bound 380928 21980019 := grow z743
lemma z745 : Bound 381440 22275501 := grow z744
lemma z746 : Bound 381952 21960489 := grow z745
lemma z747 : Bound 382464 21871800 := grow z746
lemma z748 : Bound 382976 21745029 := grow z747
lemma z749 : Bound 383488 21924957 := grow z748
lemma z750 : Bound 384000 22097393 := grow z749
lemma z751 : Bound 384512 21604114 := grow z750
lemma z752 : Bound 385024 21685144 := grow z751
lemma z753 : Bound 385536 21061090 := grow z752
lemma z754 : Bound 386048 21157861 := grow z753
lemma z755 : Bound 386560 20864301 := grow z754
lemma z756 : Bound 387072 21039975 := grow z755
lemma z757 : Bound 387584 21126301 := grow z756
lemma z758 : Bound 388096 21266971 := grow z757
lemma z759 : Bound 388608 21643645 := grow z758
lemma z760 : Bound 389120 21387497 := grow z759
lemma z761 : Bound 389632 21114087 := grow z760
lemma z762 : Bound 390144 20925106 := grow z761
lemma z763 : Bound 390656 20649728 := grow z762
lemma z764 : Bound 391168 20278662 := grow z763
lemma z765 : Bound 391680 20383970 := grow z764
lemma z766 : Bound 392192 20140130 := grow z765
lemma z767 : Bound 392704 20591446 := grow z766
lemma z768 : Bound 393216 20442796 := grow z767
lemma z769 : Bound 393728 20389268 := grow z768
lemma z770 : Bound 394240 19951563 := grow z769
lemma z771 : Bound 394752 19671165 := grow z770
lemma z772 : Bound 395264 19708417 := grow z771
lemma z773 : Bound 395776 19754244 := grow z772
lemma z774 : Bound 396288 20278715 := grow z773
lemma z775 : Bound 396800 20094612 := grow z774
lemma z776 : Bound 397312 19692519 := grow z775
lemma z777 : Bound 397824 19515291 := grow z776
lemma z778 : Bound 398336 19576787 := grow z777
lemma z779 : Bound 398848 19244795 := grow z778
lemma z780 : Bound 399360 19682758 := grow z779
lemma z781 : Bound 399872 19927134 := grow z780
lemma z782 : Bound 400384 19541688 := grow z781
lemma z783 : Bound 400896 19392570 := grow z782
lemma z784 : Bound 401408 19998741 := grow z783
lemma z785 : Bound 401920 21104317 := grow z784
lemma z786 : Bound 402432 20559137 := grow z785
lemma z787 : Bound 402944 20042315 := grow z786
lemma z788 : Bound 403456 20533644 := grow z787
lemma z789 : Bound 403968 20720731 := grow z788
lemma z790 : Bound 404480 21014098 := grow z789
lemma z791 : Bound 404992 20738458 := grow z790
lemma z792 : Bound 405504 20890188 := grow z791
lemma z793 : Bound 406016 20886312 := grow z792
lemma z794 : Bound 406528 21204675 := grow z793
lemma z795 : Bound 407040 21533493 := grow z794
lemma z796 : Bound 407552 21477171 := grow z795
lemma z797 : Bound 408064 21255990 := grow z796
lemma z798 : Bound 408576 21082175 := grow z797
lemma z799 : Bound 409088 20842436 := grow z798
lemma z800 : Bound 409600 21233751 := grow z799
lemma z801 : Bound 410112 20849528 := grow z800
lemma z802 : Bound 410624 20603738 := grow z801
lemma z803 : Bound 411136 20399098 := grow z802
lemma z804 : Bound 411648 20090245 := grow z803
lemma z805 : Bound 412160 19805900 := grow z804
lemma z806 : Bound 412672 19699932 := grow z805
lemma z807 : Bound 413184 19767345 := grow z806
lemma z808 : Bound 413696 19672148 := grow z807
lemma z809 : Bound 414208 20137874 := grow z808
lemma z810 : Bound 414720 20371743 := grow z809
lemma z811 : Bound 415232 20196378 := grow z810
lemma z812 : Bound 415744 20150654 := grow z811
lemma z813 : Bound 416256 19808639 := grow z812
lemma z814 : Bound 416768 19888155 := grow z813
lemma z815 : Bound 417280 19837948 := grow z814
lemma z816 : Bound 417792 19899360 := grow z815
lemma z817 : Bound 418304 19918207 := grow z816
lemma z818 : Bound 418816 19915147 := grow z817
lemma z819 : Bound 419328 19491186 := grow z818
lemma z820 : Bound 419840 19641435 := grow z819
lemma z821 : Bound 420352 19332982 := grow z820
lemma z822 : Bound 420864 19306696 := grow z821
lemma z823 : Bound 421376 19108526 := grow z822
lemma z824 : Bound 421888 18874853 := grow z823
lemma z825 : Bound 422400 18545767 := grow z824
lemma z826 : Bound 422912 18972580 := grow z825
lemma z827 : Bound 423424 19629828 := grow z826
lemma z828 : Bound 423936 19379011 := grow z827
lemma z829 : Bound 424448 19381724 := grow z828
lemma z830 : Bound 424960 19781898 := grow z829
lemma z831 : Bound 425472 19742701 := grow z830
lemma z832 : Bound 425984 19480550 := grow z831
lemma z833 : Bound 426496 19742760 := grow z832
lemma z834 : Bound 427008 20087683 := grow z833
lemma z835 : Bound 427520 20238569 := grow z834
lemma z836 : Bound 428032 20381234 := grow z835
lemma z837 : Bound 428544 19889490 := grow z836
lemma z838 : Bound 429056 19865234 := grow z837
lemma z839 : Bound 429568 19550616 := grow z838
lemma z840 : Bound 430080 19742002 := grow z839
lemma z841 : Bound 430592 19311463 := grow z840
lemma z842 : Bound 431104 19412143 := grow z841
lemma z843 : Bound 431616 19010046 := grow z842
lemma z844 : Bound 432128 18799945 := grow z843
lemma z845 : Bound 432640 19007087 := grow z844
lemma z846 : Bound 433152 18512829 := grow z845
lemma z847 : Bound 433664 18302958 := grow z846
lemma z848 : Bound 434176 18537303 := grow z847
lemma z849 : Bound 434688 18272342 := grow z848
lemma z850 : Bound 435200 18461371 := grow z849
lemma z851 : Bound 435712 18560364 := grow z850
lemma z852 : Bound 436224 18253897 := grow z851
lemma z853 : Bound 436736 18530668 := grow z852
lemma z854 : Bound 437248 18727922 := grow z853
lemma z855 : Bound 437760 18421705 := grow z854
lemma z856 : Bound 438272 17949257 := grow z855
lemma z857 : Bound 438784 18092008 := grow z856
lemma z858 : Bound 439296 18295806 := grow z857
lemma z859 : Bound 439808 18122140 := grow z858
lemma z860 : Bound 440320 17916450 := grow z859
lemma z861 : Bound 440832 17719437 := grow z860
lemma z862 : Bound 441344 18242246 := grow z861
lemma z863 : Bound 441856 18264220 := grow z862
lemma z864 : Bound 442368 18116465 := grow z863
lemma z865 : Bound 442880 17983078 := grow z864
lemma z866 : Bound 443392 17502185 := grow z865
lemma z867 : Bound 443904 17255279 := grow z866
lemma z868 : Bound 444416 17188609 := grow z867
lemma z869 : Bound 444928 16978162 := grow z868
lemma z870 : Bound 445440 17215498 := grow z869
lemma z871 : Bound 445952 16700220 := grow z870
lemma z872 : Bound 446464 16466280 := grow z871
lemma z873 : Bound 446976 16514923 := grow z872
lemma z874 : Bound 447488 16597430 := grow z873
lemma z875 : Bound 448000 16498565 := grow z874
lemma z876 : Bound 448512 16487196 := grow z875
lemma z877 : Bound 449024 16429099 := grow z876
lemma z878 : Bound 449536 16611140 := grow z877
lemma z879 : Bound 450048 17005554 := grow z878
lemma z880 : Bound 450560 16804701 := grow z879
lemma z881 : Bound 451072 16934342 := grow z880
lemma z882 : Bound 451584 17506033 := grow z881
lemma z883 : Bound 452096 17583134 := grow z882
lemma z884 : Bound 452608 17390531 := grow z883
lemma z885 : Bound 453120 17534714 := grow z884
lemma z886 : Bound 453632 17266136 := grow z885
lemma z887 : Bound 454144 17467102 := grow z886
lemma z888 : Bound 454656 17401865 := grow z887
lemma z889 : Bound 455168 17038504 := grow z888
lemma z890 : Bound 455680 17497666 := grow z889
lemma z891 : Bound 456192 17686369 := grow z890
lemma z892 : Bound 456704 18385803 := grow z891
lemma z893 : Bound 457216 18275767 := grow z892
lemma z894 : Bound 457728 18320671 := grow z893
lemma z895 : Bound 458240 18366379 := grow z894
lemma z896 : Bound 458752 18592992 := grow z895
lemma z897 : Bound 459264 18608291 := grow z896
lemma z898 : Bound 459776 18461367 := grow z897
lemma z899 : Bound 460288 18584298 := grow z898
lemma z900 : Bound 460800 18584069 := grow z899
lemma z901 : Bound 461312 18306363 := grow z900
lemma z902 : Bound 461824 18248216 := grow z901
lemma z903 : Bound 462336 17714989 := grow z902
lemma z904 : Bound 462848 17483399 := grow z903
lemma z905 : Bound 463360 17428008 := grow z904
lemma z906 : Bound 463872 17680229 := grow z905
lemma z907 : Bound 464384 18472034 := grow z906
lemma z908 : Bound 464896 18265588 := grow z907
lemma z909 : Bound 465408 18345324 := grow z908
lemma z910 : Bound 465920 18546514 := grow z909
lemma z911 : Bound 466432 18270867 := grow z910
lemma z912 : Bound 466944 18583006 := grow z911
lemma z913 : Bound 467456 18177162 := grow z912
lemma z914 : Bound 467968 18128587 := grow z913
lemma z915 : Bound 468480 18383317 := grow z914
lemma z916 : Bound 468992 18519364 := grow z915
lemma z917 : Bound 469504 18453187 := grow z916
lemma z918 : Bound 470016 18422408 := grow z917
lemma z919 : Bound 470528 18315772 := grow z918
lemma z920 : Bound 471040 18455909 := grow z919
lemma z921 : Bound 471552 18440415 := grow z920
lemma z922 : Bound 472064 18310301 := grow z921
lemma z923 : Bound 472576 18157029 := grow z922
lemma z924 : Bound 473088 18182172 := grow z923
lemma z925 : Bound 473600 18390234 := grow z924
lemma z926 : Bound 474112 18707603 := grow z925
lemma z927 : Bound 474624 19318168 := grow z926
lemma z928 : Bound 475136 19698120 := grow z927
lemma z929 : Bound 475648 19521472 := grow z928
lemma z930 : Bound 476160 19542751 := grow z929
lemma z931 : Bound 476672 19425826 := grow z930
lemma z932 : Bound 477184 19528842 := grow z931
lemma z933 : Bound 477696 19776582 := grow z932
lemma z934 : Bound 478208 19922035 := grow z933
lemma z935 : Bound 478720 20256566 := grow z934
lemma z936 : Bound 479232 20544728 := grow z935
lemma z937 : Bound 479744 20625215 := grow z936
lemma z938 : Bound 480256 21164108 := grow z937
lemma z939 : Bound 480768 21241810 := grow z938
lemma z940 : Bound 481280 21102601 := grow z939
lemma z941 : Bound 481792 20809443 := grow z940
lemma z942 : Bound 482304 20914394 := grow z941
lemma z943 : Bound 482816 21052142 := grow z942
lemma z944 : Bound 483328 21121507 := grow z943
lemma z945 : Bound 483840 21690697 := grow z944
lemma z946 : Bound 484352 21616965 := grow z945
lemma z947 : Bound 484864 21606371 := grow z946
lemma z948 : Bound 485376 21599026 := grow z947
lemma z949 : Bound 485888 21178858 := grow z948
lemma z950 : Bound 486400 20939847 := grow z949
lemma z951 : Bound 486912 21255830 := grow z950
lemma z952 : Bound 487424 21395687 := grow z951
lemma z953 : Bound 487936 21851517 := grow z952
lemma z954 : Bound 488448 21597406 := grow z953
lemma z955 : Bound 488960 21760422 := grow z954
lemma z956 : Bound 489472 21810667 := grow z955
lemma z957 : Bound 489984 21959662 := grow z956
lemma z958 : Bound 490496 22180541 := grow z957
lemma z959 : Bound 491008 22093538 := grow z958
lemma z960 : Bound 491520 22581376 := grow z959
lemma z961 : Bound 492032 22885391 := grow z960
lemma z962 : Bound 492544 23103561 := grow z961
lemma z963 : Bound 493056 22908163 := grow z962
lemma z964 : Bound 493568 22786128 := grow z963
lemma z965 : Bound 494080 23142789 := grow z964
lemma z966 : Bound 494592 23218247 := grow z965
lemma z967 : Bound 495104 23308040 := grow z966
lemma z968 : Bound 495616 23185485 := grow z967
lemma z969 : Bound 496128 23657393 := grow z968
lemma z970 : Bound 496640 23703965 := grow z969
lemma z971 : Bound 497152 23795417 := grow z970
lemma z972 : Bound 497664 23733227 := grow z971
lemma z973 : Bound 498176 23331264 := grow z972
lemma z974 : Bound 498688 23151543 := grow z973
lemma z975 : Bound 499200 22813261 := grow z974
lemma z976 : Bound 499712 22897069 := grow z975
lemma z977 : Bound 500224 22694906 := grow z976
lemma z978 : Bound 500736 22714197 := grow z977
lemma z979 : Bound 501248 22648684 := grow z978
lemma z980 : Bound 501760 22288384 := grow z979
lemma z981 : Bound 502272 22207437 := grow z980
lemma z982 : Bound 502784 22267261 := grow z981
lemma z983 : Bound 503296 22149862 := grow z982
lemma z984 : Bound 503808 22094898 := grow z983
lemma z985 : Bound 504320 21545636 := grow z984
lemma z986 : Bound 504832 21462972 := grow z985
lemma z987 : Bound 505344 21975893 := grow z986
lemma z988 : Bound 505856 22087312 := grow z987
lemma z989 : Bound 506368 21571450 := grow z988
lemma z990 : Bound 506880 21612652 := grow z989
lemma z991 : Bound 507392 21835645 := grow z990
lemma z992 : Bound 507904 21974922 := grow z991
lemma z993 : Bound 508416 21622366 := grow z992
lemma z994 : Bound 508928 21413089 := grow z993
lemma z995 : Bound 509440 21573061 := grow z994
lemma z996 : Bound 509952 20902143 := grow z995
lemma z997 : Bound 510464 21214344 := grow z996
lemma z998 : Bound 510976 21007571 := grow z997
lemma z999 : Bound 511488 21298184 := grow z998
lemma z1000 : Bound 512000 21054465 := grow z999
lemma z1001 : Bound 512512 21325913 := grow z1000
lemma z1002 : Bound 513024 21216512 := grow z1001
lemma z1003 : Bound 513536 21376303 := grow z1002
lemma z1004 : Bound 514048 21650373 := grow z1003
lemma z1005 : Bound 514560 21196382 := grow z1004
lemma z1006 : Bound 515072 20995476 := grow z1005
lemma z1007 : Bound 515584 21315246 := grow z1006
lemma z1008 : Bound 516096 21663737 := grow z1007
lemma z1009 : Bound 516608 21943118 := grow z1008
lemma z1010 : Bound 517120 21506388 := grow z1009
lemma z1011 : Bound 517632 21684240 := grow z1010
lemma z1012 : Bound 518144 21538540 := grow z1011
lemma z1013 : Bound 518656 21736073 := grow z1012
lemma z1014 : Bound 519168 21995569 := grow z1013
lemma z1015 : Bound 519680 22333840 := grow z1014
lemma z1016 : Bound 520192 22425749 := grow z1015
lemma z1017 : Bound 520704 22305425 := grow z1016
lemma z1018 : Bound 521216 21994759 := grow z1017
lemma z1019 : Bound 521728 22665946 := grow z1018
lemma z1020 : Bound 522240 22700751 := grow z1019
lemma z1021 : Bound 522752 22675775 := grow z1020
lemma z1022 : Bound 523264 22841818 := grow z1021
lemma z1023 : Bound 523776 22996082 := grow z1022
lemma z1024 : Bound 524288 22911059 := grow z1023

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma prefixes : (∀ x : ℕ, 20 ≤ x → x < 1048576 → mass x ≤ 1/100) ∧
    (∀ y : ℕ, 3000 ≤ y → y < 1048576 → 61/50 ≤ -moment y) := by
  have h := z1024.2.2.2
  exact ⟨fun x hx hu => h.1 x hx (by omega), fun y hy hu => h.2 y hy (by omega)⟩
end CertifiedTotals
end

-- FinalSharp
section
namespace Precise
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Medium.GoldbachSingular

def Scalar : Prop :=
  ∀ x : ℝ, 11815 ≤ x →
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 0.03 / Real.log x

def Admissible (n : ℕ) := 50000 < n ∧ Even n

theorem finite_strict (m : ℕ) (hn : 50000 < 2*m) (he : 2*m ≠ 185074)
    (hD : cutoff (2*m) < 1048576) : 1.104 ≤ value (2*m) := by
  let D := cutoff (2*m)
  have hm : 0 < m := by omega
  have hs : (2*m)^3 < (D+1)^8 := CoreEuler.size_relation m hm
  by_cases h : 103 ≤ D
  · exact Light.finite_band CertifiedTotals.prefixes m D hm h hD hs
  · have hi : 2*m < 234256 := by
      by_contra! h'
      have hl := Nat.pow_le_pow_left h' 3
      have hu := Nat.pow_le_pow_left (show D+1 ≤ 103 by omega) 8
      omega
    exact tiny m hn hi (by change D ≤ 102; omega) he

theorem large_strict (m : ℕ) (hm : 0 < m) (hd : 1048576 ≤ cutoff (2*m))
    (u : MainWeight.Limit (cutoff (2*m))) : 1.104 ≤ value (2*m) := by
  let D := cutoff (2*m)
  have hs : (2*m)^3 < (D+1)^8 := CoreEuler.size_relation m hm
  by_cases hi : 1000000000000000 ≤ D
  · exact (MainWeight.Sharp.transfer_large MainWeight.Short.micro
      GoldbachEuler.goldbach_euler_H4 m D hm hi hs u).le
  · have h : Light.OddRows := CertifiedTotals.prefixes
    have r : OddRows := by
      exact ⟨fun x hx hl => (h.1 x hx (by omega)).trans (by norm_num),
        fun y hy hl => h.2 y hy (by omega)⟩
    exact Medium.GoldbachSingular.Exact.extended MainWeight.Short.micro r m D hm hd
      (lt_of_not_ge hi) hs u

theorem separated (h2 : Scalar) (n : ℕ) (hn : 50000 < n)
    (he : Even n) (h : n ≠ 185074) : 1.104 ≤ value n := by
  obtain ⟨m,rfl⟩ := he
  rw [← two_mul] at hn h ⊢
  by_cases hd : cutoff (2*m) < 1048576
  · exact finite_strict m hn h hd
  apply large_strict m (by omega) (le_of_not_gt hd)
  intro y yl _
  have hb := h2 y yl
  rw [show Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ by ext; simp; omega] at hb
  exact hb

theorem named_point : Admissible 185074 :=
  ⟨by decide, ⟨92537, by decide⟩⟩

def ExactConclusion : Prop :=
  Admissible 185074 ∧ cutoff 185074 = 96 ∧ 185074 = 2 * 37 * 41 * 61 ∧
  (1.10304671613581984720 < value 185074 ∧ value 185074 < 1.10304671613581984722) ∧
  (∀ n, Admissible n → n ≠ 185074 → 1.104 ≤ value n) ∧
  (∀ n, Admissible n → value 185074 ≤ value n ∧ (value n = value 185074 ↔ n = 185074))

theorem conditional_minimum (h2 : Scalar) : ExactConclusion := by
  refine ⟨named_point, at_point.1, at_point.2.1, location,
    fun n hn => separated h2 n hn.1 hn.2, ?_⟩
  intro n hn
  by_cases h : n = 185074
  · subst n
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have hlt : value 185074 < value n :=
      lt_of_lt_of_le (lt_trans location.2 (by norm_num : (1.10304671613581984722:ℝ) < 1.104))
        (separated h2 n hn.1 hn.2 h)
    exact ⟨hlt.le, iff_of_false (ne_of_gt hlt) h⟩

theorem site_lower_bound (h2 : Scalar) (n : ℕ) (hn : 50000 < n) (he : Even n) : 1 < value n :=
  lt_of_lt_of_le (lt_trans (by norm_num : (1:ℝ) < 1.10304671613581984720) location.1)
    ((conditional_minimum h2).2.2.2.2.2 n ⟨hn, he⟩).1

theorem gap {n : ℕ} (h : 1.104 ≤ value n) :
    0.00095328386418015278 < value n - value 185074 := by
  linarith only [location.2,h]

theorem unique_of_bound (F : ℕ → Prop) (ha : F 185074)
    (hs : ∀ n, F n → n ≠ 185074 → 1.104 ≤ value n) :
    ∃! n, F n ∧ ∀ k, F k → value n ≤ value k := by
  have strict (k : ℕ) (hk : F k) (hne : k ≠ 185074) : value 185074 < value k := by
    linarith only [gap (hs k hk hne)]
  refine ⟨185074, ⟨ha, ?_⟩, ?_⟩
  · intro k hk
    by_cases e : k = 185074
    · subst k
      exact le_rfl
    · exact (strict k hk e).le
  · intro k hk
    by_contra hne
    exact (not_le_of_gt (strict k hk.1 hne)) (hk.2 185074 ha)

theorem finite_unique :
    ∃! n, (Admissible n ∧ cutoff n < 1048576) ∧
      ∀ k, (Admissible k ∧ cutoff k < 1048576) → value n ≤ value k := by
  apply unique_of_bound (fun n => Admissible n ∧ cutoff n < 1048576)
  · exact ⟨named_point, by rw [at_point.1]; decide⟩
  · rintro _ ⟨⟨hn,⟨m,rfl⟩⟩,hd⟩ he
    rw [← two_mul] at hn hd he ⊢
    exact finite_strict m hn he hd

theorem conditional_unique (h2 : Scalar) :
    ∃! n, Admissible n ∧ ∀ k, Admissible k → value n ≤ value k :=
  unique_of_bound Admissible named_point (fun n hn => separated h2 n hn.1 hn.2)

end Precise
end

-- VerifySite
section
namespace Precise

theorem scalar_matches : Scalar = OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H2 := rfl
theorem goal_matches : (∀ n : ℕ, 50000 < n → Even n → 1 < value n) =
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := rfl

theorem finite_branch : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H1 := by
  rintro _ hn ⟨m, rfl⟩
  rw [← two_mul] at hn ⊢
  intro D hd
  change 1 < value (2*m)
  by_cases h : 2*m = 185074
  · rw [h]
    exact lt_trans (by norm_num : (1:ℝ) < 1.10304671613581984720) location.1
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 1.104) (finite_strict m hn h hd)

theorem transfer_branch : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H3 := by
  rintro _ hn ⟨m,rfl⟩
  rw [← two_mul] at hn ⊢
  intro D hd h
  have u : MainWeight.Limit D := by
    intro y yl yu
    have hb := h y yl yu
    rw [show Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ by ext; simp; omega] at hb
    exact hb
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 1.104) (large_strict m (by omega) hd u)

theorem conditional_site (h : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H2) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 :=
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.main finite_branch h transfer_branch

end Precise
end

namespace Precise

def FiniteAdmissible (n : ℕ) : Prop := Admissible n ∧ cutoff n < 1048576

def FiniteConclusion : Prop :=
  FiniteAdmissible 185074 ∧ cutoff 185074 = 96 ∧ 185074 = 2 * 37 * 41 * 61 ∧
  (1.10304671613581984720 < value 185074 ∧ value 185074 < 1.10304671613581984722) ∧
  (∀ n, FiniteAdmissible n → n ≠ 185074 → 1.104 ≤ value n) ∧
  (∀ n, FiniteAdmissible n → value 185074 ≤ value n ∧ (value n = value 185074 ↔ n = 185074))

theorem finite_minimum : FiniteConclusion := by
  have hbound : ∀ n, FiniteAdmissible n → n ≠ 185074 → 1.104 ≤ value n := by
    intro n h hne
    obtain ⟨⟨hn, ⟨m,rfl⟩⟩,hd⟩ := h
    rw [← two_mul] at hn hne hd ⊢
    exact finite_strict m hn hne hd
  refine ⟨⟨named_point, by rw [at_point.1]; decide⟩, at_point.1, at_point.2.1, location, hbound, ?_⟩
  intro n hn
  by_cases h : n = 185074
  · subst n
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have hlt : value 185074 < value n :=
      lt_of_lt_of_le (lt_trans location.2 (by norm_num : (1.10304671613581984722:ℝ) < 1.104))
        (hbound n hn h)
    exact ⟨hlt.le, iff_of_false (ne_of_gt hlt) h⟩

theorem verified :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H1 ∧ FiniteConclusion ∧
    (∃! n, (Admissible n ∧ cutoff n < 1048576) ∧
      ∀ k, (Admissible k ∧ cutoff k < 1048576) → value n ≤ value k) ∧
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H3 ∧
    (OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H2 →
      OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 ∧ ExactConclusion ∧
      ∃! n, Admissible n ∧ ∀ k, Admissible k → value n ≤ value k) :=
  ⟨finite_branch, finite_minimum, finite_unique, transfer_branch, fun h =>
    ⟨conditional_site h, conditional_minimum h, conditional_unique h⟩⟩

end Precise

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H1 := by
  exact Precise.verified.1
