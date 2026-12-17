import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.MeanInequalities

set_option maxHeartbeats 600000
noncomputable section
namespace Tail
open Real

def encode (r : ℝ) := ⌊200 * √r + 1/2⌋₊
def restore (q : ℕ) : ℝ := ((q:ℝ)/200)^2
def budget (r : ℝ) := 0.0057*(r+1)

theorem quant {r : ℝ} (hr : 0 ≤ r) :
    |restore (encode r) - r| ≤ budget r := by
  have h := Nat.floor_le (show 0 ≤ 200*√r+1/2 by positivity)
  have h' := Nat.lt_floor_add_one (200*√r+1/2)
  set q : ℝ := (encode r:ℝ)
  have l : -1/400 ≤ q/200-√r := by unfold q encode; linarith
  have u : q/200-√r ≤ 1/400 := by unfold q encode; linarith
  have q0 : 0 ≤ q := by unfold q; positivity
  have nn : 0 ≤ q/200+√r := by positivity
  have t : (1/400)*(q/200+√r) ≤ budget r := by
    unfold budget
    nlinarith [Real.sq_sqrt hr, sq_nonneg (√r-1)]
  change |(q/200)^2-r| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [Real.sq_sqrt hr, mul_le_mul_of_nonneg_right l nn,
    mul_le_mul_of_nonneg_right u nn]

theorem capacity {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 99980) : encode r < 65536 := by
  have b : √r ≤ 317 := by nlinarith [Real.sq_sqrt hr]
  have hq : (encode r:ℝ) < 65536 :=
    lt_of_le_of_lt (Nat.floor_le (show 0 ≤ 200*√r+1/2 by positivity)) (by linarith)
  exact_mod_cast hq

-- Chord for an arbitrary real fractional exponent. Both sides follow from AM-GM.
theorem chord (w t : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (1-t)+t*w-w^t ∧ 4*w*((1-t)+t*w-w^t) ≤ (1-w)^2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht') ht
    (show (0:ℝ) ≤ 1 by norm_num) hw.le (by ring)
  rw [Real.one_rpow, one_mul, mul_one] at h
  refine ⟨sub_nonneg.mpr h, ?_⟩
  have b := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht') ht
    hw.le (show (0:ℝ) ≤ 1 by norm_num) (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at b
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ w^t by positivity)
  rw [← Real.rpow_add hw, show t+(1-t)=1 by ring, Real.rpow_one] at c
  have hh : w ≤ 1 → 4*w*((1-t)+t*w-w^t) ≤ (1-w)^2 := by
    intro le
    have d : 0 ≤ (1-t)*w+t-w := by nlinarith
    linarith [mul_nonneg d (sub_nonneg.mpr h), sq_nonneg ((1-2*t)*(1-w))]
  exact hh hw1

def mix (t a b : ℝ) := (1-t)*a + t*b

theorem interpolate {t a b u v y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : |u-a| ≤ 0.021*(a+5)) (hb : |v-b| ≤ 0.021*(b+5))
    (hc : 0 ≤ mix t a b - y) (hd : mix t a b - y ≤ 0.0045*(y+5)) :
    |mix t u v - y| ≤ 0.0255945*(y+5) := by
  obtain ⟨la,ua⟩ := abs_le.mp ha
  obtain ⟨lb,ub⟩ := abs_le.mp hb
  have ht0 := sub_nonneg.mpr ht'
  have yp : 0 ≤ y+5 := by linarith
  unfold mix at *
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left la ht0, mul_le_mul_of_nonneg_left lb ht]
  · linarith [mul_le_mul_of_nonneg_left ua ht0, mul_le_mul_of_nonneg_left ub ht]

theorem prob {r h v : ℝ} (hr : 0 ≤ r) (hh : 20 ≤ h)
    (he : |v-r| ≤ 0.0255945*(r+5)) :
    |max 0 v/(h+max 0 v) - r/(h+r)| ≤ 0.00876 := by
  have hv : 0 ≤ max 0 v := le_max_left _ _
  have e : |max 0 v - r| ≤ 0.0255945*(r+5) := by
    rcases le_total 0 v with h'|h'
    · rwa [max_eq_right h']
    · rw [max_eq_left h', abs_le]; constructor <;> linarith [(abs_le.mp he).1]
  have ph : 0 < h := by linarith
  have pr : 0 < h+r := by linarith
  have pv : 0 < h+max 0 v := by linarith
  have h1 : h*|max 0 v - r| ≤ 0.0085315*(h+r)^2 := by
    linarith [mul_le_mul_of_nonneg_left e ph.le, sq_nonneg (r-h/2),
      mul_nonneg ph.le (sub_nonneg.mpr hh)]
  have h2 : 0.9744055*(h+r) ≤ h+max 0 v := by linarith [(abs_le.mp e).1]
  have h3 : h*|max 0 v - r| ≤ 0.00876*((h+max 0 v)*(h+r)) := by
    linarith [mul_le_mul_of_nonneg_right h2 pr.le, sq_nonneg (h+r)]
  rw [show max 0 v/(h+max 0 v) - r/(h+r) =
    h*(max 0 v-r)/((h+max 0 v)*(h+r)) by field_simp; ring,
    abs_div, abs_mul, abs_of_pos ph, abs_of_pos (mul_pos pv pr)]
  exact (div_le_iff₀ (mul_pos pv pr)).mpr h3

#print axioms quant
#print axioms capacity
#print axioms chord
#print axioms interpolate
#print axioms prob

open Finset
variable {I J : Type} [Fintype I] [Fintype J]

theorem node (c : J → ℝ) (x : J → I → ℝ) (y : I → ℝ) (v : J → ℝ)
    (card : Fintype.card I = 99980)
    (hn : ∀ j, |v j - ∑ i, x j i| ≤ budget (∑ i, x j i))
    (cert : ∀ i, |(∑ j, c j*x j i)-y i| +
      (∑ j, |c j| * (0.0057*(x j i+1/99980))) ≤ 0.021*(y i+5/99980)) :
    |(∑ j, c j*v j) - ∑ i, y i| ≤ 0.021*((∑ i, y i)+5) := by
  let r := fun j => ∑ i, x j i
  have hc : (∑ i, |(∑ j, c j*x j i)-y i|) +
      (∑ j, |c j| * budget (r j)) ≤ 0.021*((∑ i, y i)+5) := by
    have h := sum_le_sum (s:=univ) (fun i _ => cert i)
    rw [sum_add_distrib, sum_comm (f:=fun i j => |c j| * (0.0057*(x j i+1/99980)))] at h
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, card, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    norm_num at h
    unfold budget r
    norm_num
    exact h
  have h1 : |(∑ j, c j*v j) - ∑ j, c j*r j| ≤ ∑ j, |c j| * budget (r j) := by
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro j _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hn j) (abs_nonneg _)
  have h2 : |(∑ j, c j*r j) - ∑ i, y i| ≤ ∑ i, |(∑ j, c j*x j i)-y i| := by
    unfold r
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  exact le_trans (abs_sub_le _ (∑ j, c j*r j) _) (by linarith)

lemma tangent32 (r : ℝ) (hr : 0 ≤ r) :
    2400*r - 278 ≤ (1+r)^32 := by
  have h2 := sq_nonneg ((1+r)-1.15)
  have h4 := sq_nonneg ((1+r)^2-1.15^2)
  have h8 := sq_nonneg ((1+r)^4-1.15^4)
  have h16 := sq_nonneg ((1+r)^8-1.15^8)
  have h32 := sq_nonneg ((1+r)^16-1.15^16)
  linarith

lemma reciprocal (r : ℝ) (hr : 0 ≤ r) :
    r^2 ≤ 0.018 + 0.0000009*(1+r)^65 := by
  rcases le_total r 0.13 with h|h
  · nlinarith [show 0 ≤ (1+r)^65 by positivity]
  have hz : 0 ≤ 2400*r-278 := by linarith
  have hh := pow_le_pow_left₀ hz (tangent32 r hr) 2
  rw [← pow_mul, show 32*2 = (64:ℕ) by decide] at hh
  have h65 : (1+r)^64 ≤ (1+r)^65 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [hh, h65, sq_nonneg (5230*r - 750.6)]

theorem chord_poly {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) :
    w^63*(1-w)^2 ≤ 0.018*(w^65+1/20000) := by
  have e := reciprocal ((1-w)/w) (by exact div_nonneg (by linarith) hw.le)
  rw [show 1+(1-w)/w=1/w by field_simp; ring, div_pow, div_pow, one_pow] at e
  field_simp at e
  linarith

theorem power_chord {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (n : ℕ)
    (cert : w^63*(1-w)^2 ≤ 0.018*(w^65+1/20000)) :
    0 ≤ mix t (w^(64+n)) (w^(64+n+1)) - w^(64+n)*w^t ∧
    mix t (w^(64+n)) (w^(64+n+1)) - w^(64+n)*w^t ≤
      0.0045*(w^(64+n)*w^t + 5/99980) := by
  have h := chord w t hw hw' ht ht'
  have he : mix t (w^(64+n)) (w^(64+n+1)) - w^(64+n)*w^t =
      w^(64+n)*((1-t)+t*w-w^t) := by unfold mix; rw [pow_succ]; ring
  rw [he]
  refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ w^63 by positivity)
  have h2 : w^64*((1-t)+t*w-w^t) ≤ 0.0045*(w^65+1/20000) := by
    linarith
  have l : w ≤ w^t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hw hw' ht'
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ w^n by positivity)
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ w^64*w^n by positivity),
    pow_le_one₀ hw.le hw' (n:=n)]

def Y (w : I → ℝ) (n : ℕ) (t : ℝ) := ∑ i, w i^(64+n)*w i^t
def supported (w : I → ℝ) (n : ℕ) (c : J → ℝ) (e : J → ℕ) : Prop :=
  ∀ i, |(∑ j, c j*w i^(e j))-w i^(64+n)| +
    (∑ j, |c j| * (0.0057*(w i^(e j)+1/99980))) ≤ 0.021*(w i^(64+n)+5/99980)

theorem upper (w : I → ℝ) (v c d : J → ℝ) (e : J → ℕ) (n : ℕ) (t h : ℝ)
    (card : Fintype.card I = 99980) (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 20 ≤ h)
    (noise : ∀ j, |v j - ∑ i, w i^(e j)| ≤ budget (∑ i, w i^(e j)))
    (left : supported w n c e) (right : supported w (n+1) d e) :
    let z := max 0 (mix t (∑ j, c j*v j) (∑ j, d j*v j))
    |z/(h+z) - Y w n t/(h+Y w n t)| ≤ 0.00876 := by
  have ha := node c (fun j i => w i^(e j)) (fun i => w i^(64+n)) v card noise left
  have hb := node d (fun j i => w i^(e j)) (fun i => w i^(64+(n+1))) v card noise right
  have p := fun i => power_chord (hw i) (hw' i) ht ht' n (chord_poly (hw i) (hw' i))
  have lo := sum_nonneg (s:=univ) (fun i _ => (p i).1)
  have hi := sum_le_sum (s:=univ) (fun i _ => (p i).2)
  simp only [mix, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, card, nsmul_eq_mul, Nat.cast_ofNat] at lo hi
  norm_num at hi
  have hy : 0 ≤ Y w n t := by
    unfold Y
    exact sum_nonneg (fun i _ => by have := hw i; positivity)
  apply prob hy hh
  apply interpolate ht ht' ha hb
  · exact lo
  · unfold mix Y
    norm_num
    exact hi

#print axioms node
#print axioms chord_poly
#print axioms power_chord
#print axioms upper

theorem sqrt_upper (w : I → ℝ) (c d : J → ℝ) (e : J → ℕ) (n : ℕ) (t h : ℝ)
    (card : Fintype.card I = 99980) (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 20 ≤ h)
    (left : supported w n c e) (right : supported w (n+1) d e) :
    let v := fun j => restore (encode (∑ i, w i^(e j)))
    let z := max 0 (mix t (∑ j, c j*v j) (∑ j, d j*v j))
    |z/(h+z) - Y w n t/(h+Y w n t)| ≤ 0.00876 := by
  apply upper w _ c d e n t h card hw hw' ht ht' hh _ left right
  intro j
  apply quant
  apply sum_nonneg
  intro i _
  exact pow_nonneg (hw i).le _

theorem compact_noise {r v : ℝ} (hr : 0 ≤ r)
    (hl : r+1 ≤ 1.0057*(v+1)) (hu : v+1 ≤ 1.0057*(r+1)) :
    |v-r| ≤ budget r := by
  unfold budget
  rw [abs_le]
  constructor <;> linarith

theorem tv (p q : ℝ) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) :
    (|p-q| + ∑ i, |(1-p)*u i - (1-q)*u i|)/2 = |p-q| := by
  have he (i : I) : |(1-p)*u i - (1-q)*u i| = |p-q| * u i := by
    rw [← sub_mul, show (1-p)-(1-q) = -(p-q) by ring, abs_mul, abs_neg, abs_of_nonneg (hu i)]
  simp_rw [he]
  rw [← mul_sum, hs]
  ring

#print axioms sqrt_upper
#print axioms compact_noise
#print axioms tv

theorem coordinate {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    ∃ n : ℕ, ∃ t : ℝ, n ≤ 63 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ∀ x : ℝ, exp (s*x) = exp (x/128)^(64+n) * exp (x/128)^t := by
  let n := min 63 ⌊128*s-64⌋₊
  have h : 0 ≤ 128*s-64 := by linarith
  have lo : (n:ℝ) ≤ 128*s-64 := by
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le h)
  have hi : 128*s-64 ≤ (n:ℝ)+1 := by
    unfold n
    rw [Nat.cast_min, ← min_add_add_right]
    apply le_min
    · push_cast; linarith
    · exact (Nat.lt_floor_add_one _).le
  refine ⟨n,128*s-64-n,min_le_left _ _,by linarith, by linarith,?_⟩
  intro x
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  push_cast
  congr 1
  ring

lemma project {l u y z a r : ℝ} (yl : l ≤ y) (yu : y ≤ u)
    (left : u-r ≤ z) (right : z ≤ l+r) :
    |max (u-r) (min (l+r) a) - y| ≤ r := by
  rw [abs_le]
  have p : u-r ≤ max (u-r) (min (l+r) a) := le_max_left _ _
  have q : max (u-r) (min (l+r) a) ≤ l+r := max_le (by linarith) (min_le_left _ _)
  constructor <;> linarith

#print axioms coordinate
#print axioms project

-- Power series in increasing degree, evaluated by Horner's rule.
def horner (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::l => a + t * horner t l

def passes (b : ℝ) : List ℝ → Prop
  | [] => 0 ≤ b
  | a::l => 0 ≤ b ∧ passes (b+a) l

lemma prefix_ok {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (l : List ℝ) (b : ℝ) (ok : passes b l) :
    0 ≤ b + t * horner t l := by
  induction l generalizing b with
  | nil => simpa [horner] using (show 0 ≤ b from ok)
  | cons a l ih =>
    rw [passes] at ok
    rw [horner]
    linarith [mul_nonneg ht (ih (b+a) ok.2),
      mul_nonneg (sub_nonneg.mpr ht') ok.1]

theorem positive_poly {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (a : ℝ) (l : List ℝ) (ok : passes a l) :
    0 ≤ horner t (a::l) := prefix_ok ht ht' l a ok
#print axioms positive_poly

-- The table property is checked outside Lean using verify.py and crosscheck.py.
def tableOK (e : J → ℕ) (C : ℕ → J → ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ 64 → ∀ w : ℝ, 0 < w → w ≤ 1 →
    |(∑ j, C n j*w^(e j))-w^(64+n)| +
    (∑ j, |C n j| * (0.0057*(w^(e j)+1/99980))) ≤ 0.021*(w^(64+n)+5/99980)

def scores (e : J → ℕ) (x : I → ℝ) (j : J) :=
  restore (encode (∑ i, exp (((e j:ℝ)/128)*x i)))

theorem continuous (e : J → ℕ) (C : ℕ → J → ℝ) (check : tableOK e C)
    (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (card : Fintype.card I = 99980) :
    ∃ n : ℕ, ∃ t : ℝ, n ≤ 63 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ (x : I → ℝ), (∀ i, x i ≤ 0) → ∀ h : ℝ, 20 ≤ h →
    let z := max 0 (mix t (∑ j, C n j*scores e x j) (∑ j, C (n+1) j*scores e x j))
    let r := ∑ i, exp (s*x i)
    |z/(h+z) - r/(h+r)| ≤ 0.00876 := by
  obtain ⟨n,t,hn,ht,ht',eq⟩ := coordinate hs hs'
  refine ⟨n,t,hn,ht,ht',?_⟩
  intro x hx h hh
  let w := fun i => exp (x i/128)
  have hw : ∀ i, 0 < w i := fun _ => Real.exp_pos _
  have hw' : ∀ i, w i ≤ 1 := fun i => Real.exp_le_one_iff.mpr (by linarith [hx i])
  have a : supported w n (C n) e :=
    fun i => check n (by omega) _ (hw i) (hw' i)
  have b : supported w (n+1) (C (n+1)) e :=
    fun i => check (n+1) (by omega) _ (hw i) (hw' i)
  have val (j : J) (i : I) : exp (((e j:ℝ)/128)*x i) = w i^(e j) := by
    unfold w
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have tr (i : I) : exp (s*x i) = w i^(64+n)*w i^t := eq (x i)
  simp only [scores, val, tr]
  exact sqrt_upper w (C n) (C (n+1)) e n t h card hw hw' ht ht' hh a b
#print axioms continuous
end Tail

