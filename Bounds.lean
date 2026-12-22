import Mathlib.Tactic.FinCases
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

-- Shared query rule. At s = 1 use row 63 with fractional part 1.
def cellIndex (s : ℝ) : ℕ := min 63 ⌊128*s-64⌋₊
def fraction (s : ℝ) : ℝ := 128*s-64-cellIndex s

theorem coordinate_spec {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    cellIndex s ≤ 63 ∧ 0 ≤ fraction s ∧ fraction s ≤ 1 ∧
      ∀ x : ℝ, exp (s*x) = exp (x/128)^(64+cellIndex s) * exp (x/128)^fraction s := by
  unfold fraction cellIndex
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
  refine ⟨min_le_left _ _,by linarith, by linarith,?_⟩
  intro x
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  push_cast
  congr 1
  ring

#print axioms coordinate_spec

theorem coordinate {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    ∃ n : ℕ, ∃ t : ℝ, n ≤ 63 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ∀ x : ℝ, exp (s*x) = exp (x/128)^(64+n) * exp (x/128)^t := by
  exact ⟨cellIndex s, fraction s, coordinate_spec hs hs'⟩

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

-- The generic theorem assumes this row condition. TableReplay discharges it
-- for the published entries. The two Python certificates remain independent.
def tableOK (e : J → ℕ) (C : ℕ → J → ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ 64 → ∀ w : ℝ, 0 < w → w ≤ 1 →
    |(∑ j, C n j*w^(e j))-w^(64+n)| +
    (∑ j, |C n j| * (0.0057*(w^(e j)+1/99980))) ≤ 0.021*(w^(64+n)+5/99980)

def scores (e : J → ℕ) (x : I → ℝ) (j : J) :=
  restore (encode (∑ i, exp (((e j:ℝ)/128)*x i)))

theorem continuous_at (e : J → ℕ) (C : ℕ → J → ℝ) (check : tableOK e C)
    (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (card : Fintype.card I = 99980) :
    let n := cellIndex s
    let t := fraction s
    ∀ (x : I → ℝ), (∀ i, x i ≤ 0) → ∀ h : ℝ, 20 ≤ h →
    let z := max 0 (mix t (∑ j, C n j*scores e x j) (∑ j, C (n+1) j*scores e x j))
    let r := ∑ i, exp (s*x i)
    |z/(h+z) - r/(h+r)| ≤ 0.00876 := by
  obtain ⟨hn,ht,ht',eq⟩ := coordinate_spec hs hs'
  intro n t x hx h hh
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
#print axioms continuous_at

theorem continuous (e : J → ℕ) (C : ℕ → J → ℝ) (check : tableOK e C)
    (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (card : Fintype.card I = 99980) :
    ∃ n : ℕ, ∃ t : ℝ, n ≤ 63 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ (x : I → ℝ), (∀ i, x i ≤ 0) → ∀ h : ℝ, 20 ≤ h →
    let z := max 0 (mix t (∑ j, C n j*scores e x j) (∑ j, C (n+1) j*scores e x j))
    let r := ∑ i, exp (s*x i)
    |z/(h+z) - r/(h+r)| ≤ 0.00876 := by
  have c := coordinate_spec hs hs'
  exact ⟨cellIndex s, fraction s, c.1, c.2.1, c.2.2.1, continuous_at e C check s hs hs' card⟩
#print axioms continuous
end Tail
end

-- A second proof of the row inequalities. No external arithmetic is
-- assumed. The endpoint lists below are hints, verified by the kernel.
namespace TableReplay
set_option maxRecDepth 4500
set_option maxHeartbeats 3000000
open Tail

abbrev Sparse := List (ℤ × ℕ)
noncomputable def val (w : ℝ) : Sparse → ℝ
  | [] => 0
  | (b,n)::l => b * w ^ n + val w l

-- A list of right endpoints in units of 1/65536.
abbrev Ends := List ℕ

def line (m t : ℤ) (n : ℕ) : ℤ :=
  m^n + n * (t-m) * m^(n-1)

def evalAt (m t : ℤ) : Sparse → ℤ
  | [] => 0
  | (v,n)::l =>
    v * (65536:ℤ)^(128-n) * (if v < 0 then t^n else line m t n) + evalAt m t l

def segment (p : Sparse) (a b : ℕ) : Bool :=
  let m := (a+b)/2
  decide (a < b) && decide (0 ≤ evalAt m a p) && decide (0 ≤ evalAt m b p)

def chain (p : Sparse) (a : ℕ) : Ends → Bool
  | [] => a == 65536
  | b::l => segment p a b && chain p b l


-- Powers are convex on the nonnegative axis. Use the tangent at m
-- for positive coefficients and the endpoint chord for negative ones.
noncomputable def lin (m t : ℝ) (n : ℕ) :=
  m^n + (n:ℝ) * (t-m) * m^(n-1)

theorem tangent {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (n : ℕ) :
    lin m x n ≤ x^n := by
  induction n with
  | zero => simp [lin]
  | succ n ih =>
    cases n with
    | zero => simp [lin]
    | succ n =>
      unfold lin at *
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at *
      have h := mul_le_mul_of_nonneg_right ih hx
      have g := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
        (sq_nonneg (x-m))) (pow_nonneg hm n)
      simp only [pow_succ] at h ⊢
      linarith only [h,g]

theorem lin_mix {a b m x u v : ℝ} (huv : u+v = 1) (hx : x = u*a+v*b) (n : ℕ) :
    u * lin m a n + v * lin m b n = lin m x n := by
  unfold lin
  rw [hx, show v = 1-u by linarith]
  ring

theorem term_bound {a b m x u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v = 1) (eq : x = u*a+v*b) (c : ℤ) (n : ℕ) :
    (c:ℝ) * (u * (if c < 0 then a^n else lin m a n) +
             v * (if c < 0 then b^n else lin m b n)) ≤ c*x^n := by
  split_ifs with hc
  · apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast hc.le)
    calc
      x^n = lin x x n := by simp [lin]
      _ = u * lin x a n + v * lin x b n := (lin_mix huv eq n).symm
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (tangent hx ha n) hu)
                          (mul_le_mul_of_nonneg_left (tangent hx hb n) hv)
  · rw [lin_mix huv eq]
    exact mul_le_mul_of_nonneg_left (tangent hm hx n) (by exact_mod_cast le_of_not_gt hc)

theorem segment_bound (p : Sparse) (deg : ∀ q ∈ p, q.2 ≤ 128)
    (a b m : ℕ) (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v = 1) (eq : 65536*w = u*a+v*b) :
    u * evalAt m a p + v * evalAt m b p ≤ (65536:ℝ)^128 * val w p := by
  induction p with
  | nil => simp [evalAt,val]
  | cons pair l ih =>
    obtain ⟨c,n⟩ := pair
    have dn : n ≤ 128 := deg _ (List.mem_cons_self ..)
    have prev := ih (fun q hq => deg q (List.mem_cons_of_mem _ hq))
    have h := term_bound (Nat.cast_nonneg a) (Nat.cast_nonneg b) (Nat.cast_nonneg m)
      (show 0 ≤ 65536*w by positivity) hu hv huv eq c n
    have z := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 65536^(128-n) by positivity)
    rw [mul_pow, show (65536:ℝ)^(128-n)*((c:ℝ)*(65536^n*w^n)) =
      65536^128*(c*w^n) by
        have pp : (65536:ℝ)^(128-n)*65536^n = 65536^128 := by
          rw [← pow_add, Nat.sub_add_cancel dn]
        linear_combination (c:ℝ)*w^n*pp] at z
    rw [evalAt,evalAt,val]
    by_cases hc : c < 0
    · simp only [ite_eq_left hc] at z ⊢
      push_cast
      linarith only [z,prev]
    · simp only [ite_eq_right hc, line, lin] at z ⊢
      push_cast
      linarith only [z,prev]

theorem segment_ok (p : Sparse) (deg : ∀ q ∈ p, q.2 ≤ 128)
    (a b : ℕ) (w : ℝ) (lo : a ≤ 65536*w) (hi : 65536*w ≤ b)
    (h : segment p a b = true) : 0 ≤ val w p := by
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at h
  have hab : (a:ℝ) < b := by exact_mod_cast h.1.1
  have d := sub_pos.mpr hab
  let u := (b-65536*w)/(b-a : ℝ)
  let v := (65536*w-a)/(b-a : ℝ)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hi) d.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr lo) d.le
  have eq : u+v = 1 := by unfold u v; field_simp; ring
  have ex : 65536*w = u*a+v*b := by unfold u v; field_simp; ring
  let m := (a+b)/2
  have ha : 0 ≤ (evalAt m a p : ℝ) := by exact_mod_cast h.1.2
  have hb : 0 ≤ (evalAt m b p : ℝ) := by exact_mod_cast h.2
  have s := segment_bound p deg a b m w u v (by linarith [Nat.cast_nonneg (α:=ℝ) a]) hu hv eq ex
  exact nonneg_of_mul_nonneg_right (le_trans
    (add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)) s) (by norm_num)

theorem chain_ok (p : Sparse) (deg : ∀ q ∈ p, q.2 ≤ 128)
    (a : ℕ) (l : Ends) (w : ℝ) (lo : (a:ℝ) < 65536*w) (hi : w ≤ 1)
    (h : chain p a l = true) : 0 ≤ val w p := by
  induction l generalizing a with
  | nil =>
    simp [chain] at h
    subst a
    norm_num at lo
    linarith
  | cons b l ih =>
    simp only [chain, Bool.and_eq_true] at h
    rcases le_or_gt (65536*w) b with le|ge
    · exact segment_ok p deg a b w lo.le le h.1
    · exact ih b ge h.2


#print axioms tangent
#print axioms segment_bound
#print axioms chain_ok

-- Section 5 with sigma = -s. Scale by 10000 * 10^8 * 99980.
def poly (n : ℕ) (s x y z r : ℤ) : Sparse :=
  [(210*10^8*5 - 57*(|x|+|y|+|z|+|r|),0),
   ((210-s*10000)*10^8*99980,64+n),
   ((s*10000*x-57*|x|)*99980,64),
   ((s*10000*y-57*|y|)*99980,80),
   ((s*10000*z-57*|z|)*99980,112),
   ((s*10000*r-57*|r|)*99980,128)]

-- Pairs of lists for signs +1 and -1. Regenerate with segments.py.
noncomputable def parts : Array (Ends × Ends) := #[
  ([52823, 54222, 55055, 55672, 56175, 56604, 56991, 57352, 57695, 58028, 58353, 58674, 58993, 59310, 59625, 59942, 60259, 60576, 60895, 61214, 61535, 61858, 62183, 62508, 62835, 63164, 63495, 63828, 64163, 64498, 64835, 65174, 65515, 65536],
   [52801, 54199, 55031, 55645, 56146, 56573, 56958, 57317, 57658, 57987, 58308, 58625, 58940, 59253, 59566, 59879, 60192, 60505, 60820, 61135, 61452, 61771, 62090, 62411, 62734, 63059, 63384, 63711, 64040, 64371, 64704, 65039, 65376, 65536]),
  ([52964, 54417, 55307, 55972, 56507, 56964, 57369, 57736, 58075, 58392, 58691, 58976, 59251, 59518, 59781, 60044, 60307, 60574, 60845, 61122, 61407, 61700, 62003, 62314, 62631, 62954, 63277, 63598, 63911, 64210, 64491, 64752, 64993, 65216, 65425, 65536],
   [52897, 54217, 54971, 55509, 55943, 56316, 56651, 56966, 57273, 57580, 57891, 58208, 58533, 58864, 59201, 59542, 59887, 60232, 60575, 60912, 61243, 61564, 61875, 62174, 62461, 62736, 63001, 63258, 63509, 63756, 63999, 64242, 64485, 64730, 64973, 65212, 65441, 65536]),
  ([53105, 54593, 55513, 56194, 56739, 57198, 57595, 57942, 58251, 58530, 58785, 59020, 59243, 59456, 59663, 59868, 60075, 60286, 60505, 60734, 60973, 61226, 61493, 61776, 62073, 62382, 62699, 63020, 63341, 63652, 63947, 64220, 64462, 64674, 64860, 65026, 65178, 65321, 65458, 65536],
   [53002, 54262, 54956, 55434, 55808, 56132, 56421, 56694, 56965, 57244, 57535, 57842, 58165, 58502, 58853, 59214, 59581, 59950, 60315, 60672, 61017, 61346, 61655, 61944, 62211, 62458, 62687, 62900, 63099, 63288, 63471, 63652, 63833, 64016, 64201, 64392, 64587, 64786, 64985, 65180, 65358, 65506, 65536]),
  ([53250, 54762, 55698, 56385, 56931, 57377, 57749, 58065, 58337, 58575, 58787, 58979, 59157, 59324, 59483, 59636, 59789, 59944, 60105, 60274, 60453, 60646, 60853, 61078, 61321, 61582, 61861, 62158, 62467, 62786, 63107, 63422, 63723, 64002, 64248, 64458, 64638, 64790, 64922, 65038, 65142, 65242, 65337, 65434, 65536],
   [53116, 54325, 54969, 55395, 55713, 55977, 56217, 56438, 56657, 56886, 57131, 57396, 57685, 57998, 58333, 58686, 59055, 59434, 59815, 60194, 60563, 60916, 61247, 61554, 61834, 62084, 62306, 62504, 62683, 62847, 62999, 63141, 63276, 63407, 63536, 63667, 63800, 63939, 64084, 64237, 64398, 64567, 64742, 64919, 65094, 65258, 65396, 65502, 65536]),
  ([53398, 54924, 55866, 56552, 57085, 57513, 57862, 58152, 58395, 58601, 58779, 58935, 59073, 59199, 59315, 59425, 59532, 59637, 59742, 59851, 59966, 60089, 60222, 60367, 60528, 60705, 60900, 61115, 61352, 61609, 61886, 62181, 62490, 62807, 63124, 63433, 63726, 63995, 64227, 64423, 64587, 64725, 64840, 64937, 65021, 65095, 65161, 65225, 65288, 65353, 65422, 65499, 65536],
   [53241, 54408, 55012, 55396, 55668, 55880, 56060, 56229, 56388, 56551, 56726, 56921, 57140, 57387, 57664, 57969, 58302, 58657, 59030, 59415, 59804, 60187, 60558, 60911, 61238, 61537, 61801, 62031, 62233, 62409, 62563, 62699, 62821, 62931, 63033, 63127, 63219, 63308, 63395, 63484, 63575, 63670, 63771, 63880, 63997, 64122, 64257, 64402, 64557, 64718, 64883, 65048, 65204, 65337, 65441, 65515, 65536]),
  ([53549, 55079, 56018, 56696, 57214, 57624, 57954, 58224, 58446, 58632, 58788, 58920, 59034, 59132, 59219, 59297, 59369, 59437, 59503, 59568, 59633, 59700, 59769, 59844, 59925, 60016, 60117, 60230, 60357, 60500, 60661, 60842, 61043, 61266, 61511, 61778, 62065, 62366, 62677, 62992, 63301, 63598, 63873, 64113, 64317, 64487, 64627, 64743, 64839, 64919, 64985, 65041, 65089, 65131, 65169, 65207, 65244, 65283, 65324, 65371, 65426, 65491, 65536],
   [53374, 54508, 55082, 55436, 55678, 55854, 55991, 56106, 56212, 56315, 56418, 56531, 56660, 56809, 56984, 57189, 57426, 57697, 58000, 58333, 58690, 59065, 59452, 59841, 60224, 60591, 60938, 61257, 61543, 61793, 62009, 62195, 62355, 62493, 62613, 62717, 62807, 62887, 62959, 63023, 63083, 63139, 63193, 63246, 63299, 63352, 63407, 63466, 63529, 63596, 63669, 63750, 63839, 63938, 64047, 64166, 64297, 64438, 64587, 64744, 64905, 65064, 65212, 65336, 65432, 65498, 65534, 65536]),
  ([53702, 55227, 56157, 56821, 57326, 57722, 58038, 58294, 58504, 58676, 58820, 58940, 59041, 59127, 59201, 59265, 59321, 59371, 59417, 59459, 59501, 59541, 59582, 59625, 59670, 59717, 59768, 59825, 59890, 59963, 60046, 60141, 60250, 60373, 60514, 60673, 60852, 61053, 61276, 61521, 61786, 62071, 62370, 62679, 62990, 63295, 63586, 63855, 64091, 64291, 64459, 64597, 64711, 64805, 64882, 64946, 64998, 65042, 65078, 65109, 65137, 65161, 65185, 65209, 65234, 65261, 65290, 65323, 65362, 65409, 65468, 65536],
   [53514, 54623, 55179, 55517, 55743, 55901, 56019, 56111, 56187, 56257, 56326, 56395, 56470, 56557, 56660, 56785, 56936, 57115, 57328, 57575, 57856, 58169, 58512, 58877, 59256, 59641, 60024, 60395, 60748, 61077, 61376, 61638, 61864, 62058, 62226, 62370, 62494, 62600, 62692, 62770, 62838, 62898, 62952, 63000, 63042, 63080, 63116, 63150, 63184, 63218, 63251, 63286, 63321, 63360, 63401, 63446, 63495, 63550, 63611, 63680, 63757, 63844, 63941, 64048, 64165, 64294, 64433, 64582, 64737, 64896, 65055, 65201, 65325, 65421, 65487, 65525, 65536]),
  ([53855, 55367, 56283, 56933, 57425, 57809, 58115, 58363, 58565, 58733, 58873, 58991, 59091, 59177, 59253, 59321, 59382, 59438, 59492, 59546, 59599, 59654, 59711, 59772, 59839, 59914, 59997, 60090, 60195, 60314, 60449, 60602, 60773, 60964, 61177, 61412, 61667, 61942, 62233, 62534, 62841, 63146, 63441, 63718, 63968, 64183, 64365, 64517, 64643, 64748, 64834, 64906, 64966, 65016, 65060, 65098, 65132, 65164, 65196, 65229, 65264, 65303, 65346, 65397, 65458, 65531, 65536],
   [53661, 54753, 55301, 55635, 55859, 56021, 56145, 56247, 56339, 56430, 56521, 56620, 56735, 56870, 57031, 57222, 57445, 57702, 57993, 58314, 58661, 59026, 59403, 59782, 60155, 60514, 60853, 61166, 61447, 61693, 61905, 62089, 62247, 62385, 62503, 62605, 62695, 62773, 62843, 62905, 62961, 63013, 63061, 63107, 63151, 63195, 63240, 63285, 63332, 63383, 63438, 63497, 63562, 63633, 63712, 63799, 63896, 64003, 64120, 64249, 64388, 64537, 64692, 64853, 65014, 65166, 65298, 65402, 65476, 65521, 65536]),
  ([54008, 55501, 56399, 57035, 57515, 57891, 58191, 58435, 58637, 58805, 58949, 59073, 59183, 59281, 59371, 59457, 59541, 59624, 59707, 59794, 59885, 59984, 60093, 60212, 60345, 60492, 60657, 60840, 61043, 61266, 61509, 61770, 62049, 62340, 62639, 62942, 63239, 63524, 63791, 64029, 64233, 64407, 64554, 64678, 64782, 64870, 64944, 65009, 65067, 65121, 65173, 65224, 65277, 65334, 65397, 65470, 65536],
   [53814, 54896, 55444, 55785, 56023, 56205, 56359, 56503, 56640, 56783, 56940, 57119, 57326, 57563, 57830, 58127, 58452, 58799, 59162, 59531, 59900, 60261, 60606, 60929, 61228, 61496, 61732, 61938, 62118, 62276, 62414, 62536, 62644, 62740, 62828, 62908, 62984, 63056, 63126, 63195, 63264, 63335, 63408, 63485, 63568, 63657, 63754, 63859, 63974, 64099, 64234, 64379, 64532, 64693, 64858, 65021, 65177, 65311, 65417, 65493, 65536]),
  ([54160, 55628, 56506, 57127, 57597, 57967, 58265, 58511, 58717, 58893, 59047, 59185, 59311, 59431, 59546, 59659, 59772, 59889, 60012, 60143, 60284, 60439, 60608, 60793, 60996, 61217, 61456, 61713, 61986, 62271, 62564, 62861, 63154, 63439, 63708, 63955, 64171, 64357, 64517, 64653, 64771, 64873, 64963, 65043, 65119, 65193, 65266, 65341, 65422, 65513, 65536],
   [53971, 55051, 55607, 55963, 56225, 56441, 56640, 56827, 57018, 57223, 57450, 57703, 57982, 58287, 58616, 58961, 59318, 59677, 60034, 60379, 60708, 61017, 61302, 61560, 61788, 61990, 62170, 62330, 62473, 62603, 62721, 62831, 62935, 63035, 63132, 63227, 63324, 63423, 63526, 63633, 63746, 63867, 63998, 64137, 64286, 64443, 64608, 64777, 64948, 65115, 65265, 65389, 65483, 65536]),
  ([54310, 55747, 56603, 57209, 57671, 58037, 58337, 58587, 58802, 58990, 59160, 59318, 59467, 59610, 59751, 59892, 60039, 60192, 60355, 60530, 60717, 60920, 61139, 61374, 61625, 61890, 62167, 62454, 62745, 63036, 63321, 63594, 63849, 64081, 64285, 64463, 64618, 64754, 64874, 64983, 65085, 65182, 65277, 65374, 65477, 65536],
   [54131, 55213, 55783, 56161, 56454, 56712, 56945, 57174, 57411, 57666, 57941, 58238, 58553, 58884, 59227, 59574, 59919, 60258, 60583, 60892, 61181, 61448, 61691, 61909, 62107, 62285, 62449, 62599, 62740, 62873, 63000, 63123, 63244, 63367, 63492, 63621, 63754, 63895, 64042, 64197, 64360, 64531, 64706, 64883, 65060, 65226, 65368, 65482, 65536]),
  ([54459, 55861, 56695, 57287, 57742, 58108, 58412, 58670, 58898, 59102, 59291, 59468, 59637, 59804, 59971, 60142, 60319, 60506, 60703, 60912, 61135, 61372, 61621, 61884, 62157, 62438, 62723, 63008, 63287, 63558, 63813, 64052, 64268, 64460, 64630, 64782, 64920, 65050, 65173, 65292, 65413, 65536],
   [54294, 55382, 55969, 56373, 56699, 56984, 57247, 57508, 57777, 58060, 58359, 58672, 58997, 59328, 59661, 59992, 60315, 60628, 60925, 61206, 61467, 61710, 61935, 62142, 62333, 62512, 62679, 62838, 62991, 63140, 63287, 63434, 63583, 63736, 63895, 64060, 64231, 64408, 64591, 64778, 64965, 65148, 65316, 65456, 65536]),
  ([54604, 55968, 56778, 57358, 57808, 58174, 58484, 58754, 58996, 59217, 59422, 59617, 59808, 59997, 60188, 60385, 60588, 60801, 61024, 61257, 61502, 61757, 62022, 62295, 62572, 62851, 63128, 63401, 63664, 63913, 64146, 64363, 64561, 64741, 64907, 65062, 65209, 65354, 65501, 65536],
   [54459, 55557, 56163, 56593, 56947, 57254, 57541, 57824, 58111, 58406, 58711, 59024, 59341, 59660, 59977, 60288, 60591, 60882, 61159, 61422, 61669, 61902, 62121, 62328, 62523, 62710, 62891, 63066, 63239, 63410, 63583, 63758, 63937, 64122, 64311, 64504, 64701, 64900, 65095, 65284, 65450, 65536]),
  ([54746, 56068, 56856, 57424, 57870, 58240, 58558, 58839, 59092, 59327, 59550, 59765, 59976, 60187, 60400, 60617, 60840, 61071, 61310, 61557, 61812, 62075, 62344, 62615, 62888, 63161, 63430, 63691, 63942, 64181, 64406, 64617, 64814, 65001, 65178, 65351, 65524, 65536],
   [54624, 55733, 56359, 56811, 57187, 57510, 57811, 58104, 58397, 58692, 58991, 59294, 59597, 59900, 60199, 60492, 60777, 61054, 61319, 61574, 61819, 62052, 62275, 62490, 62699, 62902, 63101, 63298, 63495, 63692, 63891, 64092, 64297, 64506, 64717, 64928, 65137, 65338, 65520, 65536]),
  ([54885, 56165, 56927, 57483, 57927, 58298, 58621, 58910, 59177, 59428, 59667, 59900, 60129, 60358, 60589, 60822, 61059, 61302, 61551, 61804, 62063, 62326, 62591, 62858, 63125, 63390, 63651, 63908, 64157, 64396, 64627, 64848, 65061, 65268, 65471, 65536],
   [54790, 55912, 56554, 57022, 57411, 57744, 58051, 58346, 58635, 58922, 59209, 59496, 59783, 60068, 60351, 60630, 60903, 61170, 61431, 61686, 61933, 62174, 62409, 62638, 62863, 63086, 63307, 63526, 63745, 63966, 64189, 64414, 64641, 64868, 65093, 65314, 65527, 65536]),
  ([55021, 56253, 56991, 57533, 57970, 58339, 58666, 58965, 59244, 59509, 59766, 60017, 60264, 60509, 60754, 60999, 61246, 61497, 61750, 62005, 62264, 62525, 62788, 63051, 63314, 63577, 63838, 64097, 64352, 64603, 64850, 65093, 65334, 65536],
   [54956, 56090, 56749, 57231, 57628, 57965, 58272, 58561, 58842, 59117, 59390, 59661, 59930, 60199, 60466, 60731, 60996, 61257, 61516, 61773, 62026, 62277, 62526, 62773, 63018, 63261, 63504, 63747, 63990, 64235, 64480, 64725, 64972, 65217, 65460, 65536]),
  ([55151, 56315, 57005, 57515, 57930, 58285, 58604, 58901, 59182, 59455, 59722, 59985, 60244, 60503, 60760, 61017, 61274, 61531, 61790, 62049, 62308, 62569, 62830, 63093, 63356, 63621, 63886, 64153, 64422, 64691, 64962, 65233, 65506, 65536],
   [55133, 56295, 56985, 57493, 57906, 58259, 58576, 58871, 59150, 59419, 59682, 59941, 60198, 60453, 60708, 60963, 61218, 61473, 61728, 61983, 62240, 62497, 62756, 63015, 63276, 63537, 63800, 64063, 64328, 64593, 64860, 65127, 65396, 65536]),
  ([55129, 56253, 56905, 57379, 57769, 58102, 58401, 58682, 58953, 59218, 59479, 59738, 59997, 60254, 60509, 60764, 61017, 61268, 61517, 61764, 62011, 62256, 62499, 62742, 62985, 63228, 63473, 63718, 63965, 64214, 64465, 64718, 64971, 65222, 65469, 65536],
   [55157, 56367, 57085, 57611, 58035, 58392, 58707, 58994, 59261, 59514, 59759, 60000, 60237, 60472, 60709, 60946, 61185, 61428, 61673, 61922, 62173, 62426, 62681, 62938, 63195, 63452, 63707, 63960, 64211, 64458, 64701, 64942, 65179, 65416, 65536]),
  ([55130, 56229, 56858, 57314, 57690, 58011, 58304, 58581, 58852, 59119, 59384, 59647, 59908, 60167, 60424, 60677, 60926, 61171, 61410, 61645, 61876, 62103, 62326, 62547, 62768, 62989, 63210, 63433, 63658, 63887, 64120, 64357, 64596, 64835, 65074, 65307, 65528, 65536],
   [55188, 56425, 57153, 57677, 58093, 58441, 58744, 59013, 59262, 59495, 59720, 59939, 60156, 60373, 60592, 60815, 61042, 61275, 61514, 61757, 62006, 62259, 62514, 62771, 63028, 63283, 63534, 63781, 64022, 64255, 64480, 64697, 64908, 65115, 65320, 65529, 65536]),
  ([55137, 56215, 56823, 57259, 57619, 57928, 58211, 58482, 58749, 59014, 59279, 59544, 59809, 60070, 60327, 60580, 60827, 61066, 61297, 61522, 61739, 61950, 62157, 62360, 62559, 62758, 62957, 63156, 63359, 63566, 63777, 63994, 64217, 64444, 64673, 64902, 65127, 65344, 65534, 65536],
   [55223, 56483, 57219, 57741, 58147, 58481, 58769, 59024, 59255, 59470, 59675, 59874, 60071, 60270, 60473, 60680, 60895, 61116, 61345, 61582, 61827, 62078, 62333, 62590, 62849, 63106, 63359, 63604, 63841, 64068, 64283, 64488, 64683, 64870, 65051, 65230, 65413, 65536]),
  ([55151, 56207, 56793, 57209, 57551, 57846, 58117, 58380, 58641, 58904, 59169, 59436, 59703, 59968, 60227, 60480, 60725, 60962, 61189, 61406, 61613, 61812, 62003, 62188, 62369, 62548, 62725, 62902, 63081, 63264, 63453, 63648, 63849, 64058, 64273, 64492, 64715, 64936, 65151, 65351, 65517, 65536],
   [55261, 56541, 57283, 57803, 58201, 58523, 58795, 59033, 59248, 59445, 59630, 59809, 59988, 60167, 60352, 60543, 60742, 60951, 61170, 61399, 61636, 61881, 62134, 62391, 62650, 62909, 63164, 63411, 63648, 63875, 64088, 64287, 64474, 64649, 64814, 64973, 65130, 65289, 65454, 65536]),
  ([55171, 56208, 56774, 57170, 57491, 57772, 58029, 58280, 58533, 58790, 59053, 59320, 59589, 59856, 60119, 60374, 60621, 60856, 61081, 61294, 61495, 61686, 61867, 62040, 62205, 62366, 62525, 62682, 62839, 63000, 63165, 63336, 63513, 63698, 63891, 64092, 64301, 64514, 64731, 64946, 65153, 65339, 65491, 65536],
   [55303, 56601, 57347, 57863, 58253, 58563, 58821, 59043, 59241, 59422, 59591, 59752, 59911, 60072, 60237, 60410, 60591, 60782, 60985, 61200, 61427, 61664, 61911, 62166, 62425, 62684, 62941, 63192, 63435, 63666, 63883, 64084, 64270, 64441, 64599, 64748, 64889, 65026, 65163, 65306, 65457, 65536]),
  ([55196, 56216, 56762, 57136, 57436, 57701, 57942, 58177, 58416, 58663, 58920, 59183, 59450, 59719, 59984, 60243, 60494, 60733, 60958, 61169, 61368, 61553, 61726, 61889, 62044, 62191, 62334, 62473, 62612, 62751, 62892, 63037, 63188, 63347, 63514, 63689, 63874, 64067, 64268, 64475, 64686, 64897, 65100, 65284, 65434, 65536],
   [55348, 56662, 57412, 57924, 58306, 58606, 58850, 59056, 59237, 59401, 59554, 59699, 59840, 59983, 60130, 60283, 60446, 60619, 60804, 61003, 61214, 61439, 61676, 61923, 62178, 62437, 62696, 62953, 63202, 63441, 63666, 63875, 64067, 64239, 64395, 64539, 64673, 64798, 64919, 65038, 65159, 65286, 65423, 65536]),
  ([55226, 56230, 56758, 57112, 57390, 57636, 57859, 58076, 58299, 58532, 58777, 59034, 59299, 59568, 59837, 60100, 60355, 60598, 60827, 61042, 61241, 61425, 61595, 61751, 61897, 62034, 62165, 62290, 62411, 62532, 62653, 62776, 62903, 63034, 63173, 63320, 63475, 63640, 63815, 64000, 64193, 64394, 64599, 64806, 65009, 65198, 65356, 65480, 65536],
   [55395, 56723, 57475, 57985, 58359, 58649, 58882, 59076, 59242, 59390, 59527, 59656, 59781, 59906, 60033, 60166, 60307, 60460, 60625, 60804, 60997, 61204, 61425, 61660, 61905, 62158, 62417, 62676, 62931, 63178, 63413, 63634, 63838, 64022, 64186, 64334, 64466, 64588, 64702, 64809, 64912, 65015, 65120, 65231, 65352, 65487, 65536]),
  ([55261, 56250, 56762, 57098, 57354, 57576, 57779, 57976, 58179, 58394, 58625, 58870, 59127, 59392, 59661, 59928, 60189, 60438, 60675, 60896, 61100, 61286, 61456, 61610, 61752, 61882, 62004, 62120, 62231, 62338, 62443, 62546, 62651, 62758, 62869, 62986, 63111, 63244, 63385, 63536, 63699, 63872, 64055, 64248, 64447, 64650, 64853, 65050, 65228, 65374, 65484, 65536],
   [55446, 56786, 57539, 58045, 58413, 58694, 58916, 59098, 59252, 59386, 59508, 59622, 59731, 59838, 59947, 60060, 60181, 60312, 60455, 60610, 60781, 60968, 61169, 61386, 61617, 61860, 62111, 62368, 62625, 62880, 63127, 63362, 63581, 63783, 63963, 64123, 64265, 64391, 64505, 64609, 64705, 64797, 64886, 64973, 65062, 65157, 65260, 65375, 65506, 65536]),
  ([55300, 56277, 56774, 57094, 57330, 57530, 57713, 57888, 58067, 58260, 58469, 58696, 58941, 59198, 59463, 59732, 59997, 60254, 60499, 60728, 60941, 61135, 61309, 61467, 61609, 61737, 61855, 61963, 62065, 62161, 62254, 62343, 62432, 62521, 62610, 62703, 62800, 62901, 63010, 63127, 63252, 63387, 63532, 63689, 63858, 64037, 64226, 64421, 64620, 64819, 65014, 65192, 65339, 65451, 65527, 65536],
   [55499, 56849, 57603, 58105, 58467, 58740, 58954, 59126, 59270, 59392, 59500, 59600, 59696, 59789, 59882, 59977, 60078, 60187, 60306, 60439, 60586, 60747, 60926, 61121, 61332, 61557, 61796, 62045, 62300, 62557, 62810, 63057, 63292, 63511, 63713, 63893, 64051, 64191, 64315, 64425, 64523, 64611, 64693, 64771, 64846, 64921, 64996, 65075, 65160, 65255, 65362, 65485, 65536]),
  ([55345, 56311, 56795, 57100, 57320, 57498, 57662, 57815, 57972, 58141, 58326, 58531, 58756, 58999, 59256, 59521, 59788, 60051, 60304, 60545, 60770, 60976, 61160, 61324, 61472, 61604, 61722, 61830, 61928, 62018, 62102, 62182, 62260, 62335, 62410, 62485, 62560, 62637, 62718, 62805, 62898, 62997, 63106, 63223, 63350, 63489, 63638, 63799, 63972, 64155, 64346, 64541, 64738, 64933, 65117, 65273, 65397, 65486, 65536],
   [55556, 56914, 57666, 58164, 58520, 58786, 58992, 59156, 59290, 59404, 59502, 59590, 59672, 59751, 59828, 59907, 59990, 60079, 60176, 60285, 60406, 60541, 60692, 60859, 61044, 61245, 61462, 61693, 61936, 62187, 62440, 62693, 62940, 63177, 63400, 63607, 63792, 63956, 64100, 64226, 64336, 64432, 64518, 64596, 64666, 64732, 64796, 64859, 64922, 64987, 65056, 65131, 65216, 65313, 65424, 65536]),
  ([55394, 56352, 56826, 57119, 57325, 57487, 57629, 57764, 57897, 58040, 58199, 58380, 58583, 58806, 59049, 59306, 59571, 59836, 60097, 60348, 60585, 60804, 61002, 61178, 61335, 61475, 61599, 61709, 61809, 61899, 61981, 62057, 62127, 62193, 62257, 62320, 62383, 62446, 62509, 62574, 62643, 62716, 62795, 62880, 62973, 63074, 63183, 63302, 63433, 63576, 63729, 63894, 64069, 64254, 64445, 64640, 64833, 65020, 65188, 65328, 65434, 65506, 65536],
   [55615, 56979, 57731, 58224, 58574, 58834, 59034, 59192, 59319, 59425, 59515, 59593, 59665, 59733, 59799, 59864, 59931, 60004, 60083, 60170, 60269, 60380, 60505, 60646, 60803, 60978, 61171, 61380, 61603, 61840, 62085, 62336, 62587, 62834, 63073, 63298, 63509, 63699, 63867, 64015, 64145, 64257, 64355, 64441, 64517, 64585, 64647, 64703, 64757, 64809, 64862, 64915, 64970, 65029, 65094, 65167, 65252, 65349, 65464, 65536]),
  ([55448, 56398, 56865, 57149, 57345, 57494, 57620, 57741, 57858, 57981, 58118, 58275, 58454, 58657, 58882, 59125, 59382, 59645, 59908, 60165, 60410, 60641, 60852, 61042, 61210, 61358, 61490, 61606, 61710, 61802, 61886, 61962, 62030, 62094, 62153, 62209, 62263, 62316, 62369, 62422, 62475, 62530, 62589, 62652, 62719, 62792, 62871, 62958, 63053, 63158, 63273, 63398, 63535, 63684, 63843, 64014, 64193, 64380, 64571, 64764, 64953, 65129, 65277, 65393, 65476, 65526, 65536],
   [55677, 57045, 57794, 58282, 58627, 58881, 59075, 59227, 59349, 59449, 59533, 59605, 59669, 59727, 59783, 59838, 59895, 59954, 60017, 60088, 60167, 60256, 60357, 60472, 60603, 60750, 60915, 61098, 61297, 61512, 61741, 61980, 62227, 62476, 62723, 62962, 63191, 63406, 63602, 63776, 63930, 64064, 64182, 64284, 64372, 64450, 64518, 64578, 64632, 64682, 64728, 64772, 64816, 64861, 64906, 64953, 65004, 65061, 65126, 65201, 65288, 65389, 65508, 65536]),
  ([55507, 56452, 56914, 57192, 57382, 57524, 57642, 57754, 57861, 57972, 58097, 58240, 58405, 58596, 58809, 59044, 59295, 59556, 59819, 60078, 60327, 60562, 60779, 60973, 61145, 61299, 61435, 61555, 61661, 61755, 61839, 61913, 61981, 62043, 62099, 62151, 62201, 62249, 62297, 62344, 62391, 62438, 62487, 62538, 62593, 62652, 62717, 62788, 62865, 62950, 63043, 63146, 63259, 63382, 63517, 63662, 63819, 63986, 64163, 64348, 64537, 64728, 64915, 65093, 65245, 65367, 65457, 65513, 65536],
   [55743, 57112, 57858, 58342, 58682, 58932, 59122, 59270, 59388, 59484, 59562, 59630, 59689, 59743, 59794, 59844, 59895, 59948, 60005, 60068, 60139, 60218, 60309, 60412, 60531, 60666, 60817, 60986, 61173, 61376, 61595, 61826, 62065, 62310, 62555, 62796, 63029, 63250, 63455, 63641, 63807, 63953, 64081, 64191, 64287, 64371, 64445, 64509, 64565, 64615, 64661, 64703, 64743, 64783, 64822, 64863, 64904, 64949, 64998, 65053, 65114, 65185, 65268, 65365, 65478, 65536]),
  ([55570, 56512, 56970, 57246, 57434, 57574, 57692, 57802, 57909, 58020, 58145, 58290, 58457, 58648, 58863, 59098, 59349, 59608, 59869, 60124, 60369, 60598, 60810, 61000, 61168, 61316, 61448, 61564, 61666, 61757, 61839, 61911, 61977, 62037, 62093, 62145, 62193, 62241, 62287, 62333, 62380, 62427, 62476, 62527, 62582, 62641, 62704, 62773, 62848, 62931, 63022, 63121, 63230, 63351, 63482, 63625, 63778, 63941, 64114, 64295, 64482, 64671, 64858, 65037, 65196, 65328, 65428, 65496, 65534, 65536],
   [55811, 57181, 57923, 58402, 58738, 58984, 59170, 59314, 59428, 59522, 59599, 59665, 59723, 59775, 59825, 59874, 59923, 59974, 60029, 60090, 60159, 60238, 60327, 60430, 60547, 60680, 60829, 60996, 61181, 61382, 61597, 61824, 62061, 62302, 62543, 62780, 63009, 63228, 63431, 63617, 63781, 63927, 64055, 64166, 64262, 64346, 64420, 64485, 64543, 64595, 64641, 64683, 64723, 64763, 64802, 64841, 64882, 64925, 64972, 65023, 65082, 65149, 65226, 65315, 65420, 65536]),
  ([55638, 56578, 57036, 57313, 57503, 57647, 57771, 57890, 58005, 58130, 58271, 58432, 58617, 58824, 59053, 59298, 59553, 59812, 60067, 60314, 60547, 60762, 60956, 61128, 61280, 61414, 61534, 61640, 61734, 61818, 61894, 61962, 62024, 62082, 62136, 62188, 62238, 62287, 62336, 62385, 62436, 62489, 62544, 62603, 62666, 62733, 62806, 62887, 62976, 63073, 63180, 63297, 63424, 63561, 63710, 63869, 64038, 64215, 64398, 64585, 64772, 64953, 65122, 65266, 65382, 65466, 65520, 65536],
   [55882, 57250, 57987, 58461, 58793, 59035, 59219, 59361, 59475, 59567, 59645, 59711, 59771, 59825, 59879, 59932, 59985, 60042, 60105, 60174, 60253, 60342, 60443, 60560, 60691, 60840, 61005, 61188, 61387, 61600, 61825, 62058, 62295, 62532, 62765, 62992, 63207, 63408, 63592, 63756, 63902, 64030, 64142, 64240, 64326, 64402, 64469, 64529, 64583, 64631, 64677, 64721, 64763, 64805, 64848, 64891, 64938, 64989, 65046, 65109, 65182, 65265, 65362, 65475, 65536]),
  ([55711, 56650, 57110, 57390, 57586, 57742, 57882, 58013, 58148, 58295, 58460, 58647, 58856, 59085, 59330, 59585, 59842, 60095, 60338, 60567, 60780, 60972, 61142, 61292, 61426, 61545, 61651, 61745, 61831, 61909, 61980, 62046, 62108, 62166, 62222, 62278, 62333, 62388, 62445, 62504, 62565, 62630, 62699, 62774, 62855, 62944, 63041, 63146, 63261, 63386, 63521, 63666, 63821, 63986, 64159, 64338, 64521, 64706, 64887, 65062, 65216, 65342, 65438, 65504, 65536],
   [55957, 57321, 58053, 58523, 58849, 59089, 59271, 59413, 59527, 59621, 59701, 59771, 59835, 59897, 59958, 60019, 60082, 60151, 60228, 60313, 60410, 60519, 60644, 60783, 60940, 61113, 61302, 61505, 61720, 61945, 62176, 62411, 62644, 62871, 63088, 63293, 63484, 63658, 63812, 63950, 64072, 64178, 64272, 64356, 64430, 64496, 64556, 64610, 64662, 64710, 64758, 64805, 64852, 64901, 64954, 65011, 65074, 65145, 65226, 65319, 65426, 65536]),
  ([55789, 56729, 57192, 57480, 57688, 57860, 58019, 58170, 58329, 58502, 58695, 58908, 59139, 59384, 59637, 59892, 60143, 60382, 60607, 60814, 61002, 61170, 61319, 61451, 61569, 61675, 61771, 61859, 61939, 62013, 62083, 62151, 62216, 62280, 62343, 62406, 62471, 62538, 62609, 62684, 62763, 62848, 62941, 63040, 63149, 63266, 63393, 63530, 63677, 63834, 63999, 64172, 64351, 64534, 64717, 64898, 65071, 65223, 65349, 65445, 65513, 65536],
   [56035, 57393, 58118, 58582, 58906, 59144, 59324, 59466, 59582, 59678, 59762, 59838, 59910, 59979, 60048, 60119, 60196, 60281, 60374, 60479, 60598, 60731, 60880, 61045, 61224, 61419, 61626, 61843, 62068, 62297, 62526, 62751, 62970, 63179, 63376, 63557, 63721, 63867, 63997, 64113, 64216, 64308, 64390, 64464, 64532, 64594, 64652, 64708, 64763, 64818, 64873, 64930, 64991, 65058, 65131, 65214, 65307, 65414, 65536]),
  ([55872, 56814, 57283, 57581, 57803, 57995, 58170, 58343, 58526, 58725, 58942, 59175, 59420, 59673, 59926, 60173, 60410, 60631, 60836, 61022, 61188, 61338, 61472, 61592, 61701, 61801, 61893, 61979, 62059, 62137, 62211, 62284, 62357, 62430, 62505, 62582, 62663, 62748, 62839, 62936, 63039, 63150, 63271, 63400, 63539, 63686, 63843, 64008, 64181, 64360, 64541, 64722, 64901, 65072, 65224, 65350, 65449, 65519, 65536],
   [56117, 57467, 58185, 58644, 58964, 59200, 59380, 59524, 59642, 59742, 59832, 59916, 59997, 60076, 60157, 60242, 60335, 60438, 60551, 60678, 60819, 60974, 61145, 61330, 61529, 61738, 61957, 62180, 62405, 62630, 62849, 63060, 63261, 63448, 63621, 63777, 63917, 64043, 64155, 64257, 64348, 64430, 64506, 64576, 64644, 64708, 64771, 64834, 64899, 64966, 65037, 65114, 65199, 65294, 65403, 65528, 65536]),
  ([55960, 56906, 57382, 57692, 57932, 58146, 58341, 58536, 58743, 58964, 59199, 59444, 59695, 59946, 60191, 60424, 60643, 60846, 61032, 61200, 61350, 61486, 61610, 61724, 61828, 61926, 62018, 62106, 62191, 62274, 62355, 62436, 62519, 62604, 62693, 62786, 62885, 62990, 63103, 63224, 63353, 63490, 63637, 63792, 63955, 64124, 64299, 64478, 64659, 64838, 65011, 65171, 65309, 65421, 65505, 65536],
   [56202, 57542, 58252, 58706, 59024, 59258, 59440, 59586, 59708, 59814, 59911, 60003, 60092, 60181, 60274, 60375, 60484, 60603, 60736, 60881, 61040, 61213, 61400, 61599, 61808, 62025, 62246, 62467, 62686, 62899, 63104, 63299, 63482, 63651, 63805, 63943, 64069, 64182, 64284, 64378, 64464, 64544, 64620, 64694, 64767, 64838, 64911, 64986, 65067, 65154, 65249, 65356, 65475, 65536]),
  ([56053, 57003, 57489, 57813, 58071, 58300, 58513, 58728, 58953, 59190, 59435, 59684, 59933, 60176, 60409, 60628, 60833, 61022, 61194, 61350, 61491, 61620, 61738, 61848, 61952, 62051, 62146, 62239, 62330, 62421, 62512, 62607, 62704, 62805, 62912, 63025, 63144, 63271, 63406, 63549, 63700, 63859, 64024, 64195, 64372, 64551, 64730, 64905, 65074, 65227, 65357, 65463, 65536],
   [56291, 57619, 58321, 58769, 59084, 59318, 59502, 59652, 59779, 59893, 59999, 60100, 60199, 60302, 60409, 60524, 60649, 60786, 60935, 61098, 61273, 61462, 61661, 61868, 62081, 62298, 62515, 62728, 62937, 63136, 63327, 63506, 63672, 63824, 63962, 64088, 64204, 64310, 64408, 64500, 64588, 64672, 64753, 64834, 64915, 65000, 65089, 65184, 65289, 65404, 65533, 65536]),
  ([56152, 57108, 57604, 57942, 58220, 58465, 58696, 58929, 59168, 59413, 59662, 59911, 60154, 60387, 60608, 60813, 61004, 61179, 61339, 61487, 61623, 61749, 61867, 61979, 62086, 62189, 62290, 62391, 62492, 62595, 62700, 62809, 62922, 63041, 63166, 63297, 63436, 63583, 63736, 63897, 64064, 64237, 64414, 64593, 64770, 64943, 65110, 65260, 65388, 65492, 65536],
   [56385, 57699, 58391, 58835, 59147, 59381, 59567, 59721, 59855, 59977, 60092, 60203, 60314, 60429, 60550, 60681, 60822, 60975, 61140, 61317, 61504, 61701, 61906, 62115, 62328, 62541, 62750, 62953, 63150, 63337, 63514, 63679, 63832, 63972, 64102, 64222, 64334, 64438, 64537, 64632, 64723, 64814, 64905, 64998, 65095, 65198, 65309, 65430, 65536]),
  ([56258, 57218, 57725, 58079, 58375, 58632, 58877, 59122, 59369, 59618, 59865, 60108, 60341, 60564, 60773, 60968, 61149, 61316, 61470, 61613, 61746, 61871, 61990, 62105, 62216, 62325, 62434, 62543, 62654, 62769, 62888, 63011, 63140, 63275, 63416, 63563, 63718, 63879, 64046, 64217, 64392, 64569, 64746, 64919, 65086, 65242, 65378, 65490, 65536],
   [56483, 57780, 58462, 58900, 59210, 59446, 59634, 59792, 59932, 60062, 60185, 60304, 60425, 60552, 60685, 60828, 60981, 61144, 61319, 61504, 61697, 61898, 62103, 62310, 62519, 62724, 62925, 63120, 63307, 63484, 63651, 63808, 63953, 64089, 64215, 64333, 64445, 64552, 64655, 64756, 64855, 64956, 65059, 65166, 65281, 65404, 65536]),
  ([56370, 57336, 57854, 58222, 58533, 58802, 59057, 59308, 59559, 59808, 60051, 60286, 60511, 60722, 60921, 61106, 61279, 61440, 61591, 61732, 61865, 61992, 62115, 62236, 62355, 62474, 62593, 62714, 62837, 62964, 63097, 63234, 63377, 63526, 63681, 63842, 64009, 64180, 64355, 64532, 64709, 64884, 65053, 65214, 65358, 65482, 65536],
   [56586, 57864, 58534, 58967, 59277, 59515, 59707, 59871, 60019, 60156, 60287, 60416, 60547, 60684, 60829, 60982, 61145, 61318, 61499, 61688, 61885, 62086, 62289, 62492, 62695, 62894, 63087, 63272, 63449, 63618, 63777, 63928, 64069, 64202, 64327, 64446, 64561, 64672, 64781, 64890, 64999, 65112, 65231, 65356, 65491, 65536]),
  ([56489, 57460, 57988, 58370, 58689, 58968, 59231, 59486, 59737, 59982, 60219, 60446, 60661, 60864, 61055, 61234, 61401, 61558, 61707, 61848, 61985, 62116, 62245, 62372, 62499, 62626, 62755, 62886, 63021, 63160, 63305, 63454, 63609, 63770, 63935, 64104, 64277, 64452, 64629, 64804, 64977, 65144, 65300, 65439, 65536],
   [56694, 57950, 58610, 59038, 59346, 59586, 59782, 59954, 60110, 60255, 60394, 60533, 60674, 60821, 60976, 61139, 61310, 61489, 61676, 61869, 62066, 62265, 62466, 62665, 62860, 63051, 63236, 63415, 63586, 63749, 63904, 64051, 64190, 64323, 64450, 64573, 64692, 64811, 64930, 65049, 65172, 65301, 65436, 65536]),
  ([56616, 57590, 58128, 58520, 58845, 59128, 59393, 59648, 59895, 60134, 60363, 60582, 60789, 60986, 61171, 61346, 61511, 61668, 61819, 61964, 62105, 62242, 62377, 62512, 62647, 62784, 62923, 63066, 63213, 63364, 63519, 63678, 63843, 64012, 64183, 64358, 64535, 64712, 64887, 65058, 65223, 65377, 65515, 65536],
   [56808, 58038, 58686, 59108, 59416, 59658, 59860, 60038, 60201, 60352, 60499, 60646, 60797, 60952, 61113, 61282, 61457, 61640, 61827, 62018, 62213, 62410, 62605, 62798, 62989, 63174, 63355, 63528, 63695, 63854, 64007, 64154, 64295, 64430, 64561, 64690, 64817, 64944, 65073, 65204, 65341, 65484, 65536]),
  ([56751, 57727, 58271, 58671, 59000, 59287, 59552, 59805, 60046, 60279, 60500, 60711, 60912, 61103, 61284, 61457, 61622, 61781, 61934, 62083, 62230, 62375, 62518, 62661, 62806, 62953, 63102, 63255, 63410, 63569, 63732, 63899, 64070, 64243, 64418, 64595, 64772, 64947, 65118, 65283, 65438, 65536],
   [56929, 58131, 58765, 59183, 59491, 59737, 59945, 60131, 60300, 60459, 60614, 60769, 60926, 61089, 61256, 61429, 61608, 61791, 61978, 62169, 62362, 62555, 62746, 62935, 63120, 63301, 63478, 63649, 63814, 63973, 64126, 64275, 64420, 64561, 64700, 64837, 64974, 65113, 65254, 65399, 65536]),
  ([56897, 57870, 58418, 58820, 59149, 59436, 59699, 59948, 60185, 60410, 60625, 60830, 61027, 61214, 61393, 61566, 61733, 61894, 62051, 62206, 62359, 62510, 62661, 62814, 62967, 63122, 63281, 63442, 63607, 63774, 63945, 64118, 64293, 64470, 64647, 64824, 64999, 65170, 65337, 65496, 65536],
   [57058, 58227, 58848, 59262, 59570, 59818, 60032, 60223, 60398, 60563, 60726, 60887, 61052, 61219, 61390, 61567, 61748, 61933, 62120, 62309, 62498, 62687, 62874, 63059, 63242, 63421, 63596, 63765, 63930, 64091, 64248, 64401, 64550, 64697, 64844, 64989, 65136, 65285, 65438, 65536]),
  ([57053, 58019, 58567, 58969, 59298, 59581, 59840, 60083, 60312, 60531, 60742, 60943, 61136, 61323, 61502, 61677, 61846, 62011, 62174, 62335, 62494, 62653, 62812, 62973, 63134, 63297, 63462, 63631, 63802, 63975, 64150, 64327, 64506, 64685, 64864, 65041, 65214, 65383, 65536],
   [57195, 58327, 58935, 59344, 59654, 59906, 60126, 60321, 60502, 60675, 60844, 61011, 61180, 61351, 61526, 61703, 61884, 62067, 62252, 62439, 62626, 62813, 62998, 63181, 63362, 63539, 63712, 63883, 64050, 64213, 64374, 64533, 64690, 64845, 65000, 65157, 65316, 65477, 65536]),
  ([57222, 58176, 58718, 59116, 59441, 59720, 59973, 60210, 60433, 60646, 60851, 61050, 61241, 61428, 61609, 61786, 61959, 62130, 62299, 62466, 62633, 62800, 62967, 63136, 63305, 63476, 63649, 63824, 64001, 64178, 64357, 64538, 64719, 64900, 65079, 65256, 65429, 65536],
   [57342, 58433, 59025, 59430, 59741, 59999, 60224, 60425, 60612, 60791, 60966, 61139, 61312, 61487, 61664, 61843, 62024, 62207, 62390, 62575, 62760, 62945, 63128, 63309, 63488, 63665, 63840, 64013, 64184, 64353, 64520, 64685, 64850, 65015, 65180, 65347, 65516, 65536]),
  ([57407, 58340, 58874, 59265, 59584, 59857, 60102, 60331, 60548, 60757, 60958, 61155, 61346, 61533, 61716, 61897, 62076, 62253, 62428, 62603, 62778, 62953, 63128, 63303, 63480, 63657, 63836, 64017, 64198, 64381, 64564, 64747, 64930, 65113, 65294, 65475, 65536],
   [57501, 58545, 59121, 59523, 59836, 60098, 60327, 60532, 60725, 60910, 61089, 61266, 61443, 61620, 61799, 61978, 62159, 62340, 62523, 62706, 62889, 63072, 63255, 63438, 63619, 63798, 63977, 64154, 64331, 64506, 64681, 64854, 65027, 65202, 65377, 65536]),
  ([57616, 58520, 59040, 59420, 59729, 59994, 60233, 60454, 60665, 60868, 61067, 61262, 61453, 61642, 61829, 62014, 62197, 62380, 62563, 62744, 62925, 63106, 63289, 63472, 63655, 63838, 64023, 64208, 64395, 64582, 64769, 64956, 65143, 65330, 65517, 65536],
   [57680, 58666, 59225, 59623, 59939, 60206, 60439, 60650, 60849, 61040, 61225, 61408, 61589, 61770, 61951, 62132, 62313, 62496, 62679, 62862, 63045, 63228, 63413, 63598, 63781, 63964, 64147, 64330, 64513, 64696, 64879, 65062, 65245, 65428, 65536]),
  ([57938, 58807, 59321, 59699, 60006, 60267, 60502, 60721, 60928, 61127, 61322, 61513, 61702, 61891, 62078, 62265, 62452, 62639, 62826, 63013, 63202, 63391, 63580, 63769, 63960, 64151, 64342, 64533, 64726, 64919, 65112, 65305, 65500, 65536],
   [57924, 58792, 59304, 59682, 59989, 60250, 60483, 60700, 60905, 61104, 61297, 61486, 61673, 61860, 62045, 62230, 62415, 62600, 62785, 62970, 63155, 63342, 63529, 63716, 63903, 64092, 64281, 64470, 64659, 64850, 65041, 65232, 65423, 65536]),
  ([57805, 58771, 59321, 59713, 60026, 60289, 60520, 60731, 60930, 61121, 61308, 61491, 61672, 61853, 62034, 62215, 62396, 62579, 62762, 62945, 63130, 63315, 63500, 63685, 63870, 64055, 64240, 64427, 64614, 64801, 64990, 65179, 65370, 65536],
   [57731, 58623, 59135, 59507, 59811, 60068, 60299, 60512, 60715, 60910, 61099, 61284, 61467, 61648, 61829, 62008, 62187, 62366, 62545, 62724, 62903, 63084, 63265, 63448, 63631, 63816, 64001, 64188, 64375, 64564, 64753, 64942, 65131, 65320, 65509, 65536]),
  ([57739, 58748, 59308, 59700, 60008, 60267, 60492, 60697, 60888, 61073, 61252, 61429, 61606, 61783, 61960, 62137, 62316, 62495, 62676, 62857, 63038, 63219, 63400, 63581, 63762, 63943, 64124, 64305, 64486, 64667, 64850, 65035, 65222, 65411, 65536],
   [57643, 58558, 59079, 59457, 59764, 60023, 60254, 60469, 60672, 60865, 61052, 61235, 61414, 61591, 61766, 61939, 62112, 62285, 62458, 62631, 62806, 62981, 63158, 63337, 63518, 63699, 63882, 64067, 64254, 64441, 64630, 64819, 65008, 65197, 65384, 65536]),
  ([57696, 58737, 59305, 59695, 59999, 60253, 60474, 60673, 60860, 61039, 61214, 61387, 61560, 61733, 61906, 62081, 62258, 62435, 62612, 62791, 62970, 63149, 63326, 63503, 63680, 63855, 64030, 64205, 64380, 64555, 64732, 64911, 65092, 65277, 65466, 65536],
   [57584, 58516, 59043, 59423, 59733, 59994, 60227, 60442, 60643, 60836, 61021, 61200, 61375, 61548, 61717, 61886, 62053, 62220, 62387, 62554, 62723, 62894, 63067, 63242, 63419, 63598, 63779, 63964, 64149, 64336, 64525, 64714, 64903, 65092, 65279, 65462, 65536]),
  ([57670, 58736, 59310, 59700, 60000, 60248, 60465, 60660, 60841, 61014, 61183, 61352, 61521, 61690, 61861, 62034, 62207, 62382, 62557, 62732, 62907, 63082, 63257, 63430, 63603, 63776, 63947, 64118, 64289, 64460, 64631, 64804, 64979, 65158, 65341, 65530, 65536],
   [57545, 58489, 59020, 59402, 59712, 59975, 60208, 60423, 60624, 60815, 60998, 61175, 61346, 61515, 61680, 61843, 62006, 62167, 62330, 62493, 62658, 62825, 62994, 63165, 63340, 63517, 63696, 63879, 64064, 64251, 64440, 64629, 64818, 65007, 65194, 65377, 65536]),
  ([57659, 58745, 59323, 59713, 60009, 60253, 60466, 60657, 60834, 61003, 61168, 61333, 61498, 61665, 61834, 62005, 62176, 62349, 62522, 62695, 62868, 63041, 63214, 63385, 63554, 63723, 63890, 64057, 64224, 64391, 64558, 64727, 64898, 65073, 65252, 65437, 65536],
   [57522, 58475, 59009, 59393, 59705, 59968, 60201, 60416, 60617, 60806, 60987, 61162, 61331, 61496, 61657, 61816, 61973, 62130, 62287, 62446, 62607, 62770, 62935, 63104, 63275, 63450, 63627, 63808, 63991, 64178, 64367, 64556, 64745, 64934, 65121, 65304, 65481, 65536]),
  ([57660, 58761, 59341, 59730, 60024, 60266, 60476, 60663, 60836, 61003, 61166, 61327, 61490, 61655, 61822, 61991, 62160, 62331, 62502, 62675, 62846, 63017, 63186, 63355, 63522, 63687, 63852, 64015, 64178, 64341, 64504, 64669, 64836, 65007, 65182, 65363, 65536],
   [57515, 58474, 59010, 59396, 59708, 59971, 60204, 60417, 60616, 60805, 60984, 61157, 61324, 61485, 61644, 61799, 61954, 62107, 62262, 62417, 62574, 62733, 62896, 63061, 63230, 63403, 63580, 63759, 63942, 64127, 64314, 64503, 64692, 64881, 65068, 65251, 65428, 65536]),
  ([57673, 58785, 59367, 59755, 60047, 60285, 60493, 60678, 60849, 61012, 61173, 61332, 61493, 61656, 61821, 61988, 62157, 62326, 62497, 62668, 62837, 63006, 63173, 63340, 63505, 63668, 63829, 63990, 64149, 64308, 64469, 64630, 64793, 64960, 65131, 65308, 65493, 65536],
   [57522, 58486, 59024, 59410, 59722, 59985, 60218, 60431, 60630, 60817, 60994, 61165, 61328, 61487, 61642, 61795, 61946, 62097, 62248, 62401, 62556, 62713, 62872, 63035, 63202, 63373, 63548, 63727, 63908, 64093, 64280, 64467, 64656, 64843, 65028, 65209, 65386, 65536]),
  ([57698, 58816, 59399, 59785, 60075, 60311, 60517, 60700, 60869, 61030, 61189, 61346, 61505, 61666, 61829, 61994, 62161, 62328, 62497, 62666, 62835, 63002, 63169, 63334, 63497, 63658, 63817, 63976, 64133, 64290, 64449, 64608, 64769, 64934, 65103, 65278, 65461, 65536],
   [57544, 58511, 59049, 59435, 59747, 60010, 60243, 60456, 60653, 60838, 61015, 61184, 61347, 61504, 61657, 61808, 61957, 62106, 62255, 62406, 62559, 62714, 62873, 63034, 63199, 63368, 63541, 63718, 63899, 64082, 64267, 64454, 64641, 64828, 65013, 65194, 65369, 65536]),
  ([57736, 58856, 59438, 59822, 60110, 60345, 60549, 60730, 60899, 61060, 61217, 61374, 61531, 61690, 61851, 62014, 62179, 62346, 62513, 62680, 62847, 63012, 63177, 63340, 63501, 63660, 63819, 63976, 64133, 64290, 64447, 64606, 64767, 64930, 65099, 65272, 65453, 65536],
   [57581, 58549, 59087, 59473, 59785, 60048, 60281, 60492, 60689, 60874, 61049, 61216, 61377, 61532, 61685, 61834, 61983, 62130, 62279, 62428, 62579, 62734, 62891, 63052, 63217, 63386, 63559, 63736, 63915, 64098, 64283, 64468, 64653, 64838, 65021, 65200, 65373, 65536]),
  ([57789, 58905, 59483, 59866, 60153, 60387, 60591, 60772, 60939, 61100, 61257, 61414, 61571, 61730, 61891, 62054, 62219, 62384, 62549, 62714, 62879, 63044, 63207, 63368, 63529, 63688, 63845, 64002, 64157, 64312, 64469, 64628, 64789, 64952, 65121, 65294, 65475, 65536],
   [57634, 58602, 59140, 59526, 59836, 60099, 60330, 60541, 60736, 60919, 61092, 61257, 61416, 61571, 61722, 61871, 62020, 62167, 62316, 62465, 62616, 62771, 62928, 63089, 63254, 63423, 63594, 63769, 63948, 64129, 64312, 64495, 64678, 64861, 65042, 65219, 65390, 65536]),
  ([57857, 58963, 59537, 59917, 60203, 60437, 60641, 60822, 60991, 61152, 61311, 61468, 61625, 61784, 61945, 62108, 62271, 62436, 62601, 62766, 62931, 63094, 63257, 63418, 63577, 63736, 63893, 64050, 64207, 64364, 64521, 64680, 64841, 65006, 65175, 65350, 65531, 65536],
   [57706, 58672, 59208, 59592, 59902, 60163, 60392, 60601, 60794, 60975, 61148, 61313, 61472, 61627, 61778, 61927, 62076, 62225, 62374, 62525, 62678, 62833, 62992, 63153, 63318, 63487, 63658, 63833, 64010, 64189, 64370, 64551, 64732, 64913, 65090, 65265, 65434, 65536]),
  ([57945, 59035, 59601, 59979, 60264, 60498, 60703, 60886, 61055, 61218, 61377, 61536, 61695, 61854, 62015, 62178, 62341, 62504, 62667, 62830, 62993, 63156, 63317, 63478, 63637, 63796, 63953, 64110, 64267, 64424, 64583, 64744, 64907, 65074, 65245, 65420, 65536],
   [57800, 58760, 59294, 59676, 59982, 60241, 60468, 60675, 60866, 61045, 61216, 61381, 61540, 61695, 61848, 61999, 62150, 62301, 62452, 62605, 62760, 62917, 63076, 63239, 63404, 63573, 63744, 63917, 64092, 64269, 64448, 64627, 64806, 64983, 65158, 65329, 65496, 65536]),
  ([58059, 59123, 59679, 60052, 60336, 60572, 60777, 60960, 61131, 61296, 61457, 61616, 61775, 61936, 62097, 62258, 62421, 62584, 62747, 62910, 63073, 63236, 63397, 63558, 63719, 63878, 64037, 64196, 64355, 64516, 64677, 64840, 65005, 65174, 65347, 65524, 65536],
   [57924, 58872, 59400, 59776, 60078, 60333, 60556, 60759, 60948, 61127, 61298, 61463, 61622, 61779, 61934, 62087, 62240, 62393, 62546, 62701, 62858, 63017, 63178, 63341, 63506, 63675, 63846, 64019, 64192, 64367, 64542, 64717, 64892, 65065, 65236, 65405, 65536]),
  ([58210, 59233, 59774, 60142, 60426, 60664, 60871, 61056, 61231, 61398, 61561, 61722, 61883, 62044, 62205, 62368, 62531, 62694, 62857, 63020, 63183, 63346, 63509, 63672, 63833, 63994, 64155, 64316, 64479, 64642, 64807, 64974, 65143, 65314, 65487, 65536],
   [58090, 59014, 59530, 59898, 60194, 60443, 60662, 60863, 61050, 61227, 61398, 61563, 61724, 61883, 62040, 62195, 62350, 62505, 62662, 62819, 62978, 63139, 63300, 63463, 63628, 63795, 63964, 64135, 64306, 64477, 64650, 64823, 64994, 65165, 65334, 65501, 65536]),
  ([58422, 59378, 59898, 60258, 60542, 60781, 60988, 61177, 61354, 61525, 61692, 61855, 62018, 62181, 62344, 62507, 62670, 62833, 62996, 63159, 63322, 63485, 63648, 63813, 63978, 64143, 64308, 64473, 64638, 64805, 64972, 65141, 65312, 65483, 65536],
   [58325, 59203, 59695, 60049, 60335, 60576, 60789, 60986, 61171, 61348, 61519, 61686, 61849, 62010, 62171, 62330, 62489, 62648, 62807, 62966, 63127, 63288, 63451, 63614, 63779, 63944, 64111, 64278, 64447, 64616, 64785, 64954, 65123, 65292, 65459, 65536]),
  ([58837, 59608, 60063, 60397, 60670, 60901, 61108, 61301, 61484, 61661, 61834, 62003, 62170, 62337, 62502, 62667, 62832, 62997, 63162, 63327, 63492, 63657, 63824, 63991, 64158, 64325, 64492, 64661, 64830, 64999, 65168, 65337, 65508, 65536],
   [58825, 59595, 60049, 60383, 60654, 60885, 61092, 61283, 61464, 61639, 61810, 61977, 62142, 62307, 62470, 62633, 62796, 62959, 63122, 63285, 63448, 63611, 63774, 63939, 64104, 64269, 64434, 64599, 64766, 64933, 65100, 65267, 65434, 65536])
]

noncomputable def partition (n : ℕ) := parts[n]?.getD ([], [])

noncomputable def check (n : ℕ) (x y z r : ℤ) : Bool :=
  chain (poly n 1 x y z r) 0 (partition n).1 &&
  chain (poly n (-1) x y z r) 0 (partition n).2

def exps : Fin 4 → ℕ := ![64,80,112,128]
noncomputable def coeff (x y z r : ℤ) : Fin 4 → ℝ :=
  ![(x:ℝ)/10^8, (y:ℝ)/10^8, (z:ℝ)/10^8, (r:ℝ)/10^8]

theorem row_ok (n : ℕ) (hn : n ≤ 64) (x y z r : ℤ) (h : check n x y z r = true)
    (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    |(∑ j, coeff x y z r j*w^(exps j))-w^(64+n)| +
    (∑ j, |coeff x y z r j| * (0.0057*(w^(exps j)+1/99980))) ≤ 0.021*(w^(64+n)+5/99980) := by
  have H (s : ℤ) (l : Ends) (hs : chain (poly n s x y z r) 0 l = true) :
      0 ≤ val w (poly n s x y z r) := by
    apply chain_ok _ _ _ _ _ _ hw' hs
    · simp only [poly,List.mem_cons,List.not_mem_nil,or_false]
      intro u hu
      rcases hu with h|h|h|h|h|h <;> subst u <;> simp; omega
    · simpa using (show (0:ℝ) < 65536*w by positivity)
  rw [check,Bool.and_eq_true] at h
  have hp := H 1 _ h.1
  have hm := H (-1) _ h.2
  rw [← le_sub_iff_add_le, abs_le]
  norm_num [Fin.sum_univ_succ,coeff,exps,abs_div,poly,val,Int.cast_abs] at hp hm ⊢
  constructor
  · linear_combination hp / 99980000000000000
  · linear_combination hm / 99980000000000000

#print axioms row_ok

abbrev Row := ℤ × ℤ × ℤ × ℤ
-- Rows 64 through 128, in the same order as weights.txt.
def table : Array Row := #[
  (100000000, 0, 0, 0),
  (84387971, 29542464, -36045628, 22148823),
  (70565160, 54929633, -67008452, 41598218),
  (58711045, 75019808, -89037895, 55438039),
  (48575722, 90510490, -103241710, 64324123),
  (39928525, 102079503, -110811719, 68999656),
  (32567675, 110320130, -112781767, 70107857),
  (26315113, 115775222, -110199166, 68329894),
  (21016135, 118914680, -103953917, 64240997),
  (16538568, 120137873, -94813891, 58342792),
  (12767644, 119789744, -83435755, 51063086),
  (9603140, 118174534, -70432231, 42811699),
  (6957977, 115554209, -56326732, 33938343),
  (4756540, 112154931, -41578620, 24753704),
  (2931037, 108182347, -26628119, 15562916),
  (1412419, 103865996, -12037987, 6773407),
  (0, 100000000, 0, 0),
  (-1106064, 95525250, 13227392, -7689363),
  (-1849889, 90202290, 28181673, -16648708),
  (-2405998, 84750656, 42725795, -25260788),
  (-2813770, 79301553, 56505832, -33257403),
  (-3100027, 73927784, 69353764, -40514641),
  (-3285400, 68674054, 81204225, -46989288),
  (-3387850, 63576530, 92010622, -52652019),
  (-3421938, 58659597, 101752511, -57491881),
  (-3400669, 53943677, 110420673, -61506600),
  (-3334468, 49439417, 118036117, -64716840),
  (-3232579, 45155133, 124624762, -67147798),
  (-3102735, 41095787, 130209345, -68819111),
  (-2951810, 37263838, 134821240, -69758640),
  (-2785273, 33657951, 138507311, -70006211),
  (-2607780, 30274703, 141313288, -69599775),
  (-2423303, 27109447, 143287204, -68579265),
  (-2235286, 24157689, 144471218, -66979253),
  (-2046580, 21413189, 144913055, -64839111),
  (-1859513, 18868587, 144662990, -62200302),
  (-1675939, 16516324, 143769065, -59101700),
  (-1497424, 14348479, 142278677, -55581929),
  (-1325149, 12356571, 140239376, -51679649),
  (-1160106, 10532369, 137696031, -47431245),
  (-1003162, 8868084, 134690870, -42871048),
  (-854779, 7355003, 131268093, -38034938),
  (-715336, 5984697, 127469151, -32956342),
  (-584928, 4748446, 123336084, -27669400),
  (-463443, 3636809, 118914251, -22211265),
  (-350552, 2640305, 114246191, -16616602),
  (-244895, 1744495, 109396587, -10938788),
  (-142446, 922834, 104473679, -5266884),
  (0, 0, 100000000, 0),
  (112755, -719975, 94854667, 5791591),
  (172462, -1170007, 88967201, 12123033),
  (216848, -1505021, 82837940, 18596353),
  (250089, -1750371, 76573922, 25121077),
  (273636, -1917558, 70224372, 31655605),
  (288436, -2015114, 63824781, 38170621),
  (295011, -2049005, 57398866, 44646583),
  (293855, -2024639, 50966422, 51067816),
  (285403, -1946863, 44544981, 57420591),
  (270005, -1819838, 38148349, 63694184),
  (247939, -1647066, 31786698, 69881335),
  (219455, -1431696, 25468782, 75975913),
  (184622, -1175635, 19196084, 81978602),
  (143029, -878148, 12958147, 87900632),
  (92461, -529330, 6703448, 93789749),
  (0, 0, 0, 100000000)]
def atRow (i : ℕ) : Row := table[i]?.getD (0,0,0,0)
noncomputable def valid (i : ℕ) : Bool :=
  let c := atRow i
  check i c.1 c.2.1 c.2.2.1 c.2.2.2
noncomputable def concrete (i : ℕ) : Fin 4 → ℝ :=
  let c := atRow i
  coeff c.1 c.2.1 c.2.2.1 c.2.2.2

theorem table_from_checks (h : ∀ i : Fin 65, valid i.val = true) : tableOK exps concrete := by
  intro n hn w hw hw'
  let c := atRow n
  exact row_ok n hn c.1 c.2.1 c.2.2.1 c.2.2.2 (h ⟨n,by omega⟩) w hw hw'

#print axioms table_from_checks

-- Negative controls. A zero row, a truncated cover, a repeated endpoint
-- and an overly coarse cell for the hardest row must all be rejected.
example : check 6 0 0 0 0 = false := by decide +kernel
example : chain [] 0 [65535] = false := by decide +kernel
example : chain [] 0 [1,1,65536] = false := by decide +kernel
example : chain (poly 6 1 32567675 110320130 (-112781767) 70107857)
    0 [65536] = false := by decide +kernel

-- Each row is checked separately to bound reduction work per declaration.
private theorem test0 : valid 0 = true := by decide +kernel
private theorem test1 : valid 1 = true := by decide +kernel
private theorem test2 : valid 2 = true := by decide +kernel
private theorem test3 : valid 3 = true := by decide +kernel
private theorem test4 : valid 4 = true := by decide +kernel
private theorem test5 : valid 5 = true := by decide +kernel
private theorem test6 : valid 6 = true := by decide +kernel
private theorem test7 : valid 7 = true := by decide +kernel
private theorem test8 : valid 8 = true := by decide +kernel
private theorem test9 : valid 9 = true := by decide +kernel
private theorem test10 : valid 10 = true := by decide +kernel
private theorem test11 : valid 11 = true := by decide +kernel
private theorem test12 : valid 12 = true := by decide +kernel
private theorem test13 : valid 13 = true := by decide +kernel
private theorem test14 : valid 14 = true := by decide +kernel
private theorem test15 : valid 15 = true := by decide +kernel
private theorem test16 : valid 16 = true := by decide +kernel
private theorem test17 : valid 17 = true := by decide +kernel
private theorem test18 : valid 18 = true := by decide +kernel
private theorem test19 : valid 19 = true := by decide +kernel
private theorem test20 : valid 20 = true := by decide +kernel
private theorem test21 : valid 21 = true := by decide +kernel
private theorem test22 : valid 22 = true := by decide +kernel
private theorem test23 : valid 23 = true := by decide +kernel
private theorem test24 : valid 24 = true := by decide +kernel
private theorem test25 : valid 25 = true := by decide +kernel
private theorem test26 : valid 26 = true := by decide +kernel
private theorem test27 : valid 27 = true := by decide +kernel
private theorem test28 : valid 28 = true := by decide +kernel
private theorem test29 : valid 29 = true := by decide +kernel
private theorem test30 : valid 30 = true := by decide +kernel
private theorem test31 : valid 31 = true := by decide +kernel
private theorem test32 : valid 32 = true := by decide +kernel
private theorem test33 : valid 33 = true := by decide +kernel
private theorem test34 : valid 34 = true := by decide +kernel
private theorem test35 : valid 35 = true := by decide +kernel
private theorem test36 : valid 36 = true := by decide +kernel
private theorem test37 : valid 37 = true := by decide +kernel
private theorem test38 : valid 38 = true := by decide +kernel
private theorem test39 : valid 39 = true := by decide +kernel
private theorem test40 : valid 40 = true := by decide +kernel
private theorem test41 : valid 41 = true := by decide +kernel
private theorem test42 : valid 42 = true := by decide +kernel
private theorem test43 : valid 43 = true := by decide +kernel
private theorem test44 : valid 44 = true := by decide +kernel
private theorem test45 : valid 45 = true := by decide +kernel
private theorem test46 : valid 46 = true := by decide +kernel
private theorem test47 : valid 47 = true := by decide +kernel
private theorem test48 : valid 48 = true := by decide +kernel
private theorem test49 : valid 49 = true := by decide +kernel
private theorem test50 : valid 50 = true := by decide +kernel
private theorem test51 : valid 51 = true := by decide +kernel
private theorem test52 : valid 52 = true := by decide +kernel
private theorem test53 : valid 53 = true := by decide +kernel
private theorem test54 : valid 54 = true := by decide +kernel
private theorem test55 : valid 55 = true := by decide +kernel
private theorem test56 : valid 56 = true := by decide +kernel
private theorem test57 : valid 57 = true := by decide +kernel
private theorem test58 : valid 58 = true := by decide +kernel
private theorem test59 : valid 59 = true := by decide +kernel
private theorem test60 : valid 60 = true := by decide +kernel
private theorem test61 : valid 61 = true := by decide +kernel
private theorem test62 : valid 62 = true := by decide +kernel
private theorem test63 : valid 63 = true := by decide +kernel
private theorem test64 : valid 64 = true := by decide +kernel
theorem replay : ∀ i : Fin 65, valid i.val = true := by
  intro i
  fin_cases i
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
  · exact test26
  · exact test27
  · exact test28
  · exact test29
  · exact test30
  · exact test31
  · exact test32
  · exact test33
  · exact test34
  · exact test35
  · exact test36
  · exact test37
  · exact test38
  · exact test39
  · exact test40
  · exact test41
  · exact test42
  · exact test43
  · exact test44
  · exact test45
  · exact test46
  · exact test47
  · exact test48
  · exact test49
  · exact test50
  · exact test51
  · exact test52
  · exact test53
  · exact test54
  · exact test55
  · exact test56
  · exact test57
  · exact test58
  · exact test59
  · exact test60
  · exact test61
  · exact test62
  · exact test63
  · exact test64
#print axioms replay
theorem table_verified : tableOK exps concrete := table_from_checks replay
#print axioms table_verified

open Real
theorem error_bound {I : Type} [Fintype I]
    (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (card : Fintype.card I = 99980) :
    ∃ n : ℕ, ∃ t : ℝ, n ≤ 63 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ (x : I → ℝ), (∀ i, x i ≤ 0) → ∀ h : ℝ, 20 ≤ h →
    let z := max 0 (mix t (∑ j, concrete n j*scores exps x j)
                         (∑ j, concrete (n+1) j*scores exps x j))
    let r := ∑ i, exp (s*x i)
    |z/(h+z) - r/(h+r)| ≤ 0.00876 :=
  Tail.continuous exps concrete table_verified s hs hs' card
#print axioms error_bound

-- This decoder takes only a query, a head sum and four integer codes.
noncomputable def decode (s h : ℝ) (q : Fin 4 → ℕ) : ℝ :=
  let v := fun i => ∑ j, concrete i j * restore (q j)
  let n := cellIndex s
  let z := max 0 (mix (fraction s) (v n) (v (n+1)))
  z/(h+z)

noncomputable def codes (x : Fin 99980 → ℝ) (j : Fin 4) :=
  encode (∑ i, exp (((exps j:ℝ)/128)*x i))

theorem codes_fit (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) (j : Fin 4) :
    codes x j < 65536 := by
  apply capacity
  · exact Finset.sum_nonneg fun _ _ => (exp_pos _).le
  · calc
      _ ≤ ∑ _i : Fin 99980, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hx i))
      _ = 99980 := by simp

-- The two arrays are already centered at the twentieth logit.
theorem decode_bound (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (y : Fin 20 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) :
    let h := ∑ i, exp (s*y i)
    let r := ∑ i, exp (s*x i)
    |decode s h (codes x) - r/(h+r)| ≤ 0.00876 := by
  have hh : (20:ℝ) ≤ ∑ i, exp (s*y i) := by
    calc
      _ = ∑ _i : Fin 20, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (hy i))
  exact Tail.continuous_at exps concrete table_verified s hs hs'
    (Fintype.card_fin 99980) x hx _ hh

#print axioms codes_fit
#print axioms decode_bound
end TableReplay

namespace Compact
open Real
noncomputable section
def base : ℝ := 5057 / 5000
def level (r : ℝ) : ℝ := log (r+1) / log base
def enc (r : ℝ) : ℕ := ⌊level r + 1/2⌋₊
def readCode (q : ℕ) : ℝ := base^q - 1

theorem gt : 1 < base := by norm_num [base]
theorem bp : 0 < base := zero_lt_one.trans gt

theorem range : (99981:ℝ) ≤ base^1023 := by
  have h : (99981:ℕ) * 5000^1023 ≤ 5057^1023 := by decide +kernel
  rw [base, div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem half (r : ℝ) (hr : 0 ≤ r) :
    (enc r : ℝ) - 1/2 ≤ level r ∧ level r < (enc r : ℝ) + 1/2 := by
  have h : 0 ≤ level r :=
    div_nonneg (log_nonneg (by linarith)) (log_pos gt).le
  unfold enc
  constructor <;> linarith [Nat.floor_le (show 0 ≤ level r + 1/2 by linarith),
    Nat.lt_floor_add_one (level r + 1/2)]

theorem tie {r : ℝ} {k : ℕ} (h : level r = k + 1/2) : enc r = k + 1 := by
  unfold enc
  rw [h, show (k:ℝ)+1/2+1/2 = ↑(k+1 : ℕ) by push_cast; ring, Nat.floor_natCast]

theorem capacity {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 99980) : enc r < 1024 := by
  have h : level r ≤ 1023 := by
    rw [level, div_le_iff₀ (log_pos gt)]
    have m := log_le_log (show 0 < r+1 by linarith) (le_trans (by linarith : r+1 ≤ 99981) range)
    rw [log_pow] at m
    norm_num at m
    exact m
  have l : (enc r:ℝ) < 1024 := by linarith [(half r hr).1]
  exact_mod_cast l

theorem ratio {r : ℝ} (hr : 0 ≤ r) :
    r+1 ≤ 1.0057*(readCode (enc r)+1) ∧
    readCode (enc r)+1 ≤ 1.0057*(r+1) := by
  have b := log_pos gt
  have hl : log base ≤ 2*log 1.0057 := by
    have e := log_le_log bp (show base ≤ (1.0057:ℝ)^2 by norm_num [base])
    rw [log_pow] at e
    norm_num at e ⊢
    exact e
  have hp : 0 < r+1 := by linarith
  have hq := pow_pos bp (enc r)
  have ⟨l,u⟩ := half r hr
  rw [level, le_div_iff₀ b] at l
  rw [level, div_lt_iff₀ b] at u
  rw [readCode, sub_add_cancel]
  constructor
  · rw [← log_le_log_iff hp (by positivity), log_mul (by norm_num) hq.ne', log_pow]
    linarith
  · rw [← log_le_log_iff hq (by positivity), log_mul (by norm_num) hp.ne', log_pow]
    linarith

-- The same comparison is used by the exact encoder's binary search.
theorem threshold {r : ℝ} (hr : 0 ≤ r) (m : ℕ) (hm : 0 < m) :
    m ≤ enc r ↔ base^(2*m-1) ≤ (1+r)^2 := by
  have p : 0 < 1+r := by linarith
  have hc : 0 ≤ level r + 1/2 :=
    add_nonneg (div_nonneg (log_nonneg (by linarith)) (log_pos gt).le) (by norm_num)
  rw [enc, Nat.le_floor_iff hc, ← sub_le_iff_le_add, level, le_div_iff₀ (log_pos gt),
    ← log_le_log_iff (pow_pos bp _) (pow_pos p _), log_pow, log_pow, Nat.cast_sub (by omega)]
  push_cast
  rw [add_comm 1 r]
  constructor <;> intro h <;> linarith

theorem zero : enc 0 = 0 := by
  norm_num [enc,level]

-- A tighter bound for these logits. The last seven ten-bit values
-- are representable but never written by the exact encoder.
theorem exclude {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 99980) (m : ℕ) (hm : 0 < m)
    (h : (99981:ℕ)^2 * 5000^(2*m-1) < 5057^(2*m-1)) : enc r < m := by
  have up : (99981:ℝ)^2 < base^(2*m-1) := by
    rw [base, div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast h
  have small : (1+r)^2 ≤ (99981:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact lt_of_not_ge (fun e => (not_le_of_gt (lt_of_le_of_lt small up))
    ((threshold hr m hm).mp e))

theorem sharp {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 99980) : enc r ≤ 1016 :=
  Nat.le_of_lt_succ (exclude hr hu 1017 (by decide) (by decide +kernel))

theorem last : enc 99980 = 1016 := by
  refine le_antisymm (sharp (by norm_num) le_rfl) ((threshold (by norm_num) 1016 (by decide)).mpr ?_)
  have transfer (n : ℕ) (h : (5057:ℕ)^n ≤ 99981^2 * 5000^n) :
      base^n ≤ (1+(99980:ℝ))^2 := by
    rw [base, div_pow, div_le_iff₀ (by positivity), show (1:ℝ)+99980 = 99981 by norm_num]
    exact_mod_cast h
  rw [show 2*1016-1 = (2031:ℕ) by decide]
  exact transfer 2031 (by decide +kernel)

-- An exactly specified binary64 input near the first threshold.
theorem probe : enc (6553029368291227 / 1152921504606846976) = 1 := by
  have h : (0:ℝ) ≤ 6553029368291227 / 1152921504606846976 := by norm_num
  have a := (threshold h 1 (by decide)).mpr (by norm_num [base])
  have b : ¬ 2 ≤ enc (6553029368291227 / 1152921504606846976) := by
    rw [threshold h 2 (by decide)]
    norm_num [base]
  omega

#print axioms sharp
#print axioms last
#print axioms probe


#print axioms range
#print axioms capacity
#print axioms threshold
#print axioms tie
#print axioms ratio
end
end Compact

namespace Compact
-- Radix 1024 for four fields and radix 256 for the five bytes.
def pack (q : Fin 4 → ℕ) :=
  q 0 + 1024 * (q 1 + 1024 * (q 2 + 1024 * q 3))
def unpack (n : ℕ) : Fin 4 → ℕ :=
  ![n % 1024, n / 1024 % 1024, n / 1048576 % 1024, n / 1073741824 % 1024]
abbrev Bytes := Fin 5 → Fin 256
def byte (n : ℕ) : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
def write (n : ℕ) : Bytes :=
  ![byte n, byte (n / 256), byte (n / 65536), byte (n / 16777216), byte (n / 4294967296)]
def read (a : Bytes) : ℕ :=
  (a 0).val + 256*((a 1).val + 256*((a 2).val + 256*((a 3).val + 256*(a 4).val)))

theorem fits (q : Fin 4 → ℕ) (hq : ∀ i, q i < 1024) : pack q < 256^5 := by
  have a := hq 0
  have b := hq 1
  have c := hq 2
  have d := hq 3
  unfold pack
  norm_num
  omega

theorem read_write (n : ℕ) (h : n < 256^5) : read (write n) = n := by
  norm_num [read, write, byte] at *
  omega

theorem roundtrip (q : Fin 4 → ℕ) (hq : ∀ i, q i < 1024) :
    unpack (read (write (pack q))) = q := by
  rw [read_write _ (fits q hq)]
  have a := hq 0
  have b := hq 1
  have c := hq 2
  have d := hq 3
  funext i
  fin_cases i <;> norm_num [unpack, pack] <;> omega

#print axioms roundtrip
end Compact

namespace Compact
open Real TableReplay Tail
noncomputable section

def sums (x : Fin 99980 → ℝ) (j : Fin 4) : ℝ :=
  ∑ i, exp (((exps j:ℝ)/128) * x i)

def fields (x : Fin 99980 → ℝ) (j : Fin 4) := enc (sums x j)
def store (x : Fin 99980 → ℝ) : Bytes := write (pack (fields x))

theorem sum_range (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) (j : Fin 4) :
    0 ≤ sums x j ∧ sums x j ≤ 99980 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => (exp_pos _).le
  · calc
      _ ≤ ∑ _i : Fin 99980, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hx i))
      _ = 99980 := by simp

theorem fields_fit (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) (j : Fin 4) :
    fields x j < 1024 :=
  capacity (sum_range x hx j).1 (sum_range x hx j).2

theorem recovered (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) :
    unpack (read (store x)) = fields x := roundtrip _ (fields_fit x hx)

-- No tail access at query time.
def decode (s h : ℝ) (data : Bytes) : ℝ :=
  let v := fun i => ∑ j, concrete i j * readCode (unpack (read data) j)
  let n := cellIndex s
  let z := max 0 (mix (fraction s) (v n) (v (n+1)))
  z/(h+z)

theorem bound_from_table (check : tableOK exps concrete)
    (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) (h : ℝ) (hh : 20 ≤ h) :
    let r := ∑ i, exp (s*x i)
    |decode s h (store x) - r/(h+r)| ≤ 0.00876 := by
  obtain ⟨hn, ht, ht', eq⟩ := coordinate_spec hs hs'
  let n := cellIndex s
  let t := fraction s
  let w := fun i => exp (x i/128)
  have hw : ∀ i, 0 < w i := fun _ => Real.exp_pos _
  have hw' : ∀ i, w i ≤ 1 := fun i => Real.exp_le_one_iff.mpr (by linarith [hx i])
  have a : supported w n (concrete n) exps :=
    fun i => check n (by omega) _ (hw i) (hw' i)
  have b : supported w (n+1) (concrete (n+1)) exps :=
    fun i => check (n+1) (by omega) _ (hw i) (hw' i)
  have tr (i : Fin 99980) : exp (s*x i) = w i^(64+n)*w i^t := eq (x i)
  let v := fun j => readCode (fields x j)
  have noise (j : Fin 4) : |v j - ∑ i, w i^(exps j)| ≤ budget (∑ i, w i^(exps j)) := by
    have e : (∑ i, w i^(exps j)) = sums x j := by
      unfold w sums
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e]
    have r0 := (sum_range x hx j).1
    exact compact_noise r0 (ratio r0).1 (ratio r0).2
  simp only [decode, recovered x hx, tr]
  exact upper w v (concrete n) (concrete (n+1)) exps n t h (Fintype.card_fin 99980)
    hw hw' ht ht' hh noise a b

theorem decode_bound (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (y : Fin 20 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) :
    let h := ∑ i, exp (s*y i)
    let r := ∑ i, exp (s*x i)
    |decode s h (store x) - r/(h+r)| ≤ 0.00876 := by
  have hh : (20:ℝ) ≤ ∑ i, exp (s*y i) := by
    calc
      _ = ∑ _i : Fin 20, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (hy i))
  exact bound_from_table table_verified s hs hs' x hx _ hh

#print axioms fields_fit
#print axioms recovered
#print axioms bound_from_table
#print axioms decode_bound
end
end Compact

namespace Compact
noncomputable section

-- Binary search over [a, a+2^n). Each comparison is rational when r is.
def locate (r : ℝ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a =>
    if base^(2*(a+2^n)-1) ≤ (1+r)^2 then
      locate r n (a+2^n)
    else
      locate r n a

theorem locate_spec {r : ℝ} (hr : 0 ≤ r) (n a : ℕ)
    (lo : a ≤ enc r) (hi : enc r < a + 2^n) : locate r n a = enc r := by
  induction n generalizing a with
  | zero =>
    rw [locate]
    simp only [pow_zero] at hi
    omega
  | succ n ih =>
    have test := threshold hr (a+2^n) (by positivity)
    rw [pow_succ] at hi
    rw [locate]
    split
    · rename_i h
      exact ih _ (test.mpr h) (by omega)
    · rename_i h
      exact ih _ lo (lt_of_not_ge (mt test.mp h))

theorem search_exact {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 99980) :
    locate r 10 0 = enc r :=
  locate_spec hr 10 0 (Nat.zero_le _) (by norm_num; exact capacity hr hu)

#print axioms locate_spec
#print axioms search_exact
end
end Compact

namespace Compact
open Real
noncomputable section

def storeBySearch (x : Fin 99980 → ℝ) : Bytes :=
  write (pack (fun j => locate (sums x j) 10 0))

theorem store_eq (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) :
    storeBySearch x = store x := by
  have eq : (fun j => locate (sums x j) 10 0) = fields x := by
    funext j
    exact search_exact (sum_range x hx j).1 (sum_range x hx j).2
  unfold storeBySearch store
  rw [eq]

theorem search_bound (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (y : Fin 20 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (x : Fin 99980 → ℝ) (hx : ∀ i, x i ≤ 0) :
    let h := ∑ i, exp (s*y i)
    let r := ∑ i, exp (s*x i)
    |decode s h (storeBySearch x) - r/(h+r)| ≤ 0.00876 := by
  simp only [store_eq x hx]
  exact decode_bound s hs hs' y hy x hx

#print axioms store_eq
#print axioms search_bound
end
end Compact
