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

-- The proof through table_from_checks uses only standard axioms. The
-- concrete finite computation uses native_decide and trusts compilation.
namespace TableReplay
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
open Tail

-- Integer lists store the constant coefficient first.
def adds : List ℤ → List ℤ → List ℤ
  | [], q => q
  | b::p, [] => b::p
  | b::p, c::q => (b+c)::adds p q

-- Multiply by (a + t), then add carry.
def affine (a carry : ℤ) : List ℤ → List ℤ
  | [] => [carry]
  | x::p => (carry + a*x)::affine a x p

def term (a b : ℤ) : ℕ → List ℤ
  | 0 => [b]
  | n+1 => affine a 0 (term a b n)

abbrev Sparse := List (ℤ × ℕ)
def expandAt (a d : ℤ) : Sparse → List ℤ
  | [] => []
  | (b,n)::l => adds (term a (b*d^(128-n)) n) (expandAt a d l)
def ok (carry : ℤ) : List ℤ → Bool
  | [] => decide (0 ≤ carry)
  | b::l => decide (0 ≤ carry) && ok (carry+b) l
-- On [a/d,(a+1)/d] test every prefix, or require both children.
def cover (p : Sparse) (a d : ℤ) : ℕ → Bool
  | 0 => ok 0 (expandAt a d p)
  | k+1 => ok 0 (expandAt a d p) ||
      (cover p (2*a) (2*d) k && cover p (2*a+1) (2*d) k)

noncomputable def ev (t : ℝ) (l : List ℤ) := horner t (l.map (fun z => (z:ℝ)))
noncomputable def val (w : ℝ) : Sparse → ℝ
  | [] => 0
  | (b,n)::l => b * w ^ n + val w l

theorem ev_cons (t : ℝ) (b : ℤ) (l : List ℤ) : ev t (b::l) = b + t * ev t l := by
  simp [ev,horner]
theorem ev_nil (t : ℝ) : ev t [] = 0 := by simp [ev,horner]
theorem ev_adds (t : ℝ) (p q : List ℤ) :
    ev t (adds p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [adds,ev_nil]
  | cons b p ih =>
    cases q with
    | nil => simp [adds,ev_nil]
    | cons c q =>
      simp only [adds,ev_cons,ih,Int.cast_add]
      ring
theorem ev_affine (t : ℝ) (a c : ℤ) (p : List ℤ) :
    ev t (affine a c p) = c + (a+t) * ev t p := by
  induction p generalizing c with
  | nil => simp [affine,ev_cons,ev_nil]
  | cons b p ih =>
    simp only [affine, ev_cons, ih, Int.cast_add, Int.cast_mul]
    ring
theorem ev_term (t : ℝ) (a b : ℤ) (n : ℕ) :
    ev t (term a b n) = b * ((a:ℝ)+t)^n := by
  induction n with
  | zero => simp [term,ev_cons,ev_nil]
  | succ n ih => rw [term,ev_affine,ih,pow_succ]; push_cast; ring

theorem expand_ok (w : ℝ) (a d : ℤ) (p : Sparse) (deg : ∀ u ∈ p, u.2 ≤ 128) :
    ev (d*w-a) (expandAt a d p) = (d:ℝ)^128 * val w p := by
  induction p with
  | nil => simp [expandAt,val,ev_nil]
  | cons u l ih =>
    obtain ⟨b,n⟩ := u
    have hn : n ≤ 128 := deg _ (List.mem_cons_self ..)
    rw [expandAt, ev_adds, ev_term, ih (fun u hu => deg u (List.mem_cons_of_mem _ hu)),val]
    push_cast
    rw [add_sub_cancel, mul_pow]
    have hpow : (d:ℝ)^(128-n) * d^n = d^128 := by rw [← pow_add,Nat.sub_add_cancel hn]
    linear_combination (b:ℝ) * w ^ n * hpow

theorem ok_ev {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (p : List ℤ) (b : ℤ)
    (h : ok b p = true) : 0 ≤ (b:ℝ) + t * ev t p := by
  induction p generalizing b with
  | nil =>
    simp only [ok,decide_eq_true_eq] at h
    simpa [ev_nil] using (show (0:ℝ) ≤ b by exact_mod_cast h)
  | cons c l ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [ev_cons]
    have hb : (0:ℝ) ≤ b := by exact_mod_cast h.1
    have hi := ih (b+c) h.2
    push_cast at hi
    linarith [mul_nonneg ht hi, mul_nonneg (sub_nonneg.mpr ht') hb]

theorem cell (p : Sparse) (deg : ∀ u ∈ p, u.2 ≤ 128) (a d : ℤ)
    (hd : 0 < (d:ℝ)) (w : ℝ) (lo : 0 ≤ d*w-a) (hi : d*w-a ≤ 1)
    (h : ok 0 (expandAt a d p) = true) : 0 ≤ val w p := by
  cases hx : expandAt a d p with
  | nil =>
    have ht := expand_ok w a d p deg
    rw [hx, ev_nil] at ht
    exact nonneg_of_mul_nonneg_right (le_of_eq ht) (pow_pos hd 128)
  | cons b l =>
    rw [hx] at h
    simp only [ok, Bool.and_eq_true,zero_add] at h
    have hp := ok_ev lo hi l b h.2
    rw [← ev_cons, ← hx, expand_ok w a d p deg] at hp
    exact nonneg_of_mul_nonneg_right hp (pow_pos hd 128)

theorem cover_ok (p : Sparse) (deg : ∀ u ∈ p, u.2 ≤ 128) (w : ℝ)
    (k : ℕ) (a d : ℤ) (hd : 0 < (d:ℝ)) (lo : 0 ≤ d*w-a) (hi : d*w-a ≤ 1)
    (h : cover p a d k = true) : 0 ≤ val w p := by
  induction k generalizing a d with
  | zero => exact cell p deg a d hd w lo hi h
  | succ k ih =>
    simp only [cover,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨hl,hr⟩
    · exact cell p deg a d hd w lo hi h
    rcases le_total (d*w-a) (1/2) with hhalf|hhalf
    · apply ih (2*a) (2*d) _ _ _ hl <;> push_cast <;> linarith
    · apply ih (2*a+1) (2*d) _ _ _ hr <;> push_cast <;> linarith

#print axioms cover_ok

-- Section 5 with sigma = -s. Scale by 10000 * 10^8 * 99980.
def poly (n : ℕ) (s x y z r : ℤ) : Sparse :=
  [(210*10^8*5 - 57*(|x|+|y|+|z|+|r|),0),
   ((210-s*10000)*10^8*99980,64+n),
   ((s*10000*x-57*|x|)*99980,64),
   ((s*10000*y-57*|y|)*99980,80),
   ((s*10000*z-57*|z|)*99980,112),
   ((s*10000*r-57*|r|)*99980,128)]

def check (n : ℕ) (x y z r : ℤ) : Bool :=
  cover (poly n 1 x y z r) 0 1 9 && cover (poly n (-1) x y z r) 0 1 9

def exps : Fin 4 → ℕ := ![64,80,112,128]
noncomputable def coeff (x y z r : ℤ) : Fin 4 → ℝ :=
  ![(x:ℝ)/10^8, (y:ℝ)/10^8, (z:ℝ)/10^8, (r:ℝ)/10^8]

theorem row_ok (n : ℕ) (hn : n ≤ 64) (x y z r : ℤ) (h : check n x y z r = true)
    (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    |(∑ j, coeff x y z r j*w^(exps j))-w^(64+n)| +
    (∑ j, |coeff x y z r j| * (0.0057*(w^(exps j)+1/99980))) ≤ 0.021*(w^(64+n)+5/99980) := by
  have H (s : ℤ) (hs : cover (poly n s x y z r) 0 1 9 = true) :
      0 ≤ val w (poly n s x y z r) := by
    apply cover_ok _ _ _ _ _ _ _ _ _ hs
    · simp only [poly,List.mem_cons,List.not_mem_nil,or_false]
      intro u hu
      rcases hu with h|h|h|h|h|h <;> subst u <;> simp; omega
    · norm_num
    · simpa using hw.le
    · simpa using hw'
  rw [check,Bool.and_eq_true] at h
  have hp := H 1 h.1
  have hm := H (-1) h.2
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
def valid (i : ℕ) : Bool :=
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

-- The only use of native evaluation. See #print axioms below.
theorem replay : ∀ i : Fin 65, valid i.val = true := by native_decide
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
