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

def E (x y z : ℝ) := 1 + x*y + x*z + y*z
def O (x y z : ℝ) := x + y + z + x*y*z
def A (m p x y z d : ℝ) := m*(E x y z + d*O x y z) + p*d
def B (m p x y z d : ℝ) := m*(O x y z + d*E x y z) + p*d
def P (r : ℝ) := r/(20+r)
def g (a t s : ℝ) := a ^ (1 - s/t)
def dust (s : ℝ) := (10^20 : ℝ) ^ (-s)

lemma split (m p x y z d : ℝ) :
    A m p x y z d - B m p x y z d = m*(1-d)*(1-x)*(1-y)*(1-z) ∧
    A m p x y z d + B m p x y z d = m*(1+d)*(1+x)*(1+y)*(1+z) + 2*p*d := by
  unfold A B E O
  constructor <;> ring

lemma gap {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 20+(a+b)/2 ≤ L) (hd : 0.028*L^2 < 20*(a-b)) :
    0.028 < P a - P b := by
  have h : (20+a)*(20+b) ≤ L^2 := by
    nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ L+(20+(a+b)/2) by linarith)]
  unfold P
  have pa : 0 < 20+a := by linarith
  have pb : 0 < 20+b := by linarith
  field_simp
  linarith

lemma smallDust {s : ℝ} (hs : 1/2 ≤ s) : 0 ≤ dust s ∧ dust s ≤ 1/10^9 := by
  unfold dust
  refine ⟨by positivity, le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show -s ≤ -(1/2) by linarith)) ?_⟩
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 10^20), ← Real.sqrt_eq_rpow]
  have eq : Real.sqrt ((10:ℝ)^20) = 10^10 := by
    rw [show (10:ℝ)^20 = (10^10)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [eq]
  norm_num

lemma rootPow {x : ℝ} (hx : 0 < x) (m n : ℕ) (hn : (n:ℝ) ≠ 0) :
    (x ^ ((m:ℝ)/n)) ^ n = x^m := by
  rw [← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ hn, Real.rpow_natCast]

lemma late {y z d : ℝ} (hy : 1.72 ≤ y) (hy' : y ≤ 5)
    (hz : 5.27 ≤ z) (hz' : z ≤ 5.28) (hd : 0 ≤ d) (hd' : d ≤ 1/10^9) :
    0.028 < P (A 1 1310 (1/2) y z d) - P (B 1 1310 (1/2) y z d) := by
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have h := split 1 1310 (1/2) y z d
  apply gap (L:=20.001+4.711*(1+y)) (by unfold A E O; positivity)
    (by unfold B E O; positivity)
  · rw [h.2]
    have q : (1+d)*(1+z) ≤ 1.000000001*6.28 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right q (show 0 ≤ 1+y by positivity)]
  · rw [h.1]
    have q : 0.999*4.27 ≤ (1-d)*(z-1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith [mul_le_mul_of_nonneg_right q (show 0 ≤ y-1 by linarith),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]

lemma early {y z d : ℝ} (hy : 0 < y) (hy' : y ≤ 0.43)
    (hz : 1.54 ≤ z) (hz' : z ≤ 1.55) (hd : 0 ≤ d) (hd' : d ≤ 1/10^9) :
    0.028 < P (B 5 7415 (1/8) y z d) - P (A 5 7415 (1/8) y z d) := by
  have zp : 0 < z := by linarith
  have h := split 5 7415 (1/8) y z d
  apply gap (L:=30.3) (by unfold B E O; positivity) (by unfold A E O; positivity)
  · rw [add_comm (B ..), h.2]
    have q : (1+d)*(1+z) ≤ 1.000000001*2.55 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith [mul_le_mul q (show 1+y ≤ 1.43 by linarith) (by positivity) (by norm_num)]
  · rw [← neg_sub, h.1]
    have q : 0.999*0.54 ≤ (1-d)*(z-1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith [mul_le_mul q (show 0.57 ≤ 1-y by linarith) (by norm_num)
      (mul_nonneg (by linarith) (by linarith))]

def row (m p a b c t : ℝ) (side : Bool) (s : ℝ) : ℝ :=
  (if side then A else B) m p (g a (1/2) s) (g b t s) (g c 1 s) (dust s)

lemma collide (m p a b c t : ℝ) (ht : 0 < t) :
    (row m p a b c t true (1/2), row m p a b c t true t, row m p a b c t true 1) =
    (row m p a b c t false (1/2), row m p a b c t false t, row m p a b c t false 1) := by
  have ep (x y z d : ℝ) (h : x=1 ∨ y=1 ∨ z=1) : A m p x y z d = B m p x y z d := by
    apply sub_eq_zero.mp
    rw [(split ..).1]
    rcases h with h|h|h <;> simp [h]
  simp only [row, ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq]
  exact ⟨ep _ _ _ _ (.inl (by norm_num [g])),
    ep _ _ _ _ (.inr (.inl (by simp [g, ht.ne']))),
    ep _ _ _ _ (.inr (.inr (by simp [g])))⟩

lemma high_t (t : ℝ) (ht : 0.7 ≤ t) (ht' : t ≤ 1) :
    0.028 < P (row 1 1310 32 45 64 t true (3/5)) -
      P (row 1 1310 32 45 64 t false (3/5)) := by
  have pos : 0 < t := by linarith
  have ex : g 32 (1/2) (3/5) = 1/2 := by
    unfold g
    rw [show (1:ℝ)-3/5/(1/2) = -(1/5) by norm_num, Real.rpow_neg (by norm_num),
      show (32:ℝ) = 2^(5:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have ey : 1.72 ≤ g 45 t (3/5) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 45)
      (show 1/7 ≤ (1:ℝ)-3/5/t by
        have := (div_le_iff₀ pos).mpr (show (3:ℝ)/5 ≤ 6/7*t by linarith)
        linarith))
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by positivity)
    have h := rootPow (x:=45) (by norm_num) 1 7 (by norm_num)
    norm_num at h
    rw [h]
    norm_num
  have ey' : g 45 t (3/5) ≤ 5 := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 45)
      (show (1:ℝ)-3/5/t ≤ 2/5 by
        have := (le_div_iff₀ pos).mpr (show 3/5*t ≤ (3:ℝ)/5 by linarith)
        linarith)) _
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    have h := rootPow (x:=45) (by norm_num) 2 5 (by norm_num)
    norm_num at h
    rw [h]
    norm_num
  have z5 : (g 64 1 (3/5))^5 = 4096 := by
    unfold g
    rw [show (1:ℝ)-3/5/1 = 2/5 by norm_num]
    have h := rootPow (x:=64) (by norm_num) 2 5 (by norm_num)
    norm_num at h
    exact h
  simp only [row, ite_true, Bool.false_eq_true, ite_false, ex]
  apply late ey ey' _ _ (smallDust (s:=3/5) (by norm_num)).1 (smallDust (by norm_num)).2
  · apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by unfold g; positivity)
    rw [z5]; norm_num
  · apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [z5]; norm_num

lemma low_t (t : ℝ) (ht : 0 < t) (ht' : t ≤ 0.7) :
    0.028 < P (row 5 7415 16 32 32 t false (7/8)) -
      P (row 5 7415 16 32 32 t true (7/8)) := by
  have ex : g 16 (1/2) (7/8) = 1/8 := by
    unfold g
    rw [show (1:ℝ)-7/8/(1/2) = -(3/4) by norm_num, Real.rpow_neg (by norm_num),
      show (16:ℝ) = 2^(4:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have ey : g 32 t (7/8) ≤ 0.43 := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 32)
      (show (1:ℝ)-7/8/t ≤ -(1/4) by
        have := (le_div_iff₀ ht).mpr (show 5/4*t ≤ (7:ℝ)/8 by linarith)
        linarith)) _
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    have h := rootPow (x:=32) (by norm_num) 1 4 (by norm_num)
    norm_num at h
    rw [Real.rpow_neg (by norm_num), inv_pow, h]
    norm_num
  have z8 : (g 32 1 (7/8))^8 = 32 := by
    unfold g
    rw [show (1:ℝ)-7/8/1 = 1/8 by norm_num]
    have h := rootPow (x:=32) (by norm_num) 1 8 (by norm_num)
    norm_num at h
    exact h
  simp only [row, ite_true, Bool.false_eq_true, ite_false, ex]
  apply early (by unfold g; positivity) ey _ _ (smallDust (s:=7/8) (by norm_num)).1
    (smallDust (by norm_num)).2
  · apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by unfold g; positivity)
    rw [z8]; norm_num
  · apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [z8]; norm_num

def data3 (t : ℝ) (r : ℝ → ℝ) := (r (1/2), r t, r 1)

theorem lower (t : ℝ) (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (decode : ℝ × ℝ × ℝ → ℝ → ℝ) :
    ∃ (m p a b c : ℕ) (s : ℝ) (u : Bool),
      m*(1+a)*(1+b)*(1+c)+p = 99980 ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1/2 ≤ s ∧ s ≤ 1 ∧
      let r := row m p a b c t u
      0.014 < |decode (data3 t r) s - P (r s)| := by
  have ht0 : 0 < t := by linarith
  have bad (a b v : ℝ) (h : 0.028 < a-b) : 0.014 < |v-a| ∨ 0.014 < |v-b| := by
    by_contra! q
    linarith [(abs_le.mp q.1).1, (abs_le.mp q.2).2]
  rcases le_total t 0.7 with h|h
  · let r := row 5 7415 16 32 32 t
    have eq : data3 t (r true) = data3 t (r false) := collide _ _ _ _ _ _ ht0
    rcases bad _ _ (decode (data3 t (r false)) (7/8)) (low_t t ht0 h) with e|e
    · exact ⟨5,7415,16,32,32,7/8,false, by norm_num at e ⊢; exact e⟩
    · rw [← eq] at e
      exact ⟨5,7415,16,32,32,7/8,true, by norm_num at e ⊢; exact e⟩
  · let r := row 1 1310 32 45 64 t
    have eq : data3 t (r true) = data3 t (r false) := collide _ _ _ _ _ _ ht0
    rcases bad _ _ (decode (data3 t (r false)) (3/5)) (high_t t h ht') with e|e
    · rw [← eq] at e
      exact ⟨1,1310,32,45,64,3/5,true, by norm_num at e ⊢; exact e⟩
    · exact ⟨1,1310,32,45,64,3/5,false, by norm_num at e ⊢; exact e⟩

#print axioms lower

def tailSum (l : List ℝ) (s : ℝ) : ℝ := (l.map (fun x => exp (s*x))).sum
def Feas (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ l : List ℝ, l.length = n ∧ (∀ x ∈ l, x ≤ 0) ∧ ∀ s, tailSum l s = f s

lemma one : Feas 1 (fun _ => 1) := by
  exact ⟨[0], by simp, by simp, by simp [tailSum]⟩

lemma plus {a b : ℕ} {f g : ℝ → ℝ} (hf : Feas a f) (hg : Feas b g) :
    Feas (a+b) (fun s => f s + g s) := by
  obtain ⟨l,hl,nl,el⟩ := hf
  obtain ⟨r,hr,nr,er⟩ := hg
  refine ⟨l++r, by simp [hl,hr], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact nl x h
    · exact nr x h
  · intro s
    dsimp only
    rw [← el, ← er]
    simp [tailSum]

lemma copies (m : ℕ) {a : ℕ} {f : ℝ → ℝ} (hf : Feas a f) :
    Feas (m*a) (fun s => (m:ℝ)*f s) := by
  induction m with
  | zero => exact ⟨[], by simp, by simp, by simp [tailSum]⟩
  | succ m ih =>
    rw [Nat.succ_mul]
    simpa [add_mul] using plus ih hf

lemma shift (b : ℝ) (hb : b ≤ 0) {n : ℕ} {f : ℝ → ℝ} (hf : Feas n f) :
    Feas n (fun s => exp (s*b)*f s) := by
  obtain ⟨l,hl,nl,el⟩ := hf
  refine ⟨l.map (fun x => b+x), by simp [hl], ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact add_nonpos hb (nl y hy)
  · intro s
    dsimp only
    rw [← el]
    clear nl hl el
    induction l with
    | nil => simp [tailSum]
    | cons x l ih =>
      simp only [tailSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, mul_add s, Real.exp_add, mul_add]

lemma amplify {a n : ℕ} {t : ℝ} {f : ℝ → ℝ} (ha : 1 ≤ a) (ht : 0 < t) (hf : Feas n f) :
    Feas (a*n) (fun s => g a t s * f s) := by
  have ap : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ap' : (0:ℝ) < a := by linarith
  have he : ∀ s, g a t s = (a:ℝ)*exp (s*(-log a/t)) := by
    intro s
    unfold g
    rw [Real.rpow_def_of_pos ap', show log a*(1-s/t)=log a+s*(-log a/t) by ring,
      Real.exp_add, Real.exp_log ap']
  simp_rw [he, mul_assoc]
  exact copies a (shift _ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (Real.log_nonneg ap)) ht.le) hf)

lemma dustShift {n : ℕ} {f : ℝ → ℝ} (hf : Feas n f) :
    Feas n (fun s => dust s*f s) := by
  have he : ∀ s, dust s = exp (s*(-log (10^20))) := by
    intro s
    unfold dust
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 10^20)]
    congr 1
    ring
  simp_rw [he]
  exact shift _ (neg_nonpos.mpr (Real.log_nonneg (by norm_num))) hf

theorem realize (m p a b c : ℕ) (t : ℝ) (u : Bool)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ht : 0 < t) :
    Feas (m*(1+a)*(1+b)*(1+c)+p) (row m p a b c t u) := by
  have x := amplify ha (show (0:ℝ) < 1/2 by norm_num) one
  have y := amplify hb ht one
  have z := amplify hc (show (0:ℝ) < 1 by norm_num) one
  have ev := plus (plus (plus one (amplify ha (show (0:ℝ) < 1/2 by norm_num) y))
    (amplify ha (show (0:ℝ) < 1/2 by norm_num) z)) (amplify hb ht z)
  have od := plus (plus (plus x y) z)
    (amplify ha (show (0:ℝ) < 1/2 by norm_num) (amplify hb ht z))
  have pad := copies p (dustShift one)
  cases u
  · convert plus (copies m (plus od (dustShift ev))) pad using 1
    · ring
    · funext s
      simp only [row, B, E, O, Bool.false_eq_true, ite_false, mul_one]
      ring
  · convert plus (copies m (plus ev (dustShift od))) pad using 1
    · ring
    · funext s
      simp only [row, A, E, O, ite_true, mul_one]
      ring

theorem exact_obstruction (t : ℝ) (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (decode : ℝ × ℝ × ℝ → ℝ → ℝ) :
    ∃ (l : List ℝ) (s : ℝ), l.length = 99980 ∧ (∀ x ∈ l, x ≤ 0) ∧
    1/2 ≤ s ∧ s ≤ 1 ∧ 0.014 < |decode (data3 t (tailSum l)) s - P (tailSum l s)| := by
  obtain ⟨m,p,a,b,c,s,u,hc,ha,hb,hz,hs,hs',bad⟩ := lower t ht ht' decode
  obtain ⟨l,hl,nl,el⟩ := realize m p a b c t u ha hb hz (by linarith)
  refine ⟨l,s,hl.trans hc,nl,hs,hs',?_⟩
  rw [funext el]
  exact bad

def code (r : ℝ) := ⌊200 * √r + 1/2⌋₊

theorem rounded_obstruction (t : ℝ) (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (decode : ℕ × ℕ × ℕ → ℝ → ℝ) :
    ∃ (l : List ℝ) (s : ℝ), l.length = 99980 ∧ (∀ x ∈ l, x ≤ 0) ∧
    1/2 ≤ s ∧ s ≤ 1 ∧
    0.014 < |decode (code (tailSum l (1/2)), code (tailSum l t), code (tailSum l 1)) s -
      P (tailSum l s)| :=
  exact_obstruction t ht ht' (fun r => decode (code r.1, code r.2.1, code r.2.2))

#print axioms exact_obstruction
#print axioms rounded_obstruction

-- Independent integer test for the additional 1,2,4 menu.
def left124 (r : ℕ) := r^4 + 5460*r^2 + 16384
def right124 (r : ℕ) := 277*r^3 + 21568*r
def num124 (v : ℕ) := 4*255^3*v*2^48 + 12600*256^3*64^4
def den124 := 256^3 * 64^4 * 2^48

theorem menu :
    4*left124 1 + 12600 = 99980 ∧ left124 1 = right124 1 ∧
    left124 4 = right124 4 ∧ left124 16 = right124 16 ∧
    left124 256 = right124 256 ∧
    let a := num124 (left124 64)
    let b := num124 (right124 64)
    100*20*den124*b > 100*20*den124*a + 15*(20*den124+a)*(20*den124+b) := by
  decide
#print axioms menu
end Tail

