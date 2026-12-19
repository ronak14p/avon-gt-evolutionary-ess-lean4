import Cyclic.Dynamics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Cyclic
open Finset Set

private theorem slope_sign {a b x y : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hx : a ≤ x) (hy : y ≤ b) (hlt : x < y) :
    ∃ t ∈ Ioo x y, (f x ≤ f y → 0 ≤ g t) ∧ (f y ≤ f x → g t ≤ 0) := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g hlt
    (fun u hu => (h u ⟨hx.trans hu.1,hu.2.trans hy⟩).continuousAt.continuousWithinAt)
    (fun u hu => h u ⟨hx.trans hu.1.le,hu.2.le.trans hy⟩)
  exact ⟨t,ht,by rw [e]; exact ⟨fun k => div_nonneg (sub_nonneg.mpr k) (by linarith),
    fun k => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (by linarith)⟩⟩

theorem fourth_test {a b x : ℝ} {f g h k l : ℝ → ℝ}
    (ha : a < 0) (hx : 0 < x) (hb : x < b)
    (d1 : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (d2 : ∀ t ∈ Icc a b, HasDerivAt g (h t) t)
    (d3 : ∀ t ∈ Icc a b, HasDerivAt h (k t) t) (d4 : ∀ t ∈ Icc a b, HasDerivAt k (l t) t)
    (hl : ∀ t ∈ Icc a b, l t < 0) (h0 : f 0 = 0) (hg : g 0 = 0)
    (h1 : 0 ≤ f a) (h2 : 0 ≤ f b) : 0 < f x := by
  by_contra! he
  obtain ⟨p,⟨p1,p2⟩,_,hp⟩ := slope_sign d1 le_rfl (hx.trans hb).le ha
  obtain ⟨q,⟨q1,q2⟩,_,hq⟩ := slope_sign d1 ha.le hb.le hx
  obtain ⟨r,⟨r1,r2⟩,hr,_⟩ := slope_sign d1 (ha.trans hx).le le_rfl hb
  obtain ⟨u,⟨u1,u2⟩,hu,_⟩ := slope_sign d2 p1.le (hx.trans hb).le p2
  obtain ⟨v,⟨v1,v2⟩,_,hv⟩ := slope_sign d2 ha.le (q2.trans hb).le q1
  obtain ⟨w,⟨w1,w2⟩,hw,_⟩ := slope_sign d2 (ha.trans q1).le r2.le (q2.trans r1)
  obtain ⟨s,⟨s1,s2⟩,_,hs⟩ := slope_sign d3 (p1.trans u1).le (by linarith : v ≤ b) (u2.trans v1)
  obtain ⟨t,⟨t1,t2⟩,ht,_⟩ := slope_sign d3 (ha.trans v1).le (w2.trans r2).le (v2.trans w1)
  obtain ⟨j,⟨j1,j2⟩,hj,_⟩ := slope_sign d4 (by linarith : a ≤ s) (by linarith : t ≤ b) (s2.trans t1)
  specialize hp (by linarith)
  specialize hq (by linarith)
  specialize hr (by linarith)
  specialize hu (by linarith)
  specialize hv (by linarith)
  specialize hw (by linarith)
  specialize hs (by linarith)
  specialize ht (by linarith)
  exact (hl j ⟨by linarith,by linarith⟩).not_ge (hj (by linarith))

variable {n : ℕ}
def moment (q z : Pop n) (j : ℕ) := ∑ i, q i * z i ^ j
def fourth (m u v w : ℝ) := m^4 - 6*m^2*u + 3*u^2 + 8*m*v - 6*w

theorem fourth_neg (q z : Pop n) (hq : Interior q) (hn : ∃ i, z i ≠ moment q z 1) :
    fourth (moment q z 1) (moment q z 2) (moment q z 3) (moment q z 4) < 0 := by
  let m := moment q z 1
  let V := moment q z 2 - m^2
  let R := fun x : ℝ => 3*(2*m*(x-m)+4/3*((x-m)^2-V))^2 + 2/3*(x-m)^4 + 7/3*V^2
  have hp : 0 < ∑ i, q i * R (z i) := by
    apply sum_pos'
    · intro i _
      apply mul_nonneg (hq.1 i).le
      unfold R
      positivity
    obtain ⟨i,hi⟩ := hn
    have hi' : 0 < (z i-m)^4 := by exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) 2 |>.trans_eq (by ring)
    refine ⟨i,mem_univ _,mul_pos (hq.1 i) ?_⟩
    unfold R
    positivity
  let C := R 0
  have E : (∑ i, q i * R (z i)) =
      6*moment q z 4 - 8*m*moment q z 3 + (-32/3*V)*moment q z 2 +
      (16/3*V*m)*moment q z 1 + C*(∑ i, q i) := by
    simp only [moment, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold C R
    ring
  rw [hq.2] at E
  rw [E] at hp
  unfold C R V m at hp
  unfold fourth
  linarith

variable (q u : Pop n) (L : ℝ)
def line (r : ℝ) (i : Fin n) := L + r*u i
def geo (r : ℝ) := Real.exp (∑ i, q i * Real.log (line u L r i))
def slopes (r : ℝ) (i : Fin n) := u i / line u L r i
def M (j : ℕ) (r : ℝ) := moment q (slopes u L r) j

theorem geo_deriv (r : ℝ) (hf : ∀ i, 0 < line u L r i) :
    HasDerivAt (geo q u L) (geo q u L r * M q u L 1 r) r := by
  have d (i : Fin n) : HasDerivAt (fun t => line u L t i) (u i) r := by
    simpa [line] using (((hasDerivAt_id' r).mul_const (u i)).const_add L)
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((d i).log (hf i).ne').const_mul (q i))
  apply hs.exp.congr_deriv
  simp [geo,M,moment,slopes]

theorem M_deriv (r : ℝ) (hf : ∀ i, 0 < line u L r i) (j : ℕ) :
    HasDerivAt (M q u L (j+1)) (-((j:ℝ)+1) * M q u L (j+2) r) r := by
  have d (i : Fin n) : HasDerivAt (fun t => line u L t i) (u i) r := by
    simpa [line] using (((hasDerivAt_id' r).mul_const (u i)).const_add L)
  have e (i : Fin n) : HasDerivAt (fun t => slopes u L t i) (-(slopes u L r i)^2) r := by
    apply ((hasDerivAt_const r (u i)).fun_div (d i) (hf i).ne').congr_deriv
    simp [slopes, div_mul_div_comm, neg_div, pow_two]
  have f (i : Fin n) : HasDerivAt (fun t => q i * (slopes u L t i)^(j+1))
      (-((j:ℝ)+1) * (q i * slopes u L r i ^ (j+2))) r := by
    apply (((e i).pow (j+1)).const_mul (q i)).congr_deriv
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_add]
    ring
  unfold M moment
  rw [mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => f i)

set_option maxHeartbeats 800000 in
theorem chord_descent (hq : Interior q) (hu : ∃ i j, u i ≠ u j) (hL : 0 < L)
    (K a b x : ℝ) (ha : a < 0) (hx : 0 < x) (hb : x < b)
    (hf : ∀ t ∈ Icc a b, ∀ i, 0 < line u L t i)
    (h1 : L + a * moment q u 1 + K*a^2 ≤ geo q u L a)
    (h2 : L + b * moment q u 1 + K*b^2 ≤ geo q u L b) :
    L + x * moment q u 1 + K*x^2 < geo q u L x := by
  let G := geo q u L
  let m := M q u L 1
  let v := M q u L 2
  let w := M q u L 3
  let f := fun t => G t - (L + t * moment q u 1 + K*t^2)
  let g := fun t => G t*m t - (moment q u 1 + 2*K*t)
  let h := fun t => G t*(m t^2 - v t) - 2*K
  let k := fun t => G t*(m t^3 - 3*m t*v t + 2*w t)
  let l := fun t => G t*fourth (m t) (v t) (w t) (M q u L 4 t)
  have dm (t) (ht : t ∈ Icc a b) : HasDerivAt m (-v t) t := by
    simpa [m,v] using M_deriv q u L t (hf t ht) 0
  have dv (t) (ht : t ∈ Icc a b) : HasDerivAt v (-2*w t) t := by
    apply (M_deriv q u L t (hf t ht) 1).congr_deriv
    norm_num [w]
  have dw (t) (ht : t ∈ Icc a b) : HasDerivAt w (-3*M q u L 4 t) t := by
    apply (M_deriv q u L t (hf t ht) 2).congr_deriv
    norm_num
  have dG (t) (ht : t ∈ Icc a b) : HasDerivAt G (G t*m t) t := geo_deriv q u L t (hf t ht)
  have G0 : G 0 = L := by
    simp [G, geo,line,← sum_mul,hq.2,Real.exp_log hL]
  rw [← sub_pos]
  apply fourth_test (g := g) (h := h) (k := k) (l := l) ha hx hb
  · intro t ht
    have dt := hasDerivAt_id' t
    apply ((dG t ht).fun_sub (((dt.mul_const (moment q u 1)).const_add L).fun_add
      ((dt.pow 2).const_mul K))).congr_deriv
    norm_num [g]
    ring
  · intro t ht
    apply (((dG t ht).fun_mul (dm t ht)).fun_sub
      (((hasDerivAt_id' t).const_mul (2*K)).const_add (moment q u 1))).congr_deriv
    unfold h
    ring
  · intro t ht
    apply (((dG t ht).fun_mul (((dm t ht).pow 2).fun_sub (dv t ht))).sub_const (2*K)).congr_deriv
    norm_num [k]
    ring
  · intro t ht
    apply ((dG t ht).fun_mul ((((dm t ht).pow 3).fun_sub
      (((dm t ht).const_mul 3).fun_mul (dv t ht))).fun_add ((dw t ht).const_mul 2))).congr_deriv
    norm_num [l,fourth]
    ring
  · intro t ht
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    apply fourth_neg q _ hq
    by_contra! he
    obtain ⟨i,j,hij⟩ := hu
    have eq := (he i).trans (he j).symm
    unfold slopes at eq
    have e := (div_eq_div_iff (hf t ht i).ne' (hf t ht j).ne').mp eq
    unfold line at e
    apply hij
    apply mul_left_cancel₀ hL.ne'
    linarith
  · change G 0 - _ = 0
    simp [G0]
  · have hm : m 0 = moment q u 1 / L := by
      simp [m,M,moment,slopes,line,div_eq_mul_inv,← mul_assoc,← sum_mul]
    simp [g,G0,hm,mul_div_cancel₀ _ hL.ne']
  · exact sub_nonneg.mpr h1
  · exact sub_nonneg.mpr h2
end Cyclic
