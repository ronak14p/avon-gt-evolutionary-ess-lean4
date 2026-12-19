import Cyclic.Project
import Cyclic.Boundary
noncomputable section
namespace Cyclic
open Finset Filter Topology
variable {n : ℕ} {q x : Pop n}

theorem scalar_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ua : a ≤ 1) (ub : b ≤ 1) :
    (b-a)^2 ≤ 4*(a*(Real.log a - Real.log b) - a + b) := by
  have pa := Real.sqrt_pos.mpr ha
  have pb := Real.sqrt_pos.mpr hb
  have e := Real.log_le_sub_one_of_pos (div_pos pb pa)
  rw [Real.log_div pb.ne' pa.ne', Real.log_sqrt hb.le, Real.log_sqrt ha.le] at e
  have h := mul_le_mul_of_nonneg_left e ha.le
  have he : a * (Real.sqrt b / Real.sqrt a - 1) = Real.sqrt a * Real.sqrt b - a := by
    rw [mul_sub,mul_one,← mul_div_assoc]
    congr 1
    apply (div_eq_iff pa.ne').mpr
    nlinarith [congrArg (fun r => r * Real.sqrt b) (Real.sq_sqrt ha.le)]
  rw [he] at h
  have h1 : (Real.sqrt b - Real.sqrt a)^2 ≤ a*(Real.log a - Real.log b) - a + b := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have h2 : (Real.sqrt b + Real.sqrt a)^2 ≤ 4 := by
    nlinarith [Real.sqrt_le_one.mpr ua, Real.sqrt_le_one.mpr ub]
  have h3 : b-a = (Real.sqrt b - Real.sqrt a)*(Real.sqrt b + Real.sqrt a) := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  calc
    _ = (Real.sqrt b - Real.sqrt a)^2 * (Real.sqrt b + Real.sqrt a)^2 := by rw [h3,mul_pow]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sqrt b - Real.sqrt a))]

def radius (q x : Pop n) := ∑ i, ((x-q) i)^2
theorem radius_nonneg (q x : Pop n) : 0 ≤ radius q x := sum_nonneg (fun _ _ => sq_nonneg _)
theorem radius_small {r : ℝ} (hr : 0 < r) (h : radius q x < r^2) : dist x q < r := by
  apply (dist_pi_lt_iff hr).mpr
  intro i
  rw [Real.dist_eq]
  exact abs_lt_of_sq_lt_sq ((single_le_sum (f := fun j => ((x-q) j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans_lt h) hr.le

theorem radius_le (hq : Interior q) (hx : Interior x) : radius q x ≤ 4*KL q x := by
  have hu {y : Pop n} (hy : Interior y) (i) : y i ≤ 1 :=
    (single_le_sum (f := y) (fun j _ => (hy.1 j).le) (mem_univ i)).trans_eq hy.2
  have h := sum_le_sum (s := univ) (fun i _ => scalar_entropy (hq.1 i) (hx.1 i) (hu hq i) (hu hx i))
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hq.2,hx.2,sub_add_cancel] at h
  exact h

theorem separated (hq : Interior q) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : Pop n, e ≤ KL q y → d ≤ radius q y := by
  have hlog (i : Fin n) : ContinuousAt (fun y : Pop n => Real.log (y i)) q :=
    (continuousAt_apply i q).log (hq.1 i).ne'
  have hc : ContinuousAt (KL q) q := by
    exact tendsto_finsetSum (f := fun i (y : Pop n) => q i * (Real.log (q i) - Real.log (y i)))
      (a := fun i => q i * (Real.log (q i) - Real.log (q i))) (x := 𝓝 q) univ
      (fun i _ => (((continuousAt_const (y := Real.log (q i))).sub (hlog i)).const_mul (q i)).tendsto)
  obtain ⟨r,hr,hu⟩ := Metric.continuousAt_iff.mp hc e he
  refine ⟨r^2,by positivity,fun y hy => ?_⟩
  by_contra! h
  have hi := hu (radius_small hr h)
  rw [Real.dist_eq,show KL q q = 0 by simp [KL],sub_zero] at hi
  exact (hy.trans (le_abs_self _)).not_gt hi

theorem limit_law (hq : Interior q) (y : ℝ → Pop n) (hy : ∀ t, Interior (y t))
    (W : ℝ → ℝ) (m D : ℝ) (hm : 0 < m) (hw : ∀ t, m ≤ W t)
    (hd : ∀ t, HasDerivAt (fun s => KL q (y s)) (W t * (-D * radius q (y t) / 2)) t) :
    (0 < D → Tendsto y atTop (𝓝 q)) ∧
    (D = 0 → ∀ t, KL q (y t) = KL q (y 0)) ∧
    (D < 0 → y 0 ≠ q → Tendsto (fun s => KL q (y s)) atTop atTop) := by
  let H := fun s => KL q (y s)
  have mean (t : ℝ) (ht : 0 < t) :
      ∃ c ∈ Set.Ioo 0 t, H t = H 0 + t * (W c * (-D * radius q (y c) / 2)) := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope H _ ht
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    rw [sub_zero,eq_div_iff ht.ne'] at he
    exact ⟨c,hc,by linarith⟩
  have hn (t : ℝ) : 0 ≤ H t := by
    unfold H
    linarith [radius_nonneg q (y t),radius_le hq (hy t)]
  have hw' (t) := hm.trans_le (hw t)
  constructor
  · intro hD
    have hA : Antitone H := antitone_of_hasDerivAt_nonpos hd (fun t =>
      mul_nonpos_of_nonneg_of_nonpos (hw' t).le (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (radius_nonneg q _)) (by norm_num)))
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨d,hp,hsep⟩ := separated hq (by positivity : 0 < e^2/4)
    let K := m*D*d/2
    have hK : 0 < K := by unfold K; positivity
    refine ⟨H 0/K+1,fun t ht => radius_small he ?_⟩
    have ht' : H 0/K < t := by linarith
    have ht0 := (div_nonneg (hn 0) hK.le).trans_lt ht'
    obtain ⟨c,hc,hc'⟩ := mean t ht0
    by_contra! hh
    have hdc := hsep (y c) (le_trans (show e^2/4 ≤ H t by
      unfold H; linarith [radius_le hq (hy t)]) (hA hc.2.le))
    have hi := mul_le_mul_of_nonneg_right
      (mul_le_mul (hw c) hdc hp.le (hw' c).le) hD.le
    have hi' : W c * (-D * radius q (y c) / 2) ≤ -K := by unfold K; linarith
    linarith [mul_le_mul_of_nonneg_left hi' ht0.le,(div_lt_iff₀ hK).mp ht',hn t]
  constructor
  · intro hD t
    have hA : Antitone H := antitone_of_hasDerivAt_nonpos hd (fun u => by simp [hD])
    have hM : Monotone H := monotone_of_hasDerivAt_nonneg hd (fun u => by simp [hD])
    rcases le_total 0 t with h|h
    · exact le_antisymm (hA h) (hM h)
    exact le_antisymm (hM h) (hA h)
  · intro hD he
    have hM : Monotone H := monotone_of_hasDerivAt_nonneg hd (fun t =>
      mul_nonneg (hw' t).le (div_nonneg (mul_nonneg (by linarith) (radius_nonneg q _)) (by norm_num)))
    have he' : 0 < H 0 := by
      have hr : 0 < radius q (y 0) := by
        apply sum_pos' (fun _ _ => sq_nonneg _)
        by_contra! hh
        apply he
        funext i
        have h := hh i (mem_univ i)
        simp only [Pi.sub_apply] at h
        nlinarith
      unfold H
      linarith [radius_le hq (hy 0)]
    obtain ⟨d,hp,hsep⟩ := separated hq he'
    let K := m*(-D)*d/2
    have hK : 0 < K := by unfold K; have : 0 < -D := by linarith
                          positivity
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_gt_atTop (max 0 (b/K))] with t ht
    have ht0 := (le_max_left _ _).trans_lt ht
    obtain ⟨c,hc,hc'⟩ := mean t ht0
    have hdc := hsep (y c) (hM hc.1.le)
    have hi := mul_le_mul_of_nonneg_right
      (mul_le_mul (hw c) hdc hp.le (hw' c).le) (neg_nonneg.mpr hD.le)
    have hi' : K ≤ W c * (-D * radius q (y c) / 2) := by unfold K; linarith
    change b ≤ H t
    linarith [mul_le_mul_of_nonneg_left hi' ht0.le,(div_lt_iff₀ hK).mp ((le_max_right _ _).trans_lt ht)]

theorem Cycle.trichotomy (g : Cycle) (h : g.positive) (x : ℝ → Pop 3)
    (hx : ∀ s, Interior (x s))
    (hd : ∀ s i, HasDerivAt (fun r => x r i) (field g.mat (x s) i) s) :
    let q := (g.scale g.oneW).eqPop
    let y := fun r => proj g.oneW (x r)
    (0 < g.mat.det → Tendsto y atTop (𝓝 q)) ∧
    (g.mat.det = 0 → ∀ t, KL q (y t) = KL q (y 0)) ∧
    (g.mat.det < 0 → y 0 ≠ q → Tendsto (fun s => KL q (y s)) atTop atTop) := by
  have ht : ∀ i, 0 < g.oneW i := g.weights_pos h zero_le_one zero_le_one zero_le_one (.inl one_pos)
  have hq := eq_interior _ (g.scale_pos h _ ht)
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => 1 / g.oneW i) univ_nonempty
  have hm : 0 < 1 / g.oneW k := one_div_pos.mpr (ht _)
  have hw (s : ℝ) : 1 / g.oneW k ≤ mass g.oneW (x s) := by
    calc
      _ = ∑ i, x s i * (1 / g.oneW k) := by rw [← sum_mul,(hx s).2,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hk i hi) ((hx s).1 i).le
  exact limit_law hq _ (fun s => proj_interior ht (hx s)) _ _ g.mat.det hm hw
    (fun s => g.trajectory h x s (hx s) (hd s))

theorem escape (hq : Interior q) (y : ℝ → Pop n)
    (h : Tendsto (fun s => KL q (y s)) atTop atTop) (e : ℝ) (he : 0 < e) :
    ∀ᶠ s in atTop, ∃ i, y s i < e := by
  filter_upwards [h.eventually (eventually_gt_atTop (-Real.log e))] with s hs
  by_contra! hn
  have hi : KL q (y s) ≤ ∑ i, q i * (-Real.log e) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hq.1 i).le
    have hu := (single_le_sum (f := q) (fun j _ => (hq.1 j).le) (mem_univ i)).trans_eq hq.2
    linarith [Real.log_nonpos (hq.1 i).le hu,Real.log_le_log he (hn i)]
  rw [← sum_mul,hq.2,one_mul] at hi
  exact hs.not_ge hi
end Cyclic
