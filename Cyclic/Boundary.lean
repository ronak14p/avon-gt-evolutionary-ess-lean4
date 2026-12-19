import Cyclic.Chord
import Mathlib.Tactic.FunProp
noncomputable section
namespace Cyclic
open Finset
variable {n : ℕ} {q x : Pop n} {A : Game n}

def Boundary (p : Pop n) := Simplex p ∧ ∃ i, p i = 0

theorem endpoint (hp : Interior q) (z : Pop n) (hz : ∑ i, z i = 0) (hn : z ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Boundary (q + t • z) := by
  let S := univ.filter (fun i => z i < 0)
  have hs : S.Nonempty := by
    by_contra he
    have hi (i : Fin n) : 0 ≤ z i := le_of_not_gt (fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    apply hn
    funext i
    exact ((hi i).eq_or_lt.resolve_right (fun h => hz.not_gt (sum_pos' (fun j _ => hi j) ⟨i,mem_univ _,h⟩))).symm
  obtain ⟨k,hk,hmin⟩ := exists_min_image S (fun i => q i / (-z i)) hs
  let t := q k / (-z k)
  have hk' := (mem_filter.mp hk).2
  have ht : 0 < t := div_pos (hp.1 k) (neg_pos.mpr hk')
  refine ⟨t,ht,⟨?_,?_⟩,k,?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_ge (z i) 0 with h|h
    · have hi : t*(-z i) ≤ q i := (le_div_iff₀ (neg_pos.mpr h)).mp
        (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith
    exact add_nonneg (hp.1 i).le (mul_nonneg ht.le h)
  · simp [sum_add_distrib,← mul_sum,hp.2,hz]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : t*(-z k) = q k := div_mul_cancel₀ _ (neg_ne_zero.mpr hk'.ne)
    linarith

theorem edge_suffices (hq : Interior q) (hx : Interior x) (hne : x ≠ q)
    (hpos : ∀ y, Simplex y → ∀ i, 0 < fit A y i)
    (heq : ∀ i, fit A q i = pay A q q)
    (hsep : ∃ i j, fit A x i ≠ fit A x j)
    (hedge : ∀ y, Boundary y → pay A y y ≤ Real.exp (∑ i, q i * Real.log (fit A y i))) :
    KL q (update x (fit A x)) < KL q x := by
  let z := x-q
  let y := fun t : ℝ => q + t • z
  let L := pay A q q
  let u := fit A z
  have hz : ∑ i, z i = 0 := tangent_diff hx.simplex hq.simplex
  obtain ⟨s,hs,hs'⟩ := endpoint hq (-z) (by simp [sum_neg_distrib,hz])
    (neg_ne_zero.mpr (sub_ne_zero.mpr hne))
  obtain ⟨t,ht,ht'⟩ := endpoint hx z hz (sub_ne_zero.mpr hne)
  have ha : Boundary (y (-s)) := by simpa [y] using hs'
  have y1 : y 1 = x := by simp [y,z]
  have hb : Boundary (y (1+t)) := by
    unfold y
    rw [add_smul, ← add_assoc, show q + (1:ℝ) • z = x from y1]
    exact ht'
  have hy (r : ℝ) (hr : r ∈ Set.Icc (-s) (1+t)) : Simplex (y r) := by
    constructor
    · intro i
      have lo := ha.1.1 i
      have hi := hb.1.1 i
      simp only [y,Pi.add_apply, Pi.smul_apply, smul_eq_mul] at lo hi ⊢
      rcases le_total 0 (z i) with h|h
      · exact lo.trans (add_le_add_right (mul_le_mul_of_nonneg_right hr.1 h) _)
      · exact hi.trans (add_le_add_right (mul_le_mul_of_nonpos_right hr.2 h) _)
    · simp [y,sum_add_distrib,← mul_sum,hq.2,hz]
  have hf (r : ℝ) (i : Fin n) : fit A (y r) i = line u L r i := by
    rw [line, show L = fit A q i from (heq i).symm]
    simp only [fit,y,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  have hp (r : ℝ) : pay A (y r) (y r) = L + r * moment q u 1 + pay A z z*r^2 := by
    have he : pay A z q = 0 := by unfold pay; simp only [heq,← sum_mul,hz,zero_mul]
    have hm : moment q u 1 = pay A q z := by simp [moment,pay,u]
    unfold y
    rw [pay_left,pay_right,pay_right,he,hm]
    unfold L
    ring
  have he (r : ℝ) (hr : Boundary (y r)) :
      L + r * moment q u 1 + pay A z z*r^2 ≤ geo q u L r := by
    simpa only [hp,hf,geo] using hedge _ hr
  obtain ⟨i,j,hij⟩ := hsep
  have hu : u i ≠ u j := by
    intro h
    apply hij
    rw [← y1, hf, hf, line, line, h]
  have hL : 0 < L := (hpos q hq.simplex i).trans_eq (heq i)
  have hc := chord_descent q u L hq ⟨i,j,hu⟩ hL (pay A z z) (-s) (1+t) 1 (by linarith)
    one_pos (by linarith) (fun r hr k => (hf r k) ▸ hpos _ (hy r hr) k) (he _ ha) (he _ hb)
  rw [← hp, geo] at hc
  simp_rw [← hf, y1] at hc
  have hm : 0 < pay A x x := sum_pos' (fun k _ =>
    (mul_pos (hx.1 k) (hpos _ hx.simplex k)).le) ⟨i,mem_univ _,mul_pos (hx.1 i) (hpos _ hx.simplex i)⟩
  rw [← sub_neg, kl_step hq.simplex hx _ (hpos _ hx.simplex) hm]
  exact sub_neg.mpr ((Real.log_lt_iff_lt_exp hm).mpr hc)

open Filter Topology
theorem boundary_iff (hq : Interior q)
    (hpos : ∀ y, Simplex y → ∀ i, 0 < fit A y i)
    (heq : ∀ i, fit A q i = pay A q q)
    (hsep : ∀ y, Interior y → y ≠ q → ∃ i j, fit A y i ≠ fit A y j) :
    (∀ y, Boundary y → pay A y y ≤ Real.exp (∑ i, q i * Real.log (fit A y i))) ↔
    (∀ x, Interior x → x ≠ q → KL q (update x (fit A x)) < KL q x) := by
  refine ⟨fun h y hy hn => edge_suffices hq hy hn hpos heq (hsep y hy hn) h, ?_⟩
  intro h y hy
  obtain ⟨k,hk⟩ := hy.2
  let u : ℝ → Pop n := fun r i => (1-r)*y i+r*q i
  have hu : u 0 = y := by funext i; simp [u]
  have hfit (i : Fin n) : ContinuousAt (fun r => fit A (u r) i) 0 := by
    unfold fit u
    fun_prop
  have hlog (i : Fin n) : ContinuousAt (fun r => Real.log (fit A (u r) i)) 0 :=
    (hfit i).log (by rw [hu]; exact (hpos y hy.1 i).ne')
  have hc : ContinuousAt (fun r => pay A (u r) (u r)) 0 := by
    unfold pay fit u
    fun_prop
  have hd : ContinuousAt (fun r => Real.exp (∑ i, q i * Real.log (fit A (u r) i))) 0 := by
    fun_prop
  suffices pay A (u 0) (u 0) ≤ Real.exp (∑ i, q i * Real.log (fit A (u 0) i)) by
    rwa [hu] at this
  apply le_of_tendsto_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (hd.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with r hr
  have hi : Interior (u r) := by
    refine ⟨fun i => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2.le) (hy.1.1 i))
      (mul_pos hr.1 (hq.1 i)), ?_⟩
    simp [u,sum_add_distrib,← mul_sum,hq.2,hy.1.2]
  have hn : u r ≠ q := by
    intro e
    have he := congrFun e k
    simp only [u,hk,mul_zero,zero_add] at he
    exact (mul_lt_of_lt_one_left (hq.1 k) hr.2).ne he
  have hm : 0 < pay A (u r) (u r) := sum_pos' (fun i _ =>
    (mul_pos (hi.1 i) (hpos _ hi.simplex i)).le) ⟨k,mem_univ _,mul_pos (hi.1 k) (hpos _ hi.simplex k)⟩
  have hi' := h _ hi hn
  rw [← sub_neg, kl_step hq.simplex hi _ (hpos _ hi.simplex) hm] at hi'
  exact ((Real.log_lt_iff_lt_exp hm).mp (sub_neg.mp hi')).le
end Cyclic
