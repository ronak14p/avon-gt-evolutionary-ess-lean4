import Cyclic.ESS
noncomputable section
namespace Cyclic
open Finset
variable {n : ℕ} {p x : Pop n} {A : Game n}

def KL (q y : Pop n) := ∑ i, q i * (Real.log (q i) - Real.log (y i))
def field (A : Game n) (y : Pop n) (i : Fin n) := y i * (fit A y i - pay A y y)

theorem kl_rate (q : Pop n) (hq : Simplex q) (y : ℝ → Pop n) (s c : ℝ)
    (hy : Interior (y s))
    (hd : ∀ i, HasDerivAt (fun t => y t i) (c * field A (y s) i) s) :
    HasDerivAt (fun t => KL q (y t)) (c * (pay A (y s) (y s) - pay A q (y s))) s := by
  have h (i : Fin n) : HasDerivAt (fun t => q i * (Real.log (q i) - Real.log (y t i)))
      (c * (q i * pay A (y s) (y s) - q i * fit A (y s) i)) s := by
    convert (((hd i).log (hy.1 i).ne').const_sub (Real.log (q i))).const_mul (q i) using 1 <;> try rfl
    unfold field
    have hi := (hy.1 i).ne'
    field_simp
    ring
  have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => h i)
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, hq.2, one_mul] at hs
  exact hs

theorem equal_nash (hp : Simplex p) (v : ℝ) (h : ∀ i, fit A p i = v) : Nash A p := by
  refine ⟨hp, fun y hy => ?_⟩
  simp only [pay, h, ← sum_mul, hp.2, hy.2, le_refl]

theorem potential_rate (ha : ∀ i j, A i j = A j i) (y : ℝ → Pop n) (s : ℝ)
    (hy : Simplex (y s)) (hd : ∀ i, HasDerivAt (fun t => y t i) (field A (y s) i) s) :
    HasDerivAt (fun t => pay A (y t) (y t))
      (2 * ∑ i, y s i * (fit A (y s) i - pay A (y s) (y s))^2) s := by
  let z := field A (y s)
  have hf (i : Fin n) : HasDerivAt (fun t => fit A (y t) i) (fit A z i) s :=
    HasDerivAt.fun_sum (fun j _ => (hd j).const_mul (A i j))
  have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => (hd i).fun_mul (hf i))
  rw [sum_add_distrib] at hs
  have he : pay A (y s) z = pay A z (y s) := by
    simp only [pay, fit, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [ha j i]
    ring
  have hz : ∑ i, z i = 0 := by
    simp only [z, field, mul_sub, sum_sub_distrib, ← sum_mul, hy.2, one_mul]
    exact sub_self _
  have hv : (∑ i, y s i * (fit A (y s) i - pay A (y s) (y s))^2) = pay A z (y s) := by
    calc
      _ = ∑ i, (z i * fit A (y s) i - z i * pay A (y s) (y s)) := by
        apply sum_congr rfl
        intros
        simp only [z, field]
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]; rfl
  rw [hv, two_mul, ← he]
  change HasDerivAt _ (pay A z (y s) + pay A (y s) z) s at hs
  rwa [he] at *

theorem potential_step (ha : ∀ i j, A i j = A j i) (x : Pop n) (h : ℝ) :
    pay A (x + h • field A x) (x + h • field A x) - pay A x x =
      h * (2 * pay A (field A x) x + h * pay A (field A x) (field A x)) := by
  have he : pay A x (field A x) = pay A (field A x) x := by
    simp only [pay, fit, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [ha j i]
    ring
  rw [pay_left, pay_right, pay_right, he]
  ring

def update (y F : Pop n) (i : Fin n) := y i * F i / (∑ j, y j * F j)

theorem kl_step (hq : Simplex p) (hx : Interior x) (F : Pop n) (hf : ∀ i, 0 < F i)
    (hm : 0 < ∑ i, x i * F i) :
    KL p (update x F) - KL p x = Real.log (∑ i, x i * F i) - ∑ i, p i * Real.log (F i) := by
  let M := ∑ i, x i * F i
  calc
    _ = ∑ i, (p i * Real.log M - p i * Real.log (F i)) := by
      rw [KL, KL, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [update, Real.log_div (mul_pos (hx.1 i) (hf i)).ne' hm.ne',
        Real.log_mul (hx.1 i).ne' (hf i).ne']
      unfold M
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, hq.2, one_mul]

theorem kl_increase (hq : Interior p) (hx : Interior x) (F : Pop n) (hf : ∀ i, 0 < F i)
    (hm : 0 < ∑ i, x i * F i) (h : (∑ i, p i * F i) ≤ ∑ i, x i * F i)
    (hne : ∃ i, F i ≠ ∑ j, x j * F j) : KL p x < KL p (update x F) := by
  let M := ∑ i, x i * F i
  have ht (i : Fin n) : 0 < F i / M := div_pos (hf i) hm
  have hi : (∑ i, p i * Real.log (F i / M)) < ∑ i, p i * (F i / M - 1) := by
    apply sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ht i)) (hq.1 i).le
    obtain ⟨i, he⟩ := hne
    exact ⟨i, mem_univ _, mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (ht i)
      (fun e => he ((div_eq_one_iff_eq hm.ne').mp e))) (hq.1 i)⟩
  have hj : (∑ i, p i * (F i / M - 1)) ≤ 0 := by
    simp only [mul_sub, mul_one, div_eq_mul_inv, ← mul_assoc, sum_sub_distrib, ← sum_mul, hq.2]
    rw [← div_eq_mul_inv]
    exact sub_nonpos.mpr ((div_le_one hm).mpr h)
  have hk := hi.trans_le hj
  have hlog (i : Fin n) : Real.log (F i / M) = Real.log (F i) - Real.log M := Real.log_div (hf i).ne' hm.ne'
  simp only [hlog, mul_sub, sum_sub_distrib, ← sum_mul,
    hq.2, one_mul] at hk
  rw [← sub_pos, kl_step hq.simplex hx F hf hm]
  exact sub_pos.mpr (sub_neg.mp hk)

end Cyclic
