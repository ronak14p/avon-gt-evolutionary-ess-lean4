import Cyclic.Cone
noncomputable section
namespace Cyclic
open Finset
variable {n : ℕ}

def mass (t x : Pop n) := ∑ i, x i / t i
def proj (t x : Pop n) (i : Fin n) := (x i / t i) / mass t x

theorem mass_pos {t x : Pop n} (ht : ∀ i, 0 < t i) (hx : Interior x) : 0 < mass t x := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    simpa [not_nonempty_iff_eq_empty.mp h] using hx.2
  exact sum_pos (fun i _ => div_pos (hx.1 i) (ht i)) hn

theorem proj_interior {t x : Pop n} (ht : ∀ i, 0 < t i) (hx : Interior x) :
    Interior (proj t x) := by
  have hm := mass_pos ht hx
  refine ⟨fun i => div_pos (div_pos (hx.1 i) (ht i)) hm, ?_⟩
  simp only [proj, div_eq_mul_inv, ← sum_mul]
  simp only [mass,div_eq_mul_inv] at hm ⊢
  exact mul_inv_cancel₀ hm.ne'

theorem project_deriv (A B : Game n) (x : ℝ → Pop n) (s : ℝ) (t : Pop n)
    (ht : ∀ i, 0 < t i) (hx : Interior (x s))
    (hB : ∀ i j, B i j = A i j*t j)
    (hd : ∀ i, HasDerivAt (fun r => x r i) (field A (x s) i) s) (i : Fin n) :
    HasDerivAt (fun r => proj t (x r) i)
      (mass t (x s) * field B (proj t (x s)) i) s := by
  let W := mass t (x s)
  let y := proj t (x s)
  let P := pay A (x s) (x s)
  have hm : 0 < W := mass_pos ht hx
  have hf (j : Fin n) : fit A (x s) j = W * fit B y j := by
    simp only [fit,mul_sum]
    apply sum_congr rfl
    intro k _
    have he : y k = x s k / t k / W := rfl
    rw [hB, he]
    have hk := ht k
    field_simp
  have dh (j : Fin n) : HasDerivAt (fun r => x r j / t j)
      (W * (y j * (W * fit B y j - P))) s := by
    apply ((hd j).div_const (t j)).congr_deriv
    rw [field, hf, show y j = x s j / t j / W from rfl]
    unfold P
    have hj := ht j
    field_simp
  have dw : HasDerivAt (fun r => mass t (x r)) (W * (W * pay B y y - P)) s := by
    apply (HasDerivAt.fun_sum (u := univ) (fun j _ => dh j)).congr_deriv
    have he : ∑ j, y j = 1 := (proj_interior ht hx).2
    rw [← mul_sum]
    congr 1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, he,one_mul]
    rw [pay, mul_sum]
    congr 1
    apply sum_congr rfl
    intros
    ring
  apply ((dh i).fun_div dw hm.ne').congr_deriv
  change (W * (y i * (W * fit B y i - P)) * W - (x s i / t i) * (W * (W * pay B y y - P))) /
    W^2 = W * (y i * (fit B y i - pay B y y))
  rw [show x s i / t i = y i * W from (div_mul_cancel₀ _ hm.ne').symm]
  field_simp
  ring

theorem Cycle.trajectory (g : Cycle) (h : g.positive) (x : ℝ → Pop 3) (s : ℝ)
    (hx : Interior (x s)) (hd : ∀ i, HasDerivAt (fun r => x r i) (field g.mat (x s) i) s) :
    let q := (g.scale g.oneW).eqPop
    let y := fun r => proj g.oneW (x r)
    HasDerivAt (fun r => KL q (y r))
      (mass g.oneW (x s) * (-g.mat.det * (∑ i, ((y s - q) i)^2) / 2)) s := by
  have ht : ∀ i, 0 < g.oneW i := g.weights_pos h zero_le_one zero_le_one zero_le_one (.inl one_pos)
  rw [g.det]
  apply g.rate h (fun r => proj g.oneW (x r)) s _ (proj_interior ht hx)
  apply project_deriv g.mat _ x s g.oneW ht hx _ hd
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Cycle.mat,Cycle.scale]
end Cyclic
