import Cyclic.Project
import Cyclic.Boundary
noncomputable section
namespace Cyclic
open Finset
variable {n : ℕ} {x F t : Pop n}

theorem update_commutes (ht : ∀ i, 0 < t i) (hx : Interior x) (hf : ∀ i, 0 < F i)
    (hm : 0 < ∑ i, x i * F i) (k : ℝ) (hk : 0 < k) :
    proj t (update x F) = update (proj t x) (k • F) := by
  let M := ∑ i, x i * F i
  let W := mass t x
  let S := ∑ i, x i * F i / t i
  have hw : 0 < W := mass_pos ht hx
  have hp : 0 < S := by
    have hn : (univ : Finset (Fin n)).Nonempty := by
      by_contra h
      simpa [not_nonempty_iff_eq_empty.mp h] using hx.2
    exact sum_pos (fun i _ => div_pos (mul_pos (hx.1 i) (hf i)) (ht i)) hn
  have e1 : mass t (update x F) = S / M := by
    simp only [mass,update,S,M,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intros
    ring
  have e2 : (∑ j, proj t x j * (k • F) j) = k * S / W := by
    simp only [proj,Pi.smul_apply,smul_eq_mul,W,S,div_eq_mul_inv,sum_mul,mul_sum]
    apply sum_congr rfl
    intros
    ring
  funext i
  rw [proj, e1, update, update, e2]
  change (x i * F i / M / t i) / (S/M) = x i / t i / W * (k*F i) / (k*S/W)
  have hm' : 0 < M := hm
  have hi := ht i
  field_simp

theorem Cycle.discrete_escape_step (g : Cycle) (h : g.positive) (hD : g.mat.det ≤ 0)
    (y : Pop 3) (hy : Interior y) (L : ℝ)
    (hf : ∀ i, 0 < L + fit (g.scale g.oneW).mat y i)
    (hn : y ≠ (g.scale g.oneW).eqPop) :
    let q := (g.scale g.oneW).eqPop
    KL q y < KL q (update y (fun i => L + fit (g.scale g.oneW).mat y i)) := by
  let b := g.scale g.oneW
  let q := b.eqPop
  let F := fun i => L + fit b.mat y i
  have hb : b.positive := g.scale_pos h _ (g.weights_pos h zero_le_one zero_le_one zero_le_one (.inl one_pos))
  have hq : Interior q := b.eq_interior hb
  have he (x : Pop 3) (hx : Interior x) : (∑ i, x i * F i) = L + pay b.mat x y := by
    simp only [F,mul_add,sum_add_distrib,← sum_mul,hx.2,one_mul,pay]
  have hm : 0 < ∑ i, y i * F i := sum_pos (fun i _ => mul_pos (hy.1 i) (hf i)) univ_nonempty
  apply kl_increase hq hy F hf hm
  · rw [he q hq, he y hy]
    apply add_le_add_right
    apply sub_nonneg.mp
    rw [gap hq (b.eq_nash hb) hy.simplex, g.isotropic _ (tangent_diff hy.simplex hq.simplex)]
    rw [g.det] at hD
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr hD) (sum_nonneg (fun _ _ => sq_nonneg _))) (by norm_num)
  · by_contra! eq
    apply hn
    apply b.unique_equal hb y hy.simplex
    · exact add_left_cancel ((eq 0).trans (eq 1).symm)
    · exact add_left_cancel ((eq 0).trans (eq 2).symm)
end Cyclic
