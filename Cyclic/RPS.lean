import Cyclic.Dynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Cyclic
open Finset

structure Cycle where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace Cycle
variable (g : Cycle)

def positive := 0 < g.a ∧ 0 < g.b ∧ 0 < g.c ∧ 0 < g.d ∧ 0 < g.e ∧ 0 < g.f
def mat : Game 3 := !![0,-g.b,g.c; g.a,0,-g.d; -g.e,g.f,0]
def D := g.a*g.f*g.c - g.b*g.d*g.e
theorem det : g.mat.det = g.D := by
  simp [Matrix.det_fin_three, mat, D]
  ring

def scale (t : Pop 3) : Cycle :=
  ⟨g.a*t 0,g.b*t 1,g.c*t 2,g.d*t 2,g.e*t 0,g.f*t 1⟩
def weights (r s u : ℝ) : Pop 3 :=
  ![g.f*g.c*r+g.b*g.c*s+g.b*g.d*u, g.d*g.e*r+g.a*g.c*s+g.a*g.d*u,
     g.e*g.f*r+g.b*g.e*s+g.a*g.f*u]
def oneW := g.weights 1 1 1
def edges : Pop 3 := ![g.a-g.b, g.f-g.d, g.c-g.e]

theorem scale_pos (h : g.positive) (t : Pop 3) (ht : ∀ i, 0 < t i) : (g.scale t).positive := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  simp only [positive, scale]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem weights_pos (h : g.positive) {r s u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hn : 0 < r ∨ 0 < s ∨ 0 < u) : ∀ i, 0 < g.weights r s u i := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  intro i
  fin_cases i <;> simp [weights] <;> rcases hn with h|h|h <;> positivity

theorem forward (r s u : ℝ) :
    (g.scale (g.weights r s u)).edges = ![g.D*r,g.D*s,g.D*u] := by
  funext i
  fin_cases i <;> simp [scale, edges, weights, D] <;> ring

theorem inverse (t : Pop 3) :
    g.weights ((g.scale t).edges 0) ((g.scale t).edges 1) ((g.scale t).edges 2) = g.D • t := by
  funext i
  fin_cases i <;> simp [scale, edges, weights, D] <;> ring

def m := g.d*g.f+g.c*g.f+g.b*g.d
def l := g.d*g.e+g.c*g.e+g.a*g.c
def k := g.a*g.f+g.b*g.e+g.a*g.b
def total := g.m+g.l+g.k
def eqPop : Pop 3 := ![g.m/g.total,g.l/g.total,g.k/g.total]

theorem masses (h : g.positive) : 0 < g.m ∧ 0 < g.l ∧ 0 < g.k ∧ 0 < g.total := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  unfold total m l k
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem eq_interior (h : g.positive) : Interior g.eqPop := by
  obtain ⟨hm,hl,hk,ht⟩ := g.masses h
  constructor
  · intro i
    fin_cases i <;> simp [eqPop] <;> positivity
  · simp only [Fin.sum_univ_three, eqPop, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← add_div]
    exact div_self ht.ne'

theorem equalizer (h : g.positive) (i : Fin 3) : fit g.mat g.eqPop i = g.D / g.total := by
  have ht := (g.masses h).2.2.2
  fin_cases i <;> simp [fit, mat, Fin.sum_univ_three, eqPop] <;> field_simp <;>
    simp only [m,l,k,D] <;> ring

theorem eq_nash (h : g.positive) : Nash g.mat g.eqPop :=
  equal_nash (g.eq_interior h).simplex _ (g.equalizer h)

theorem unique_equal (h : g.positive) (x : Pop 3) (hx : Simplex x)
    (h1 : fit g.mat x 0 = fit g.mat x 1) (h2 : fit g.mat x 0 = fit g.mat x 2) :
    x = g.eqPop := by
  have ht := (g.masses h).2.2.2
  have hs := hx.2
  simp [fit, mat, Fin.sum_univ_three] at h1 h2 hs
  have e1 : g.total*x 0 = g.m := by
    unfold total m l k
    linear_combination (g.d*g.f+g.c*g.f+g.b*g.d)*hs - (g.b+g.c+g.f)*h1 + (g.b+g.c+g.d)*h2
  have e2 : g.total*x 1 = g.l := by
    unfold total m l k
    linear_combination (g.d*g.e+g.c*g.e+g.a*g.c)*hs + (g.c-g.e)*h1 - (g.a+g.c+g.d)*h2
  have e3 : g.total*x 2 = g.k := by
    unfold total m l k
    linear_combination (g.a*g.f+g.b*g.e+g.a*g.b)*hs + (g.b+g.f+g.e)*h1 + (g.a-g.b)*h2
  funext i
  fin_cases i <;> simp [eqPop, eq_div_iff ht.ne'] <;> linarith

theorem form (z : Pop 3) : pay g.mat z z =
    g.edges 0*z 0*z 1 + g.edges 1*z 1*z 2 + g.edges 2*z 2*z 0 := by
  simp [pay, fit, mat, edges, Fin.sum_univ_three]
  ring

theorem isotropic (z : Pop 3) (hz : ∑ i, z i = 0) :
    pay (g.scale g.oneW).mat z z = -g.D * (∑ i, (z i)^2) / 2 := by
  rw [form, oneW, forward]
  simp [Fin.sum_univ_three] at hz ⊢
  rw [show z 2 = -z 0-z 1 by linarith]
  ring

theorem rate (h : g.positive) (y : ℝ → Pop 3) (s c : ℝ) (hy : Interior (y s))
    (hd : ∀ i, HasDerivAt (fun t => y t i) (c * field (g.scale g.oneW).mat (y s) i) s) :
    let q := (g.scale g.oneW).eqPop
    HasDerivAt (fun t => KL q (y t)) (c * (-g.D * (∑ i, ((y s - q) i)^2) / 2)) s := by
  have hg := g.scale_pos h g.oneW (g.weights_pos h zero_le_one zero_le_one zero_le_one (.inl one_pos))
  have hq := eq_interior _ hg
  have hi := kl_rate _ hq.simplex y s c hy hd
  rw [gap hq (eq_nash _ hg) hy.simplex, g.isotropic _ (tangent_diff hy.simplex hq.simplex)] at hi
  exact hi

theorem classification (c : ℝ) (hc : 0 < c) (z : Pop 3) (hz : ∑ i, z i = 0) (hn : z ≠ 0) :
    let L := c * pay (g.scale g.oneW).mat z z
    (L < 0 ↔ 0 < g.mat.det) ∧ (L = 0 ↔ g.mat.det = 0) ∧ (0 < L ↔ g.mat.det < 0) := by
  have he : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨i,hi⟩ := he
  have hs : 0 < ∑ j, (z j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  dsimp only
  rw [isotropic _ _ hz, det]
  have h0 : 0 < c * (∑ j, (z j)^2) / 2 := by positivity
  rw [show c * (-g.D * (∑ j, (z j)^2) / 2) = -(g.D * (c * (∑ j, (z j)^2) / 2)) by ring]
  simp [mul_pos_iff_of_pos_right h0, h0.ne']
  simpa only [zero_mul] using (mul_lt_mul_iff_left₀ h0 (b := g.D) (c := 0))

end Cycle
end Cyclic
