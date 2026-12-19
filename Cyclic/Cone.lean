import Cyclic.RPS
namespace Cyclic.Cycle
open Finset
def disc (r s u : ℝ) := 4*u*s - (s+u-r)^2
def Q (r s u x y : ℝ) := u*x^2 + s*y^2 + (s+u-r)*x*y

theorem complete (r s u x y : ℝ) :
    4*u*Q r s u x y = (2*u*x+(s+u-r)*y)^2 + disc r s u*y^2 := by unfold Q disc; ring

theorem ellipse (r s u : ℝ) :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < Q r s u x y) ↔ 0 < u ∧ 0 < disc r s u := by
  constructor
  · intro h
    have hu : 0 < u := by simpa [Q] using h 1 0 (.inl one_ne_zero)
    refine ⟨hu, ?_⟩
    have he : Q r s u (-(s+u-r)) (2*u) = u*disc r s u := by unfold Q disc; ring
    have hi := h (-(s+u-r)) (2*u) (.inr (by positivity))
    rw [he] at hi
    exact (mul_pos_iff_of_pos_left hu).mp hi
  · rintro ⟨hu,hd⟩ x y hn
    by_cases hy : y = 0
    · have hx := hn.resolve_right (not_not.mpr hy)
      simpa [Q,hy] using mul_pos hu (sq_pos_of_ne_zero hx)
    have hp := add_pos_of_nonneg_of_pos (sq_nonneg (2*u*x+(s+u-r)*y))
      (mul_pos hd (sq_pos_of_ne_zero hy))
    rw [← complete] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4*u)).mp hp

variable (g : Cycle)
theorem chart (z : Pop 3) (hz : ∑ i, z i = 0) :
    pay g.mat z z = -Q (g.edges 0) (g.edges 1) (g.edges 2) (z 0) (z 1) := by
  rw [form]
  simp only [Fin.sum_univ_three] at hz
  rw [show z 2 = -z 0-z 1 by linarith]
  unfold Q
  ring

theorem tangent_test :
    NegTangent g.mat ↔ 0 < g.edges 2 ∧ 0 < disc (g.edges 0) (g.edges 1) (g.edges 2) := by
  rw [← ellipse]
  constructor
  · intro h x y hn
    let z : Pop 3 := ![x,y,-x-y]
    have hz : ∑ i, z i = 0 := by simp [z,Fin.sum_univ_three]
    have he : z ≠ 0 := by
      intro he
      rcases hn with hx|hy
      · exact hx (congrFun he 0)
      · exact hy (congrFun he 1)
    have hp := h z hz he
    rw [chart _ _ hz, neg_lt_zero] at hp
    exact hp
  · intro h z hz hn
    rw [chart _ _ hz, neg_lt_zero]
    apply h
    by_contra! he
    apply hn
    simp only [Fin.sum_univ_three] at hz
    funext i
    fin_cases i <;> simp [he.1,he.2]; linarith [he.1,he.2]

theorem ess_test (h : g.positive) :
    ESS g.mat g.eqPop ↔ 0 < g.edges 2 ∧ 0 < disc (g.edges 0) (g.edges 1) (g.edges 2) := by
  rw [interior_ess (g.eq_interior h), tangent_test, and_iff_right (g.eq_nash h)]

theorem det_necessary (h : g.positive) (t : Pop 3) (ht : ∀ i, 0 < t i)
    (hn : NegTangent (g.scale t).mat) : 0 < g.D := by
  have hi := (g.scale t).tangent_test.mp hn
  have hu := hi.1
  have hd := hi.2
  unfold disc at hd
  have hs : 0 < (g.scale t).edges 1 := by
    by_contra! hs
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu.le hs,
      sq_nonneg ((g.scale t).edges 1 + (g.scale t).edges 2 - (g.scale t).edges 0)]
  have hr : 0 < (g.scale t).edges 0 := by
    have hp := (ellipse _ _ _).mpr hi 1 (-1) (.inl one_ne_zero)
    unfold Q at hp
    linarith
  have hp := g.weights_pos h hr.le hs.le hu.le (.inl hr) 0
  rw [inverse, Pi.smul_apply, smul_eq_mul] at hp
  exact (mul_pos_iff_of_pos_right (ht 0)).mp hp

theorem exists_scaling (h : g.positive) :
    (∃ t : Pop 3, (∀ i, 0 < t i) ∧ ESS (g.scale t).mat (g.scale t).eqPop) ↔ 0 < g.mat.det := by
  rw [det]
  constructor
  · rintro ⟨t,ht,he⟩
    exact g.det_necessary h t ht ((interior_ess (eq_interior _ (g.scale_pos h t ht))).mp he).2
  · intro hd
    have ht := g.weights_pos h zero_le_one zero_le_one zero_le_one (.inl one_pos)
    refine ⟨_,ht,?_⟩
    rw [ess_test _ (g.scale_pos h _ ht), forward]
    simp [disc,hd]
    nlinarith [sq_pos_of_pos hd]
end Cyclic.Cycle
