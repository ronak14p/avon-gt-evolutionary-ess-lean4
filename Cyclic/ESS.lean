import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Cyclic
open Finset
variable {n : ℕ}
abbrev Pop (n : ℕ) := Fin n → ℝ
abbrev Game (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def Simplex (x : Pop n) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1
def Interior (x : Pop n) := (∀ i, 0 < x i) ∧ ∑ i, x i = 1
def fit (A : Game n) (x : Pop n) (i : Fin n) := ∑ j, A i j * x j
def pay (A : Game n) (x y : Pop n) := ∑ i, x i * fit A y i
def Nash (A : Game n) (p : Pop n) :=
  Simplex p ∧ ∀ x, Simplex x → pay A x p ≤ pay A p p
def ESS (A : Game n) (p : Pop n) :=
  Nash A p ∧ ∀ x, Simplex x → x ≠ p → pay A x p = pay A p p → pay A x x < pay A p x
def NegTangent (A : Game n) :=
  ∀ z : Pop n, ∑ i, z i = 0 → z ≠ 0 → pay A z z < 0

variable {A : Game n} {p x : Pop n}

theorem Interior.simplex (hp : Interior p) : Simplex p :=
  ⟨fun i => (hp.1 i).le, hp.2⟩

theorem pay_left (A : Game n) (p z y : Pop n) (t : ℝ) :
    pay A (p + t • z) y = pay A p y + t * pay A z y := by
  simp only [pay, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intros
  ring

theorem pay_right (A : Game n) (p z y : Pop n) (t : ℝ) :
    pay A y (p + t • z) = pay A y p + t * pay A y z := by
  have hf (i : Fin n) : fit A (p + t • z) i = fit A p i + t * fit A z i := by
    simp only [fit, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intros
    ring
  simp only [pay, hf, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

theorem perturb (hp : Interior p) (z : Pop n) (hz : ∑ i, z i = 0) :
    ∃ t : ℝ, 0 < t ∧ Simplex (p + t • z) := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    simpa [he] using hp.2
  obtain ⟨k, _, hk⟩ := exists_min_image univ (fun i => p i / (|z i| + 1)) hn
  let t := p k / (|z k| + 1)
  have ht : 0 < t := div_pos (hp.1 k) (by positivity)
  refine ⟨t, ht, ?_, ?_⟩
  · intro i
    have h : t * (|z i| + 1) ≤ p i := (le_div_iff₀ (by positivity)).mp (hk i (mem_univ i))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (z i)) ht.le]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hz, hp.2, mul_zero, add_zero]

theorem stationary (hp : Interior p) (h : Nash A p) (z : Pop n) (hz : ∑ i, z i = 0) :
    pay A z p = 0 := by
  have H (d : Pop n) (hd : ∑ i, d i = 0) : pay A d p ≤ 0 := by
    obtain ⟨t, ht, hx⟩ := perturb hp d hd
    have hi := h.2 _ hx
    rw [pay_left] at hi
    by_contra! hd'
    linarith [mul_pos ht hd']
  have hm := H (-z) (by simp [sum_neg_distrib, hz])
  have he : pay A (-z) p = -pay A z p := by simp [pay, sum_neg_distrib]
  rw [he] at hm
  linarith [H z hz]

theorem diff_pay (A : Game n) (x p y : Pop n) :
    pay A (x - p) y = pay A x y - pay A p y := by
  simp [pay, sub_mul, sum_sub_distrib]

theorem tangent_diff (hx : Simplex x) (hp : Simplex p) : ∑ i, (x - p) i = 0 := by
  simp [sum_sub_distrib, hx.2, hp.2]

theorem gap (hp : Interior p) (h : Nash A p) (hx : Simplex x) :
    pay A x x - pay A p x = pay A (x - p) (x - p) := by
  have he := pay_right A p (x-p) (x-p) 1
  rw [one_smul, add_sub_cancel, stationary hp h _ (tangent_diff hx hp.simplex),
    zero_add, one_mul] at he
  rw [← he, diff_pay]

theorem interior_ess (hp : Interior p) : ESS A p ↔ Nash A p ∧ NegTangent A := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro z hz hn
    obtain ⟨t, ht, hx⟩ := perturb hp z hz
    have hne : p + t • z ≠ p := by
      intro he
      exact (smul_ne_zero ht.ne' hn) (add_eq_left.mp he)
    have hs := stationary hp h.1 z hz
    have hi := h.2 _ hx hne (by rw [pay_left, hs, mul_zero, add_zero])
    rw [pay_left, pay_right A p z z, hs, zero_add] at hi
    by_contra! hneg
    linarith [mul_nonneg ht.le (mul_nonneg ht.le hneg)]
  · rintro ⟨h, hd⟩
    refine ⟨h, fun y hy hn _ => ?_⟩
    exact sub_neg.mp ((gap hp h hy).trans_lt
      (hd _ (tangent_diff hy hp.simplex) (sub_ne_zero.mpr hn)))

theorem unique_nash (hp : Interior p) (h : ESS A p) (hx : Nash A x) : x = p := by
  by_contra hn
  have hd := ((interior_ess hp).mp h).2 _ (tangent_diff hx.1 hp.simplex) (sub_ne_zero.mpr hn)
  rw [← gap hp h.1 hx.1] at hd
  linarith [hx.2 p hp.simplex]

def Invasion (A : Game n) (p : Pop n) :=
  Simplex p ∧ ∀ x, Simplex x → x ≠ p → ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
    pay A x (p + t • (x - p)) < pay A p (p + t • (x - p))

theorem affine_test (a b : ℝ) :
    (∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r → 0 < a + t * b) ↔
      0 ≤ a ∧ (a = 0 → 0 < b) := by
  constructor
  · rintro ⟨r, hr, h⟩
    constructor
    · by_contra! ha
      let t := min (r/2) (-a / (|b|+1))
      have ht : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by positivity))
      have hu : t * (|b|+1) ≤ -a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hi := h t ht (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) ht.le]
    · intro ha
      have hi := h (r/2) (by linarith) (by linarith)
      by_contra! hb
      nlinarith
  · rintro ⟨ha,hb⟩
    rcases ha.eq_or_lt with he|hl
    · exact ⟨1, one_pos, fun t ht _ => by rw [← he, zero_add]; exact mul_pos ht (hb he.symm)⟩
    · refine ⟨a / (|b|+1), by positivity, fun t ht hu => ?_⟩
      have hi := (lt_div_iff₀ (by positivity)).mp hu
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs b) ht.le]

theorem invasion_iff : Invasion A p ↔ ESS A p := by
  have H (y : Pop n) :
      (∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
        pay A y (p + t • (y - p)) < pay A p (p + t • (y - p))) ↔
      (pay A y p ≤ pay A p p ∧ (pay A y p = pay A p p → pay A y y < pay A p y)) := by
    have hi (t : ℝ) : pay A y (p + t • (y - p)) < pay A p (p + t • (y - p)) ↔
        0 < (pay A p p - pay A y p) + t * (pay A p (y-p) - pay A y (y-p)) := by
      rw [pay_right, pay_right]
      constructor <;> intro h <;> linarith
    simp only [hi, affine_test]
    have h1 := pay_right A p (y-p) p 1
    have h2 := pay_right A p (y-p) y 1
    simp only [one_smul, add_sub_cancel, one_mul] at h1 h2
    constructor <;> rintro ⟨h,k⟩ <;> constructor
    · linarith
    · intro e
      linarith [k (by linarith)]
    · linarith
    · intro e
      linarith [k (by linarith)]
  simp only [Invasion, H]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨⟨hp, fun y hy => ?_⟩, fun y hy hn => (h y hy hn).2⟩
    by_cases he : y = p
    · exact le_of_eq (by rw [he])
    exact (h y hy he).1
  · exact fun h => ⟨h.1.1, fun y hy hn => ⟨h.1.2 y hy,h.2 y hy hn⟩⟩

end Cyclic
