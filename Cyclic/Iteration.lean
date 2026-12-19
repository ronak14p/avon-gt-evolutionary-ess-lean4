import Cyclic.Limits
noncomputable section
namespace Cyclic
open Filter Topology Finset
variable {n : ℕ} {q x : Pop n} {A : Game n}

theorem floor_bound (hq : Interior q) (hx : Interior x) (M : ℝ) (hm : KL q x ≤ M) (i : Fin n) :
    Real.exp (Real.log (q i) - (M+1)/q i) ≤ x i := by
  have hu {p : Pop n} (h : Interior p) (j) : p j ≤ 1 :=
    (single_le_sum (f := p) (fun k _ => (h.1 k).le) (mem_univ j)).trans_eq h.2
  let U := fun j => q j * (Real.log (q j) - Real.log (x j)) - q j + x j
  have hn (j) : 0 ≤ U j := by
    unfold U
    linarith [scalar_entropy (hq.1 j) (hx.1 j) (hu hq j) (hu hx j),sq_nonneg (x j-q j)]
  have hs : ∑ j, U j = KL q x := by
    simp only [U,sum_add_distrib,sum_sub_distrib,hq.2,hx.2,sub_add_cancel,KL]
  have hi := (single_le_sum (f := U) (fun j _ => hn j) (mem_univ i)).trans (hs.trans_le hm)
  unfold U at hi
  rw [← Real.le_log_iff_exp_le (hx.1 i),sub_le_comm]
  apply (le_div_iff₀ (hq.1 i)).mpr
  linarith [hu hq i,hx.1 i]

theorem kl_continuous (q : Pop n) (hx : Interior x) : ContinuousAt (KL q) x :=
  tendsto_finsetSum (f := fun i (y : Pop n) => q i * (Real.log (q i) - Real.log (y i)))
    (a := fun i => q i * (Real.log (q i) - Real.log (x i))) (x := 𝓝 x) univ
    (fun i _ => (((continuousAt_const (y := Real.log (q i))).sub
      ((continuousAt_apply i x).log (hx.1 i).ne')).const_mul (q i)).tendsto)

theorem entropy_cluster (hq : Interior q) (y : ℕ → Pop n) (hy : ∀ k, Interior (y k))
    (M : ℝ) (hm : ∀ k, KL q (y k) ≤ M) :
    ∃ p, Interior p ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (y ∘ f) atTop (𝓝 p) := by
  have hb (k : ℕ) : y k ∈ Set.Icc (fun i => Real.exp (Real.log (q i)-(M+1)/q i)) (1 : Pop n) :=
    ⟨fun i => floor_bound hq (hy k) M (hm k) i,fun i =>
      (single_le_sum (f := y k) (fun j _ => ((hy k).1 j).le) (mem_univ i)).trans_eq (hy k).2⟩
  obtain ⟨p,hp,f,hf,ht⟩ := isCompact_Icc.tendsto_subseq hb
  refine ⟨p,⟨fun i => (Real.exp_pos _).trans_le (hp.1 i),?_⟩,f,hf,ht⟩
  have hs := tendsto_finsetSum (f := fun i k => (y ∘ f) k i) (a := p) univ
    (fun i _ => tendsto_pi_nhds.mp ht i)
  exact tendsto_nhds_unique hs (by simpa only [Function.comp_apply, (hy _).2] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))))

def step (A : Game n) (x : Pop n) := update x (fit A x)

theorem step_regular (hx : Interior x) (hf : ∀ i, 0 < fit A x i) :
    Interior (step A x) ∧ ContinuousAt (step A) x := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    simpa [not_nonempty_iff_eq_empty.mp h] using hx.2
  have hm : 0 < ∑ i, x i * fit A x i := sum_pos (fun i _ => mul_pos (hx.1 i) (hf i)) hn
  refine ⟨⟨fun i => div_pos (mul_pos (hx.1 i) (hf i)) hm,?_⟩,?_⟩
  · simp only [step,update,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  · apply continuousAt_pi.mpr
    intro i
    unfold step update
    apply ContinuousAt.div (f := fun y : Pop n => y i * fit A y i) (g := fun y => ∑ j, y j * fit A y j) _ _ hm.ne'
    · unfold fit
      fun_prop
    · unfold fit
      fun_prop

theorem iterate_limit (hq : Interior q)
    (hpos : ∀ y, Simplex y → ∀ i, 0 < fit A y i)
    (heq : ∀ i, fit A q i = pay A q q)
    (hsep : ∀ y, Interior y → y ≠ q → ∃ i j, fit A y i ≠ fit A y j)
    (hedge : ∀ y, Boundary y → pay A y y ≤ Real.exp (∑ i, q i * Real.log (fit A y i)))
    (y : ℕ → Pop n) (h0 : Interior (y 0)) (hs : ∀ k, y (k+1) = step A (y k)) :
    Tendsto y atTop (𝓝 q) := by
  have hy (k) : Interior (y k) := by
    induction k with
    | zero => exact h0
    | succ k ih => rw [hs]; exact (step_regular ih (hpos _ ih.simplex)).1
  let H := fun k => KL q (y k)
  have hA : Antitone H := by
    apply antitone_nat_of_succ_le
    intro k
    unfold H
    rw [hs]
    by_cases he : y k = q
    · rw [he]
      have hp : 0 < pay A q q := by
        obtain ⟨i,hi⟩ : ∃ i, 0 < q i := by
          by_contra! h
          have hle := sum_nonpos (s := univ) (fun i _ => h i)
          linarith [hq.2]
        exact (hpos _ hq.simplex i).trans_eq (heq i)
      have he' : step A q = q := by
        funext i
        simp only [step,update,heq,← sum_mul,hq.2,one_mul]
        exact mul_div_cancel_right₀ _ hp.ne'
      rw [he']
    exact (edge_suffices hq (hy k) he hpos heq (hsep _ (hy k) he) hedge).le
  have hB : BddBelow (Set.range H) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    unfold H
    linarith [radius_le hq (hy k),radius_nonneg q (y k)]
  have hL := tendsto_atTop_ciInf hA hB
  obtain ⟨p,hp,f,hf,ht⟩ := entropy_cluster hq y hy (H 0) (fun k => hA (Nat.zero_le k))
  have h1 := tendsto_nhds_unique ((kl_continuous q hp).tendsto.comp ht) (hL.comp hf.tendsto_atTop)
  have hstep := step_regular hp (hpos _ hp.simplex)
  have h2 : KL q (step A p) = ⨅ k, H k := by
    apply tendsto_nhds_unique ((kl_continuous q hstep.1).tendsto.comp (hstep.2.tendsto.comp ht))
    have hi := hL.comp ((tendsto_add_atTop_nat 1).comp hf.tendsto_atTop)
    simpa only [Function.comp_def,H,hs] using hi
  have he : p = q := by
    by_contra hn
    exact (edge_suffices hq hp hn hpos heq (hsep p hp hn) hedge).ne (h2.trans h1.symm)
  rw [he,show KL q q = 0 by simp [KL]] at h1
  rw [← h1] at hL
  apply Metric.tendsto_atTop.mpr
  intro e he'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (by positivity : 0 < e^2/4)))
  refine ⟨N,fun k hk => radius_small he' ?_⟩
  have hi : KL q (y k) < e^2/4 := hN k hk
  linarith [radius_le hq (hy k)]
end Cyclic
