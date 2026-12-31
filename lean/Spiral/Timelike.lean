import Mathlib

/-!
Theorem A' of PROOF.md in coordinates.  `I` is the (open, possibly unbounded) parameter interval,
`u`, `a` the components of velocity and acceleration, `g`, `G`, `L` the components of the metric, of the
Christoffel symbols (`G k i j`) and of the Schouten tensor with one index raised (`L k j`) along the curve.
`u' = a - G(u,u)`, `a' = -G(u,a) - e (a.a) u - L(u,u) u + e L u` is the conformal geodesic equation.
If the coordinate speed is dominated by the derivative of a bounded function `w`, then `u`, `a` converge.
-/

open Filter Topology Finset

namespace Spiral

variable {I : Set ℝ}

lemma mono_of_deriv (ho : IsOpen I) (hc : I.OrdConnected) {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ I, HasDerivAt f (f' s) s) (h0 : ∀ s ∈ I, 0 ≤ f' s) : MonotoneOn f I := by
  apply monotoneOn_of_deriv_nonneg hc.convex
  · exact fun s hs => (hf s hs).continuousAt.continuousWithinAt
  · rw [ho.interior_eq]; exact fun s hs => (hf s hs).differentiableAt.differentiableWithinAt
  · rw [ho.interior_eq]; intro s hs; rw [(hf s hs).deriv]; exact h0 s hs

lemma conv_of_mono [Nonempty I] {f : ℝ → ℝ} (hf : MonotoneOn f I) {B : ℝ} (hB : ∀ s ∈ I, f s ≤ B) :
    ∃ l, Tendsto (fun s : I => f s) atTop (𝓝 l) :=
  ⟨_, tendsto_atTop_ciSup (fun a b hab => hf a.2 b.2 hab) ⟨B, by rintro _ ⟨s, rfl⟩; exact hB s s.2⟩⟩

/-- A function whose derivative is dominated by that of a bounded function converges. -/
lemma conv_of_dom [Nonempty I] (ho : IsOpen I) (hc : I.OrdConnected) {y y' w v : ℝ → ℝ} {C B W : ℝ}
    (hC : 0 ≤ C) (hy : ∀ s ∈ I, HasDerivAt y (y' s) s) (hw : ∀ s ∈ I, HasDerivAt w (v s) s)
    (hv : ∀ s ∈ I, 0 ≤ v s) (hd : ∀ s ∈ I, |y' s| ≤ C * v s) (hB : ∀ s ∈ I, |y s| ≤ B)
    (hW : ∀ s ∈ I, w s ≤ W) : ∃ l, Tendsto (fun s : I => y s) atTop (𝓝 l) := by
  have h1 : ∀ s ∈ I, HasDerivAt (fun s => C * w s) (C * v s) s := fun s hs => (hw s hs).const_mul C
  have m1 := mono_of_deriv ho hc h1 (fun s hs => mul_nonneg hC (hv s hs))
  have m2 := mono_of_deriv ho hc (fun s hs => (hy s hs).add (h1 s hs))
    (fun s hs => by have := (abs_le.1 (hd s hs)).1; linarith)
  obtain ⟨l1, t1⟩ := conv_of_mono m1 (B := C * W) (fun s hs => mul_le_mul_of_nonneg_left (hW s hs) hC)
  obtain ⟨l2, t2⟩ := conv_of_mono m2 (B := B + C * W) (fun s hs => by
    have := (abs_le.1 (hB s hs)).2
    have := mul_le_mul_of_nonneg_left (hW s hs) hC
    simp only [Pi.add_apply]; linarith)
  refine ⟨l2 - l1, (t2.sub t1).congr fun s => ?_⟩
  simp

/-- Gronwall with a bounded weight: a linearly bounded system converges. -/
lemma linear_conv [Nonempty I] {κ : Type*} [Fintype κ] (ho : IsOpen I) (hc : I.OrdConnected)
    {z z' : κ → ℝ → ℝ} {w v : ℝ → ℝ} {C W : ℝ} (hC : 0 ≤ C)
    (hz : ∀ α, ∀ s ∈ I, HasDerivAt (z α) (z' α s) s) (hw : ∀ s ∈ I, HasDerivAt w (v s) s)
    (hv : ∀ s ∈ I, 0 ≤ v s) (hd : ∀ α, ∀ s ∈ I, |z' α s| ≤ C * v s * ∑ β, |z β s|)
    (hW : ∀ s ∈ I, w s ≤ W) : ∀ α, ∃ l, Tendsto (fun s : I => z α s) atTop (𝓝 l) := by
  classical
  obtain ⟨s0⟩ := ‹Nonempty I›
  have : Nonempty I := ⟨s0⟩
  set N : ℝ := (Fintype.card κ : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set K := 2 * C * N with hK
  have hK0 : 0 ≤ K := by positivity
  -- the energy
  set Q : ℝ → ℝ := fun s => ∑ α, z α s ^ 2 with hQ
  have hQ0 : ∀ s, 0 ≤ Q s := fun s => sum_nonneg fun _ _ => sq_nonneg _
  have dQ : ∀ s ∈ I, HasDerivAt Q (∑ α, 2 * z α s * z' α s) s := by
    intro s hs
    have := HasDerivAt.fun_sum (u := (univ : Finset κ)) (fun α _ => (hz α s hs).pow 2)
    refine (this.congr_deriv ?_)
    refine sum_congr rfl fun α _ => ?_
    norm_num
  have bQ : ∀ s ∈ I, ∑ α, 2 * z α s * z' α s ≤ K * v s * Q s := by
    intro s hs
    have h1 : ∀ α, 2 * z α s * z' α s ≤ 2 * C * v s * (∑ β, |z β s|) * |z α s| := by
      intro α
      have h := hd α s hs
      have : 2 * z α s * z' α s ≤ 2 * (|z α s| * |z' α s|) := by
        rw [← abs_mul]; nlinarith [le_abs_self (z α s * z' α s)]
      nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (z α s))]
    have h2 : (∑ β, |z β s|) ^ 2 ≤ N * Q s := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := fun β => |z β s|)
      simpa [hQ, hN, sq_abs] using this
    calc ∑ α, 2 * z α s * z' α s ≤ ∑ α, 2 * C * v s * (∑ β, |z β s|) * |z α s| :=
          sum_le_sum fun α _ => h1 α
      _ = 2 * C * v s * (∑ β, |z β s|) ^ 2 := by rw [← mul_sum]; ring
      _ ≤ 2 * C * v s * (N * Q s) :=
          mul_le_mul_of_nonneg_left h2 (by have := hv s hs; positivity)
      _ = K * v s * Q s := by rw [hK]; ring
  -- shrink to the tail after s0
  set J : Set ℝ := I ∩ Set.Ioi (s0 : ℝ)
  have mE : MonotoneOn (fun s => -(Q s * Real.exp (-(K * w s)))) I := by
    apply mono_of_deriv ho hc (f' := fun s => -((∑ α, 2 * z α s * z' α s) * Real.exp (-(K * w s)) +
      Q s * (Real.exp (-(K * w s)) * (-(K * v s)))))
    · intro s hs
      exact ((dQ s hs).mul (((hw s hs).const_mul K).neg.exp)).neg
    · intro s hs
      have := bQ s hs
      have e := Real.exp_pos (-(K * w s))
      nlinarith [mul_le_mul_of_nonneg_right this e.le]
  -- bound on the tail
  have bd : ∃ B, ∀ s ∈ I, (s0 : ℝ) ≤ s → Q s ≤ B := by
    refine ⟨Q s0 * Real.exp (-(K * w s0)) * Real.exp (K * W), fun s hs h => ?_⟩
    have h1 := mE s0.2 hs h
    have h2 : Q s * Real.exp (-(K * w s)) ≤ Q s0 * Real.exp (-(K * w s0)) := by simpa using h1
    have h3 : Real.exp (K * w s) ≤ Real.exp (K * W) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hW s hs) hK0)
    calc Q s = Q s * Real.exp (-(K * w s)) * Real.exp (K * w s) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Q s0 * Real.exp (-(K * w s0)) * Real.exp (K * w s) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hQ0 _) (Real.exp_pos _).le)
  obtain ⟨B, hB⟩ := bd
  have zb : ∀ β, ∀ s ∈ I, (s0 : ℝ) ≤ s → |z β s| ≤ B + 1 := by
    intro β s hs h
    have h1 : z β s ^ 2 ≤ Q s := single_le_sum (f := fun α => z α s ^ 2) (fun _ _ => sq_nonneg _) (mem_univ β)
    have h2 := hB s hs h
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (z β s), sq_nonneg (|z β s| - 1)]
  have B1 : 0 ≤ B + 1 := by have := hB s0 s0.2 le_rfl; have := hQ0 s0; linarith
  intro α
  -- monotone + bounded on the tail
  have oJ : IsOpen J := ho.inter isOpen_Ioi
  have cJ : J.OrdConnected := hc.inter Set.ordConnected_Ioi
  obtain ⟨e, he, heI⟩ : ∃ e, (s0 : ℝ) < e ∧ e ∈ I := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho s0 s0.2
    exact ⟨s0 + ε / 2, by linarith, hb (by simp [abs_of_pos hε]; linarith)⟩
  have : Nonempty J := ⟨⟨e, heI, he⟩⟩
  obtain ⟨l, hl⟩ := conv_of_dom (I := J) oJ cJ (y := z α) (y' := z' α) (w := w) (v := v)
    (C := C * (N * (B + 1))) (B := B + 1) (W := W) (by positivity)
    (fun s hs => hz α s hs.1) (fun s hs => hw s hs.1) (fun s hs => hv s hs.1)
    (fun s hs => by
      refine (hd α s hs.1).trans ?_
      have : ∑ β, |z β s| ≤ N * (B + 1) := by
        calc ∑ β, |z β s| ≤ ∑ _β : κ, (B + 1) := sum_le_sum fun β _ => zb β s hs.1 (le_of_lt hs.2)
          _ = N * (B + 1) := by simp [hN]; ring
      have hh := mul_le_mul_of_nonneg_left this (mul_nonneg hC (hv s hs.1))
      linarith [hh, mul_comm (N * (B + 1)) (v s), mul_assoc C (N * (B + 1)) (v s), mul_assoc C (v s) (N * (B + 1))])
    (fun s hs => zb α s hs.1 (le_of_lt hs.2)) (fun s hs => hW s hs.1)
  refine ⟨l, ?_⟩
  rw [tendsto_atTop'] at hl ⊢
  intro U hU
  obtain ⟨a, ha⟩ := hl U hU
  exact ⟨⟨a, a.2.1⟩, fun b hb => ha ⟨b, b.2, lt_of_lt_of_le a.2.2 hb⟩ hb⟩

variable {ι : Type*} [Fintype ι]

/-- Theorem A' in coordinates. -/
theorem velocity_acceleration_converge [Nonempty I] (ho : IsOpen I) (hc : I.OrdConnected)
    {u a : ι → ℝ → ℝ} {g L : ι → ι → ℝ → ℝ} {G : ι → ι → ι → ℝ → ℝ} {gp : ι → ι → ℝ}
    {e M W : ℝ} {w v : ℝ → ℝ} (he : e = 1 ∨ e = -1)
    -- coefficients bounded along the curve, metric convergent
    (bg : ∀ i j, ∀ s ∈ I, |g i j s| ≤ M) (bL : ∀ i j, ∀ s ∈ I, |L i j s| ≤ M)
    (bG : ∀ k i j, ∀ s ∈ I, |G k i j s| ≤ M)
    (tg : ∀ i j, Tendsto (fun s : I => g i j s) atTop (𝓝 (gp i j)))
    -- coordinate speed dominated by the derivative of a bounded function
    (hw : ∀ s ∈ I, HasDerivAt w (v s) s) (hW : ∀ s ∈ I, w s ≤ W) (huv : ∀ i, ∀ s ∈ I, |u i s| ≤ v s)
    -- u.u = e, u.a = 0
    (huu : ∀ s ∈ I, ∑ i, ∑ j, g i j s * u i s * u j s = e)
    (hua : ∀ s ∈ I, ∑ i, ∑ j, g i j s * u i s * a j s = 0)
    -- conformal geodesic equation
    (du : ∀ k, ∀ s ∈ I, HasDerivAt (u k) (a k s - ∑ i, ∑ j, G k i j s * u i s * u j s) s)
    (da : ∀ k, ∀ s ∈ I, HasDerivAt (a k) (-(∑ i, ∑ j, G k i j s * u i s * a j s)
        - e * (∑ i, ∑ j, g i j s * a i s * a j s) * u k s
        - (∑ i, ∑ j, ∑ m, g i j s * L j m s * u i s * u m s) * u k s
        + e * ∑ j, L k j s * u j s) s) :
    ∃ us as : ι → ℝ, (∀ k, Tendsto (fun s : I => u k s) atTop (𝓝 (us k))) ∧
      (∀ k, Tendsto (fun s : I => a k s) atTop (𝓝 (as k))) ∧
      ∑ i, ∑ j, gp i j * us i * us j = e := by
  have e2 : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have eabs : |e| = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  obtain ⟨s1⟩ := ‹Nonempty I›
  have : Nonempty I := ⟨s1⟩
  -- the index type is non-empty, since e is not 0
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := huu s1 s1.2
    simp at this
    rw [← this] at e2; norm_num at e2
  obtain ⟨i0⟩ := hne
  have hM : 0 ≤ M := (abs_nonneg _).trans (bg i0 i0 s1 s1.2)
  have hv : ∀ s ∈ I, 0 ≤ v s := fun s hs => (abs_nonneg _).trans (huv i0 s hs)
  -- acceleration recovered from the bivector
  have acc : ∀ k, ∀ s ∈ I, a k s = e * ∑ i, ∑ j, g i j s * u i s * (u j s * a k s - u k s * a j s) := by
    intro k s hs
    have : ∑ i, ∑ j, g i j s * u i s * (u j s * a k s - u k s * a j s)
        = (∑ i, ∑ j, g i j s * u i s * u j s) * a k s - (∑ i, ∑ j, g i j s * u i s * a j s) * u k s := by
      simp only [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, huu s hs, hua s hs]
    linear_combination (-(a k s)) * e2
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  let z : ι ⊕ (ι × ι) → ℝ → ℝ := Sum.elim u (fun p s => u p.1 s * a p.2 s - u p.2 s * a p.1 s)
  let zu : ι → ℝ → ℝ := fun k s => a k s - ∑ i, ∑ j, G k i j s * u i s * u j s
  let zm : ι × ι → ℝ → ℝ := fun p s =>
    -(∑ i, ∑ j, G p.1 i j s * u i s * (u j s * a p.2 s - u p.2 s * a j s))
    + (∑ i, ∑ j, G p.2 i j s * u i s * (u j s * a p.1 s - u p.1 s * a j s))
    + e * (∑ j, L p.2 j s * u j s * u p.1 s) - e * (∑ j, L p.1 j s * u j s * u p.2 s)
  have R1 : ∀ k s, |u k s| ≤ ∑ β, |z β s| := fun k s =>
    single_le_sum (f := fun β => |z β s|) (fun _ _ => abs_nonneg _) (mem_univ (Sum.inl k))
  have R2 : ∀ j k s, |u j s * a k s - u k s * a j s| ≤ ∑ β, |z β s| := fun j k s =>
    single_le_sum (f := fun β => |z β s|) (fun _ _ => abs_nonneg _) (mem_univ (Sum.inr (j, k)))
  have R0 : ∀ s, 0 ≤ ∑ β, |z β s| := fun s => sum_nonneg fun _ _ => abs_nonneg _
  -- generic bounds
  have dbl : ∀ (f h : ι → ι → ℝ) (y : ι → ℝ) (V R : ℝ), 0 ≤ V → 0 ≤ R → (∀ i j, |f i j| ≤ M) →
      (∀ i, |y i| ≤ V) → (∀ i j, |h i j| ≤ R) →
      |∑ i, ∑ j, f i j * y i * h i j| ≤ N ^ 2 * (M * V * R) := by
    intro f h y V R hV hR h1 h2 h3
    calc |∑ i, ∑ j, f i j * y i * h i j| ≤ ∑ i, ∑ j, |f i j * y i * h i j| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : ι, ∑ _j : ι, M * V * R := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (h1 i j) (h2 i) (abs_nonneg _) hM) (h3 i j) (abs_nonneg _)
            (mul_nonneg hM hV)
      _ = N ^ 2 * (M * V * R) := by simp [hN]; ring
  have sgl : ∀ (f y : ι → ℝ) (V R c : ℝ), 0 ≤ V → 0 ≤ R → (∀ j, |f j| ≤ M) → (∀ i, |y i| ≤ V) → |c| ≤ R →
      |∑ j, f j * y j * c| ≤ N * (M * V * R) := by
    intro f y V R c hV hR h1 h2 h3
    calc |∑ j, f j * y j * c| ≤ ∑ j, |f j * y j * c| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, M * V * R := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (h1 j) (h2 j) (abs_nonneg _) hM) h3 (abs_nonneg _)
            (mul_nonneg hM hV)
      _ = N * (M * V * R) := by simp [hN]
  have key := linear_conv (I := I) (κ := ι ⊕ (ι × ι)) ho hc (z := z) (z' := Sum.elim zu zm)
    (w := w) (v := v) (C := (2 * N ^ 2 + 2 * N) * M) (W := W) (by positivity) ?_ hw hv ?_ hW
  · choose l hl using key
    have tu : ∀ k, Tendsto (fun s : I => u k s) atTop (𝓝 (l (Sum.inl k))) := fun k => hl (Sum.inl k)
    have tm : ∀ j k, Tendsto (fun s : I => u j s * a k s - u k s * a j s) atTop (𝓝 (l (Sum.inr (j, k)))) :=
      fun j k => hl (Sum.inr (j, k))
    refine ⟨fun k => l (Sum.inl k),
      fun k => e * ∑ i, ∑ j, gp i j * l (Sum.inl i) * l (Sum.inr (j, k)), tu, ?_, ?_⟩
    · intro k
      have : Tendsto (fun s : I => e * ∑ i, ∑ j, g i j s * u i s * (u j s * a k s - u k s * a j s)) atTop
          (𝓝 (e * ∑ i, ∑ j, gp i j * l (Sum.inl i) * l (Sum.inr (j, k)))) :=
        (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((tg i j).mul (tu i)).mul (tm j k)).const_mul e
      exact this.congr fun s => (acc k s s.2).symm
    · have : Tendsto (fun s : I => ∑ i, ∑ j, g i j s * u i s * u j s) atTop
          (𝓝 (∑ i, ∑ j, gp i j * l (Sum.inl i) * l (Sum.inl j))) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((tg i j).mul (tu i)).mul (tu j)
      exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun s => (huu s s.2).symm)
  · rintro (k | ⟨j, k⟩) s hs
    · exact du k s hs
    · have h := ((du j s hs).mul (da k s hs)).sub ((du k s hs).mul (da j s hs))
      refine h.congr_deriv ?_
      simp only [Sum.elim_inr, zm]
      have E1 : ∀ p q : ι, ∑ i, ∑ m, G p i m s * u i s * (u m s * a q s - u q s * a m s)
          = (∑ i, ∑ m, G p i m s * u i s * u m s) * a q s - (∑ i, ∑ m, G p i m s * u i s * a m s) * u q s := by
        intro p q
        simp only [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring
      rw [E1 j k, E1 k j, ← sum_mul, ← sum_mul]
      ring
  · rintro (k | ⟨j, k⟩) s hs
    · have hvs := hv s hs
      have h1 := dbl (fun i j => g i j s) (fun i j => u j s * a k s - u k s * a j s) (fun i => u i s) (v s) _
        hvs (R0 s) (fun i j => bg i j s hs) (fun i => huv i s hs) (fun i j => R2 j k s)
      have h2 := dbl (fun i j => G k i j s) (fun i j => u j s) (fun i => u i s) (v s) _
        hvs (R0 s) (fun i j => bG k i j s hs) (fun i => huv i s hs) (fun i j => R1 j s)
      have h3 : |a k s| ≤ N ^ 2 * (M * v s * ∑ β, |z β s|) := by
        rw [acc k s hs, abs_mul, eabs, one_mul]; exact h1
      have h4 : 0 ≤ N * (M * v s * ∑ β, |z β s|) := by have := R0 s; positivity
      calc |zu k s| ≤ |a k s| + |∑ i, ∑ j, G k i j s * u i s * u j s| := abs_sub _ _
        _ ≤ (2 * N ^ 2 + 2 * N) * M * v s * ∑ β, |z β s| := by nlinarith
    · have hvs := hv s hs
      have h1 := dbl (fun i m => G j i m s) (fun i m => u m s * a k s - u k s * a m s) (fun i => u i s) (v s) _
        hvs (R0 s) (fun i m => bG j i m s hs) (fun i => huv i s hs) (fun i m => R2 m k s)
      have h2 := dbl (fun i m => G k i m s) (fun i m => u m s * a j s - u j s * a m s) (fun i => u i s) (v s) _
        hvs (R0 s) (fun i m => bG k i m s hs) (fun i => huv i s hs) (fun i m => R2 m j s)
      have h3 := sgl (fun m => L k m s) (fun i => u i s) (v s) _ (u j s)
        hvs (R0 s) (fun m => bL k m s hs) (fun i => huv i s hs) (R1 j s)
      have h4 := sgl (fun m => L j m s) (fun i => u i s) (v s) _ (u k s)
        hvs (R0 s) (fun m => bL j m s hs) (fun i => huv i s hs) (R1 k s)
      have h3' : |e * ∑ m, L k m s * u m s * u j s| ≤ N * (M * v s * ∑ β, |z β s|) := by
        rw [abs_mul, eabs, one_mul]; exact h3
      have h4' : |e * ∑ m, L j m s * u m s * u k s| ≤ N * (M * v s * ∑ β, |z β s|) := by
        rw [abs_mul, eabs, one_mul]; exact h4
      show |zm (j, k) s| ≤ _
      simp only [zm]
      rw [abs_le] at h1 h2 h3' h4' ⊢
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2, h4'.1, h4'.2]

/-- Timelike case: in coordinates where causal vectors satisfy `|u i| ≤ K * u o` (`o` the time index,
future-directed curve) and the time coordinate `x o` stays bounded, velocity and acceleration converge. -/
theorem timelike_no_spiral [Nonempty I] (ho : IsOpen I) (hc : I.OrdConnected) (o : ι)
    {x u a : ι → ℝ → ℝ} {g L : ι → ι → ℝ → ℝ} {G : ι → ι → ι → ℝ → ℝ} {gp : ι → ι → ℝ} {K M T : ℝ}
    (hK : 0 ≤ K)
    (bg : ∀ i j, ∀ s ∈ I, |g i j s| ≤ M) (bL : ∀ i j, ∀ s ∈ I, |L i j s| ≤ M)
    (bG : ∀ k i j, ∀ s ∈ I, |G k i j s| ≤ M)
    (tg : ∀ i j, Tendsto (fun s : I => g i j s) atTop (𝓝 (gp i j)))
    (dx : ∀ s ∈ I, HasDerivAt (x o) (u o s) s) (hT : ∀ s ∈ I, x o s ≤ T)
    (cone : ∀ i, ∀ s ∈ I, |u i s| ≤ K * u o s)
    (huu : ∀ s ∈ I, ∑ i, ∑ j, g i j s * u i s * u j s = -1)
    (hua : ∀ s ∈ I, ∑ i, ∑ j, g i j s * u i s * a j s = 0)
    (du : ∀ k, ∀ s ∈ I, HasDerivAt (u k) (a k s - ∑ i, ∑ j, G k i j s * u i s * u j s) s)
    (da : ∀ k, ∀ s ∈ I, HasDerivAt (a k) (-(∑ i, ∑ j, G k i j s * u i s * a j s)
        + ((∑ i, ∑ j, g i j s * a i s * a j s)
          - (∑ i, ∑ j, ∑ m, g i j s * L j m s * u i s * u m s)) * u k s
        - ∑ j, L k j s * u j s) s) :
    ∃ us as : ι → ℝ, (∀ k, Tendsto (fun s : I => u k s) atTop (𝓝 (us k))) ∧
      (∀ k, Tendsto (fun s : I => a k s) atTop (𝓝 (as k))) ∧
      ∑ i, ∑ j, gp i j * us i * us j = -1 :=
  velocity_acceleration_converge ho hc (e := -1) (w := fun s => K * x o s) (v := fun s => K * u o s)
    (W := K * T) (Or.inr rfl) bg bL bG tg (fun s hs => (dx s hs).const_mul K)
    (fun s hs => mul_le_mul_of_nonneg_left (hT s hs) hK) cone huu hua du
    (fun k s hs => (da k s hs).congr_deriv (by ring))

#print axioms timelike_no_spiral
#print axioms velocity_acceleration_converge

end Spiral
