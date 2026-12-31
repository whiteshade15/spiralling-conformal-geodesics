import Spiral.Timelike
/-! Referee check: the hypotheses of both theorems are satisfiable, by non-trivial curves with a ≠ 0. -/
open Filter Topology Finset Real

/-- the hyperbola in the Minkowski plane, e = -1, satisfies every hypothesis of `timelike_no_spiral` -/
example : ∃ us as : Fin 2 → ℝ,
    (∀ k, Tendsto (fun s : Set.Ioo (0:ℝ) 1 => (![cosh, sinh] : Fin 2 → ℝ → ℝ) k s) atTop (𝓝 (us k))) ∧
    (∀ k, Tendsto (fun s : Set.Ioo (0:ℝ) 1 => (![sinh, cosh] : Fin 2 → ℝ → ℝ) k s) atTop (𝓝 (as k))) ∧
    ∑ i, ∑ j, (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j * us i * us j = -1 := by
  have : Nonempty (Set.Ioo (0:ℝ) 1) := ⟨⟨1/2, by norm_num, by norm_num⟩⟩
  refine Spiral.timelike_no_spiral (I := Set.Ioo (0:ℝ) 1) isOpen_Ioo Set.ordConnected_Ioo (0 : Fin 2)
    (x := ![sinh, cosh]) (u := ![cosh, sinh]) (a := ![sinh, cosh])
    (g := fun i j _ => (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j) (L := fun _ _ _ => 0) (G := fun _ _ _ _ => 0)
    (K := 1) (M := 1) (T := sinh 1) zero_le_one ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j s _; fin_cases i <;> fin_cases j <;> simp
  · intros; simp
  · intros; simp
  · intro i j; exact tendsto_const_nhds
  · intro s _; simpa using hasDerivAt_sinh s
  · intro s hs; simpa using hs.2.le
  · intro i s hs
    have h0 := cosh_pos s
    fin_cases i
    · simp [abs_of_pos h0]
    · have := cosh_sq s
      simpa using abs_le_of_sq_le_sq (by nlinarith) h0.le
  · intro s _; simp [Fin.sum_univ_two]; nlinarith [cosh_sq s]
  · intro s _; simp [Fin.sum_univ_two]; ring
  · intro k s _; fin_cases k
    · simpa using hasDerivAt_cosh s
    · simpa using hasDerivAt_sinh s
  · intro k s _
    have h : -(sinh s * sinh s) + cosh s * cosh s = 1 := by nlinarith [cosh_sq s]
    fin_cases k
    · simpa [Fin.sum_univ_two, h] using hasDerivAt_sinh s
    · simpa [Fin.sum_univ_two, h] using hasDerivAt_cosh s

/-- the unit circle in the Euclidean plane, e = +1, satisfies every hypothesis of `velocity_acceleration_converge` -/
example : ∃ us as : Fin 2 → ℝ,
    (∀ k, Tendsto (fun s : Set.Ioo (0:ℝ) 1 => (![cos, sin] : Fin 2 → ℝ → ℝ) k s) atTop (𝓝 (us k))) ∧
    (∀ k, Tendsto (fun s : Set.Ioo (0:ℝ) 1 => (![fun s => -sin s, cos] : Fin 2 → ℝ → ℝ) k s) atTop (𝓝 (as k))) ∧
    ∑ i, ∑ j, (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j * us i * us j = 1 := by
  have : Nonempty (Set.Ioo (0:ℝ) 1) := ⟨⟨1/2, by norm_num, by norm_num⟩⟩
  refine Spiral.velocity_acceleration_converge (I := Set.Ioo (0:ℝ) 1) isOpen_Ioo Set.ordConnected_Ioo
    (u := ![cos, sin]) (a := ![fun s => -sin s, cos])
    (g := fun i j _ => (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j) (L := fun _ _ _ => 0) (G := fun _ _ _ _ => 0)
    (M := 1) (W := 1) (w := fun s => s) (v := fun _ => 1) (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j s _; fin_cases i <;> fin_cases j <;> simp
  · intros; simp
  · intros; simp
  · intro i j; exact tendsto_const_nhds
  · intro s _; exact hasDerivAt_id s
  · intro s hs; exact hs.2.le
  · intro i s _; fin_cases i
    · simpa using abs_cos_le_one s
    · simpa using abs_sin_le_one s
  · intro s _; simp [Fin.sum_univ_two]; nlinarith [sin_sq_add_cos_sq s]
  · intro s _; simp [Fin.sum_univ_two]; ring
  · intro k s _; fin_cases k
    · simpa using hasDerivAt_cos s
    · simpa using hasDerivAt_sin s
  · intro k s _
    have h : sin s * sin s + cos s * cos s = 1 := by nlinarith [sin_sq_add_cos_sq s]
    fin_cases k
    · simpa [Fin.sum_univ_two, h] using (hasDerivAt_sin s).fun_neg
    · simpa [Fin.sum_univ_two, h] using hasDerivAt_cos s
