import Target
import Mathlib.Tactic

/-!
First move one vertex along its median until it is as far from the second vertex as the third one.
Then the second vertex lies on the axis of the other two, so its median is that axis, and it can move
to the position that makes the triangle equilateral.
-/

/-- The cross product that detects collinear points. -/
def crossOf (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The vertex `a` after a move with parameter `t` in the triangle `a b c`. -/
noncomputable def slide (a b c : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 + t * ((a.1 + b.1 + c.1) / 3 - a.1), a.2 + t * ((a.2 + b.2 + c.2) / 3 - a.2))

theorem first_slide (a b c : ℝ × ℝ) (h : crossOf a b c ≠ 0) :
    ∃ t, triangleSquaredDistance (slide a b c t) b = triangleSquaredDistance c b ∧
      crossOf (slide a b c t) b c ≠ 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only [crossOf] at h
  set v1 := a1 - (b1 + c1) / 2 with hv1
  set v2 := a2 - (b2 + c2) / 2 with hv2
  set w1 := c1 - b1 with hw1
  set w2 := c2 - b2 with hw2
  have hcr : w1 * v2 - w2 * v1 ≠ 0 := by
    intro h0
    apply h
    rw [hw1, hw2, hv1, hv2] at h0
    linarith
  have hv : 0 < v1 ^ 2 + v2 ^ 2 := by
    by_contra hcon
    have h1 : v1 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2]
    have h2 : v2 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2]
    apply hcr
    rw [h1, h2]
    ring
  have hw : 0 < w1 ^ 2 + w2 ^ 2 := by
    by_contra hcon
    have h1 : w1 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
    have h2 : w2 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
    apply hcr
    rw [h1, h2]
    ring
  have hdisc : 0 ≤ (w1 * v1 + w2 * v2) ^ 2 + 3 * (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by
    positivity
  set r := Real.sqrt ((w1 * v1 + w2 * v2) ^ 2 + 3 * (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2)) with hr
  have hr2 : r ^ 2 = (w1 * v1 + w2 * v2) ^ 2 + 3 * (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2) :=
    Real.sq_sqrt hdisc
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l * (2 * (v1 ^ 2 + v2 ^ 2)) = r - (w1 * v1 + w2 * v2) :=
    ⟨(r - (w1 * v1 + w2 * v2)) / (2 * (v1 ^ 2 + v2 ^ 2)), by field_simp⟩
  have hroot : l ^ 2 * (v1 ^ 2 + v2 ^ 2) + l * (w1 * v1 + w2 * v2)
      - 3 / 4 * (w1 ^ 2 + w2 ^ 2) = 0 := by
    have h4 : 4 * (v1 ^ 2 + v2 ^ 2) * (l ^ 2 * (v1 ^ 2 + v2 ^ 2) + l * (w1 * v1 + w2 * v2)
        - 3 / 4 * (w1 ^ 2 + w2 ^ 2)) = 0 := by
      have : r = l * (2 * (v1 ^ 2 + v2 ^ 2)) + (w1 * v1 + w2 * v2) := by linarith
      rw [this] at hr2
      linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (by positivity)
    · exact h5
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0] at hroot
    linarith
  refine ⟨3 / 2 * (1 - l), ?_, ?_⟩
  · simp only [slide, triangleSquaredDistance]
    rw [hw1, hw2, hv1, hv2] at hroot
    linarith
  · simp only [slide, crossOf]
    intro h0
    apply mul_ne_zero hl0 hcr
    rw [hw1, hw2, hv1, hv2]
    linarith

theorem second_slide (a b c : ℝ × ℝ)
    (hd : triangleSquaredDistance a b = triangleSquaredDistance c b) (h : crossOf a b c ≠ 0) :
    ∃ t, 0 < triangleSquaredDistance a c ∧
      triangleSquaredDistance a (slide b c a t) = triangleSquaredDistance a c ∧
      triangleSquaredDistance c (slide b c a t) = triangleSquaredDistance a c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only [crossOf, triangleSquaredDistance] at h hd ⊢
  set u1 := c1 - a1 with hu1
  set u2 := c2 - a2 with hu2
  set z1 := b1 - (a1 + c1) / 2 with hz1
  set z2 := b2 - (a2 + c2) / 2 with hz2
  have hperp : z1 * u1 + z2 * u2 = 0 := by
    rw [hz1, hz2, hu1, hu2]
    linarith
  have hcr : z2 * u1 - z1 * u2 ≠ 0 := by
    intro h0
    apply h
    rw [hz1, hz2, hu1, hu2] at h0
    linarith
  have hu : 0 < u1 ^ 2 + u2 ^ 2 := by
    by_contra hcon
    have h1 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
    have h2 : u2 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
    apply hcr
    rw [h1, h2]
    ring
  have hz : (z1 ^ 2 + z2 ^ 2) * (u1 ^ 2 + u2 ^ 2) = (z2 * u1 - z1 * u2) ^ 2 := by
    have : (z1 ^ 2 + z2 ^ 2) * (u1 ^ 2 + u2 ^ 2) =
        (z2 * u1 - z1 * u2) ^ 2 + (z1 * u1 + z2 * u2) ^ 2 := by ring
    rw [this, hperp]
    ring
  have hzpos : 0 < z1 ^ 2 + z2 ^ 2 := by
    have h1 : 0 < (z2 * u1 - z1 * u2) ^ 2 := by positivity
    rw [← hz] at h1
    exact pos_of_mul_pos_left h1 hu.le
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k ^ 2 * (z1 ^ 2 + z2 ^ 2) = 3 / 4 * (u1 ^ 2 + u2 ^ 2) := by
    refine ⟨Real.sqrt (3 / 4 * (u1 ^ 2 + u2 ^ 2) / (z1 ^ 2 + z2 ^ 2)), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨3 / 2 * (1 - k), ?_, ?_, ?_⟩
  · have : (a1 - c1) ^ 2 + (a2 - c2) ^ 2 = u1 ^ 2 + u2 ^ 2 := by rw [hu1, hu2]; ring
    rw [this]
    exact hu
  · simp only [slide]
    have e1 : a1 - (b1 + 3 / 2 * (1 - k) * ((b1 + c1 + a1) / 3 - b1)) = -(u1 / 2) - k * z1 := by
      rw [hu1, hz1]; ring
    have e2 : a2 - (b2 + 3 / 2 * (1 - k) * ((b2 + c2 + a2) / 3 - b2)) = -(u2 / 2) - k * z2 := by
      rw [hu2, hz2]; ring
    have e3 : (a1 - c1) ^ 2 + (a2 - c2) ^ 2 = u1 ^ 2 + u2 ^ 2 := by rw [hu1, hu2]; ring
    rw [e1, e2, e3]
    linear_combination hk + k * hperp
  · simp only [slide]
    have e1 : c1 - (b1 + 3 / 2 * (1 - k) * ((b1 + c1 + a1) / 3 - b1)) = u1 / 2 - k * z1 := by
      rw [hu1, hz1]; ring
    have e2 : c2 - (b2 + 3 / 2 * (1 - k) * ((b2 + c2 + a2) / 3 - b2)) = u2 / 2 - k * z2 := by
      rw [hu2, hz2]; ring
    have e3 : (a1 - c1) ^ 2 + (a2 - c2) ^ 2 = u1 ^ 2 + u2 ^ 2 := by rw [hu1, hu2]; ring
    rw [e1, e2, e3]
    linear_combination hk - k * hperp

theorem sqDist_comm (a b : ℝ × ℝ) :
    triangleSquaredDistance a b = triangleSquaredDistance b a := by
  simp only [triangleSquaredDistance]
  ring

theorem crossOf_ne_zero {P : ToppPolygon 3} (h : toppNoncollinear P) :
    crossOf (P 0) (P 1) (P 2) ≠ 0 := by
  intro h0
  obtain ⟨i, j, k, hne⟩ := h
  apply hne
  simp only [crossOf] at h0
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> linarith

theorem centroid_three (P : ToppPolygon 3) : toppVertexCentroid P =
    (((P 0).1 + (P 1).1 + (P 2).1) / 3, ((P 0).2 + (P 1).2 + (P 2).2) / 3) := by
  simp [toppVertexCentroid, Fin.sum_univ_three]

theorem wishpool_solution : wishpool_target_prop := by
  intro P hP
  obtain ⟨t, h1, h2⟩ := first_slide _ _ _ (crossOf_ne_zero hP)
  set a := slide (P 0) (P 1) (P 2) t with ha
  obtain ⟨s, h3, h4, h5⟩ := second_slide a (P 1) (P 2) h1 h2
  set b := slide (P 1) (P 2) a s with hb
  refine ⟨2, fun k => if k = 0 then P else if k = 1 then ![a, P 1, P 2] else ![a, b, P 2],
    le_refl 2, rfl, ?_, ?_⟩
  · refine ⟨triangleSquaredDistance a (P 2), h3, ?_⟩
    intro i j hij
    have h4' := (sqDist_comm b a).trans h4
    have h5' := (sqDist_comm b (P 2)).trans h5
    have h6 := sqDist_comm (P 2) a
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | rfl
  · intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · refine ⟨0, ?_, Or.inl ⟨t, ?_⟩⟩
      · intro j hj
        fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl
      · show a = P 0 + t • (toppVertexCentroid P - P 0)
        rw [centroid_three, ha]
        rfl
    · refine ⟨1, ?_, Or.inl ⟨s, ?_⟩⟩
      · intro j hj
        fin_cases j
        · rfl
        · exact absurd rfl hj
        · rfl
      · show b = P 1 + s • (toppVertexCentroid ![a, P 1, P 2] - P 1)
        rw [centroid_three, hb]
        have e1 : (a.1 + (P 1).1 + (P 2).1) / 3 = ((P 1).1 + (P 2).1 + a.1) / 3 := by ring
        have e2 : (a.2 + (P 1).2 + (P 2).2) / 3 = ((P 1).2 + (P 2).2 + a.2) / 3 := by ring
        show slide (P 1) (P 2) a s = P 1 + s •
          (((a.1 + (P 1).1 + (P 2).1) / 3, (a.2 + (P 1).2 + (P 2).2) / 3) - P 1)
        rw [e1, e2]
        rfl
