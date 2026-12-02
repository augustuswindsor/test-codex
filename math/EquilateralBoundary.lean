import Mathlib

/-!
# Exact dispersion on the boundary of a unit equilateral triangle

Special case explicitly requested in MathOverflow question 512085. The extremal
theorem proves both attainability and the matching upper bound for every n >= 2.
Coordinates are in the two unit edge directions; dsq_cartesian identifies the
quadratic form with the usual squared Euclidean distance.
-/

namespace BoundaryPacking

abbrev Point := ℝ × ℝ

def dsq (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2)^2

def onBoundary (k : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (k : ℝ) ∧
    (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = (k : ℝ))

private def boundaryGrid (k i : ℕ) : ℕ × ℕ :=
  if i < k then (i, 0)
  else if i < 2 * k then (2 * k - i, i - k)
  else (0, 3 * k - i)

private theorem boundaryGrid_injective {k i j : ℕ}
    (hi : i < 3 * k) (hj : j < 3 * k)
    (h : boundaryGrid k i = boundaryGrid k j) : i = j := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  by_cases hki : i < k <;> by_cases hkj : j < k <;>
    by_cases hki' : i < 2 * k <;> by_cases hkj' : j < 2 * k <;>
    simp [boundaryGrid, hki, hkj, hki', hkj'] at hx hy <;> omega

private theorem boundaryGrid_onBoundary {k i : ℕ} :
    onBoundary k ((boundaryGrid k i).1, (boundaryGrid k i).2) := by
  obtain hsum : (boundaryGrid k i).1 + (boundaryGrid k i).2 ≤ k := by
    by_cases hki : i < k <;> by_cases hki' : i < 2 * k <;>
      simp [boundaryGrid, hki, hki'] <;> omega
  obtain hside : (boundaryGrid k i).1 = 0 ∨ (boundaryGrid k i).2 = 0 ∨
      (boundaryGrid k i).1 + (boundaryGrid k i).2 = k := by
    by_cases hki : i < k
    · simp [boundaryGrid, hki]
    · by_cases hki' : i < 2 * k
      · right
        right
        simp [boundaryGrid, hki, hki']
        omega
      · simp [boundaryGrid, hki, hki']
  unfold onBoundary
  dsimp only
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · exact_mod_cast hsum
  · rcases hside with h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast h))

private theorem integral_spacing {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ a^2 + a * b + b^2 := by
  have hpos : 0 < a^2 + a * b + b^2 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := h.resolve_right (fun hn => hn hb)
      simpa [hb] using sq_pos_of_ne_zero ha
    · nlinarith only [sq_nonneg (2 * a + b), sq_pos_of_ne_zero hb]
  omega

theorem gridPacking (k : ℕ) (_hk : 0 < k) :
    ∃ p : Fin (3 * k) → Point, (∀ i, onBoundary k (p i)) ∧
      ∀ i j, i ≠ j → 1 ≤ dsq (p i) (p j) := by
  let p : Fin (3 * k) → Point :=
    fun i => ((boundaryGrid k i.val).1, (boundaryGrid k i.val).2)
  refine ⟨p, fun i => boundaryGrid_onBoundary (k := k) (i := i.val), ?_⟩
  intro i j hij
  let a : ℤ := ((boundaryGrid k i.val).1 : ℤ) - (boundaryGrid k j.val).1
  let b : ℤ := ((boundaryGrid k i.val).2 : ℤ) - (boundaryGrid k j.val).2
  have hnz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hij
    apply Fin.ext
    apply boundaryGrid_injective i.isLt j.isLt
    apply Prod.ext
    · exact_mod_cast (sub_eq_zero.mp h.1)
    · exact_mod_cast (sub_eq_zero.mp h.2)
  have hsep : (1 : ℝ) ≤ ((a^2 + a * b + b^2 : ℤ) : ℝ) := by
    exact_mod_cast integral_spacing hnz
  push_cast at hsep
  simpa [dsq, p, a, b] using hsep

end BoundaryPacking

namespace BoundaryPacking

private def edge (K : ℝ) (e : Fin 3) (t : ℝ) : Point :=
  if e = 0 then (t, 0) else if e = 1 then (K - t, t) else (0, K - t)

private def previous (e : Fin 3) : Fin 3 :=
  if e = 0 then 2 else if e = 1 then 0 else 1

private def following (e : Fin 3) : Fin 3 :=
  if e = 0 then 1 else if e = 1 then 2 else 0

private theorem prev_follow (e : Fin 3) : previous (following e) = e := by
  fin_cases e <;> decide

private theorem edge_param {k : ℕ} {p : Point} (h : onBoundary k p) :
    ∃ e : Fin 3, ∃ t : ℝ, 0 ≤ t ∧ t ≤ k ∧ p = edge k e t := by
  rcases p with ⟨x,y⟩
  rcases h with ⟨hx,hy,hs,hx0 | hy0 | hdiag⟩
  · change x = 0 at hx0
    subst x
    refine ⟨2, (k : ℝ) - y, ?_, ?_, ?_⟩
    · change 0 + y ≤ (k : ℝ) at hs
      linarith
    · change 0 ≤ y at hy
      linarith
    · simp [edge]
  · change y = 0 at hy0
    subst y
    refine ⟨0, x, hx, ?_, ?_⟩
    · change x + 0 ≤ (k : ℝ) at hs
      linarith
    · simp [edge]
  · change x + y = (k : ℝ) at hdiag
    change 0 ≤ x at hx
    refine ⟨1, y, hy, by linarith, ?_⟩
    simp [edge, ← hdiag]

private theorem same_edge (K t u : ℝ) (e : Fin 3) :
    dsq (edge K e t) (edge K e u) = (t-u)^2 := by
  fin_cases e <;> norm_num [edge, dsq] <;> ring

private theorem at_corner (K t u : ℝ) (e : Fin 3) :
    dsq (edge K e t) (edge K (previous e) (K-u)) = t^2 + u^2 - t*u := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases e <;> norm_num [edge, previous, dsq, h20, h21] <;> ring

private theorem dsq_symm (p q : Point) : dsq p q = dsq q p := by
  unfold dsq
  ring

private theorem interval_bound {a b c : ℝ}
    (ha : c ≤ a) (ha' : a ≤ c+1) (hb : c ≤ b) (hb' : b ≤ c+1) :
    (a-b)^2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1+(a-b) by linarith) (show 0 ≤ 1-(a-b) by linarith)]

private theorem corner_bound {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : t^2 + u^2 - t*u ≤ 1 := by
  rcases le_total t u with h | h
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 1+u by linarith)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by linarith)]

private def cell (k : ℕ) (e : Fin 3) (j : Fin (k-1)) (p : Point) : Prop :=
  if j.val = 0 then
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = edge k e t) ∨
    (∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ p = edge k (previous e) (k-u))
  else ∃ t : ℝ, (j.val : ℝ) ≤ t ∧ t ≤ (j.val : ℝ)+1 ∧ p = edge k e t

private theorem covered {k : ℕ} (hk : 2 ≤ k) {p : Point} (hp : onBoundary k p) :
    ∃ tag : Fin 3 × Fin (k-1), cell k tag.1 tag.2 p := by
  obtain ⟨e,t,ht,ht',rfl⟩ := edge_param hp
  let zero : Fin (k-1) := ⟨0,by omega⟩
  by_cases h : t ≤ 1
  · refine ⟨(e,zero), ?_⟩
    simp only [cell,zero]
    exact Or.inl ⟨t,ht,h,rfl⟩
  by_cases g : (k:ℝ)-1 ≤ t
  · refine ⟨(following e,zero), ?_⟩
    simp only [cell,zero, prev_follow]
    exact Or.inr ⟨(k:ℝ)-t, by linarith, by linarith, by simp⟩
  let j := ⌊t⌋₊
  have hjlo : (j:ℝ) ≤ t := Nat.floor_le ht
  have hjhi : t < (j:ℝ)+1 := Nat.lt_floor_add_one t
  have hkcast : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hjlt' : (j:ℝ) < ((k-1:ℕ):ℝ) := by linarith
  have hjlt : j < k-1 := by exact_mod_cast hjlt'
  have hjne : j ≠ 0 := by
    intro heq
    rw [heq, Nat.cast_zero, zero_add] at hjhi
    linarith
  refine ⟨(e,⟨j,hjlt⟩), ?_⟩
  simp only [cell, hjne, if_false]
  exact ⟨t,hjlo,le_of_lt hjhi,rfl⟩

private theorem cell_diameter {k : ℕ} {e : Fin 3} {j : Fin (k-1)} {p q : Point}
    (hp : cell k e j p) (hq : cell k e j q) : dsq p q ≤ 1 := by
  by_cases h : j.val = 0
  · simp only [cell,h,if_true] at hp hq
    rcases hp with ⟨a,ha,ha',rfl⟩ | ⟨a,ha,ha',rfl⟩ <;>
      rcases hq with ⟨b,hb,hb',rfl⟩ | ⟨b,hb,hb',rfl⟩
    · rw [same_edge]
      exact interval_bound (c:=0) ha (by linarith) hb (by linarith)
    · rw [at_corner]
      exact corner_bound ha ha' hb hb'
    · rw [dsq_symm, at_corner]
      exact corner_bound hb hb' ha ha'
    · rw [same_edge]
      exact interval_bound (c:=(k:ℝ)-1) (by linarith) (by linarith) (by linarith) (by linarith)
  · simp only [cell,h,if_false] at hp hq
    rcases hp with ⟨a,ha,ha',rfl⟩
    rcases hq with ⟨b,hb,hb',rfl⟩
    rw [same_edge]
    exact interval_bound ha ha' hb hb'

theorem scaledUpper {k n : ℕ} (hk : 2 ≤ k) (hn : 3*(k-1) < n)
    (p : Fin n → Point) (hp : ∀ i, onBoundary k (p i)) :
    ∃ i j, i ≠ j ∧ dsq (p i) (p j) ≤ 1 := by
  classical
  choose tag hit using fun i => covered hk (hp i)
  by_contra! sep
  have injective : Function.Injective tag := by
    intro i j h
    by_contra hne
    have hi := hit i
    rw [h] at hi
    exact (not_le_of_gt (sep i j hne)) (cell_diameter hi (hit j))
  have card := Fintype.card_le_of_injective tag injective
  simp at card
  omega

end BoundaryPacking

namespace BoundaryPacking

/-- Cartesian position in the unit equilateral triangle with vertices
(0,0), (1,0), and (1/2, sqrt(3)/2). -/
noncomputable def cartesian (p : Point) : Point := (p.1 + p.2 / 2, Real.sqrt 3 * p.2 / 2)

theorem dsq_cartesian (p q : Point) :
    dsq p q = ((cartesian p).1 - (cartesian q).1)^2 +
      ((cartesian p).2 - (cartesian q).2)^2 := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold cartesian dsq
  dsimp only
  ring_nf
  rw [hs]
  ring

end BoundaryPacking

namespace BoundaryPacking

private def dilate (r : ℝ) (p : Point) : Point := (r * p.1, r * p.2)

private theorem dilate_onBoundary {k l : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hkl : r * (k : ℝ) = (l : ℝ)) {p : Point}
    (hp : onBoundary k p) : onBoundary l (dilate r p) := by
  rcases hp with ⟨hx, hy, hsum, hside⟩
  refine ⟨mul_nonneg hr hx, mul_nonneg hr hy, ?_, ?_⟩
  · change r * p.1 + r * p.2 ≤ (l : ℝ)
    rw [← mul_add, ← hkl]
    exact mul_le_mul_of_nonneg_left hsum hr
  · rcases hside with h | h | h
    · exact Or.inl (by simp [dilate, h])
    · exact Or.inr (Or.inl (by simp [dilate, h]))
    · right
      right
      change r * p.1 + r * p.2 = (l : ℝ)
      rw [← mul_add, h, hkl]

private theorem dsq_dilate (r : ℝ) (p q : Point) :
    dsq (dilate r p) (dilate r q) = r^2 * dsq p q := by
  unfold dsq dilate
  ring

private theorem sq_sub_le_add_of_unit {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (a - b)^2 ≤ a + b := by
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha'), mul_nonneg hb (sub_nonneg.mpr hb'),
    mul_nonneg ha hb]

private theorem unitTriangleDiameter {p q : Point}
    (hp : onBoundary 1 p) (hq : onBoundary 1 q) : dsq p q ≤ 1 := by
  rcases hp with ⟨hpx, hpy, hpadd, _⟩
  rcases hq with ⟨hqx, hqy, hqadd, _⟩
  norm_num only [Nat.cast_one] at hpadd hqadd
  have hx := sq_sub_le_add_of_unit hpx (by linarith) hqx (by linarith)
  have hy := sq_sub_le_add_of_unit hpy (by linarith) hqy (by linarith)
  have hz := sq_sub_le_add_of_unit
    (a := 1 - p.1 - p.2) (b := 1 - q.1 - q.2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold dsq
  nlinarith only [hx, hy, hz]

/-- The largest possible minimum squared distance for `n` points on the boundary
of a unit equilateral triangle, in triangular coordinates. -/
theorem unitEquilateralBoundaryPacking (n : ℕ) (hn : 2 ≤ n) :
    let k := (n + 2) / 3
    (∃ p : Fin n → Point, (∀ i, onBoundary 1 (p i)) ∧
      ∀ i j, i ≠ j → 1 / (k : ℝ)^2 ≤ dsq (p i) (p j)) ∧
    (∀ p : Fin n → Point, (∀ i, onBoundary 1 (p i)) →
      ∃ i j, i ≠ j ∧ dsq (p i) (p j) ≤ 1 / (k : ℝ)^2) := by
  let k := (n + 2) / 3
  have hk : 0 < k := by
    dsimp [k]
    omega
  have hnle : n ≤ 3 * k := by
    dsimp [k]
    omega
  have hngt : 3 * (k - 1) < n := by
    dsimp [k]
    omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · obtain ⟨q, hq, hsep⟩ := gridPacking k hk
    let emb : Fin n → Fin (3 * k) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnle⟩
    let r : ℝ := 1 / (k : ℝ)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hscale : r * (k : ℝ) = (1 : ℝ) := by
      dsimp [r]
      field_simp
    have hrSq : r^2 = 1 / (k : ℝ)^2 := by simp [r]
    refine ⟨fun i => dilate r (q (emb i)), ?_, ?_⟩
    · intro i
      exact dilate_onBoundary hr (by simpa using hscale) (hq (emb i))
    · intro i j hij
      have he : emb i ≠ emb j := by
        intro h
        apply hij
        apply Fin.ext
        exact congrArg (fun x : Fin (3 * k) => x.val) h
      have hmul := mul_le_mul_of_nonneg_left (hsep (emb i) (emb j) he) (sq_nonneg r)
      change 1 / (k : ℝ)^2 ≤ dsq (dilate r (q (emb i))) (dilate r (q (emb j)))
      rw [← hrSq, dsq_dilate]
      simpa only [mul_one] using hmul
  · intro p hp
    by_cases hk1 : k = 1
    · let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      refine ⟨i, j, ?_, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        simp [i, j] at hv
      · change dsq (p i) (p j) ≤ 1 / (k : ℝ)^2
        simpa [hk1] using unitTriangleDiameter (hp i) (hp j)
    · have hk2 : 2 ≤ k := by omega
      let q : Fin n → Point := fun i => dilate (k : ℝ) (p i)
      have hq : ∀ i, onBoundary k (q i) :=
        fun i => dilate_onBoundary hkR.le (by simp) (hp i)
      obtain ⟨i, j, hij, hdist⟩ := scaledUpper hk2 hngt q hq
      refine ⟨i, j, hij, ?_⟩
      change dsq (p i) (p j) ≤ 1 / (k : ℝ)^2
      apply (le_div_iff₀ (sq_pos_of_pos hkR)).2
      simpa only [q, dsq_dilate, mul_comm (dsq (p i) (p j))] using hdist

end BoundaryPacking

#print axioms BoundaryPacking.dsq_cartesian
#print axioms BoundaryPacking.unitEquilateralBoundaryPacking
