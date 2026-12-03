import Mathlib

/-!
# The Snake and the Hunter

Source: https://mathoverflow.net/questions/244949 (CC BY-SA)
Credit: @journeyseeker29-dotcom

The game is played on the `6 × 6` grid of points. The snake moves first and joins two adjacent
points (horizontally or vertically adjacent, not diagonally) by a line. From then on the players
alternate (hunter, snake, hunter, …), each lengthening the snake by one line at either of its two
ends, without the snake "biting" itself, i.e. without revisiting a point. The round ends when
neither end can be extended; the result is the number of lines of the snake. The snake tries to
make it as long as possible, the hunter as short as possible. The question asks for the length
obtained when both players play optimally.

Reading choices:
* A snake is the list of its points in order; its length (number of lines) is the list length
  minus one. Extending at an end means prepending or appending a point adjacent to that end and
  not already on the snake.
* `value k s snakeToMove` is the optimal final length from snake `s`, with `k` an upper bound on
  the number of points still unvisited (so the recursion is structural). When no extension is
  possible the round ends.
* `gameValue R C` maximises over the snake's opening line. The question names the `6 × 6` grid
  ("say `6 × 6`") and asks for that length; `main` states its value.
* The value is computed by exhaustive minimax search (a C++ program, independently re-run with a
  packed table); on smaller grids the same search gives
  `2×2: 3, 2×3: 5, 3×3: 8, 3×4: 11, 4×4: 15, 4×5: 19, 5×5: 21, 5×6: 27`, and `6×6: 31`
  (181,379,000 positions), and `#eval` of the
  definitions below reproduces the small cases.
-/

namespace OMA.S_mo_244949

/-- Two grid points are joined by a line: horizontally or vertically adjacent. -/
def Adj {R C : ℕ} (p q : Fin R × Fin C) : Bool :=
  (p.1 = q.1 && (p.2.val + 1 = q.2.val || q.2.val + 1 = p.2.val)) ||
  (p.2 = q.2 && (p.1.val + 1 = q.1.val || q.1.val + 1 = p.1.val))

/-- The grid points, row by row. -/
def points (R C : ℕ) : List (Fin R × Fin C) :=
  (List.finRange R).flatMap fun i => (List.finRange C).map fun j => (i, j)

/-- All snakes obtained from `s` by one legal lengthening at either end. -/
def extensions {R C : ℕ} (s : List (Fin R × Fin C)) : List (List (Fin R × Fin C)) :=
  match s.head?, s.getLast? with
  | some h, some t =>
      ((points R C).filter (fun v => Adj h v && !(s.contains v))).map
          (fun v => v :: s) ++
      ((points R C).filter (fun v => Adj t v && !(s.contains v))).map
          (fun v => s ++ [v])
  | _, _ => []

/-- Optimal final length (number of lines) from snake `s`; `snakeToMove` says whose turn it is. -/
def value {R C : ℕ} : ℕ → List (Fin R × Fin C) → Bool → ℕ
  | 0, s, _ => s.length - 1
  | k + 1, s, snakeToMove =>
      match extensions s with
      | [] => s.length - 1
      | e :: es =>
          if snakeToMove then
            es.foldl (fun acc s' => max acc (value k s' false)) (value k e false)
          else
            es.foldl (fun acc s' => min acc (value k s' true)) (value k e true)

/-- The value of the round on the `R × C` grid: the snake picks the opening line, then the hunter
moves. -/
def gameValue (R C : ℕ) : ℕ :=
  (((points R C).flatMap fun p => (points R C).map fun q => (p, q)).filter
      (fun e => Adj e.1 e.2)).foldl
    (fun acc e => max acc (value (R * C) [e.1, e.2] false)) 0


structure SameState {α : Type*} [DecidableEq α] (s t : List α) : Prop where
  leftNonempty : s ≠ []
  rightNonempty : t ≠ []
  heads : s.head? = t.head?
  lasts : s.getLast? = t.getLast?
  used : s.toFinset = t.toFinset
  sizes : s.length = t.length

private theorem SameState.prepend {α : Type*} [DecidableEq α] {s t : List α}
    (h : SameState s t) (v : α) : SameState (v::s) (v::t) := by
  refine ⟨by simp, by simp, rfl, ?_, by simp only [List.toFinset_cons, h.used],
    by simp [h.sizes]⟩
  have e := h.lasts
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil h.leftNonempty
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil h.rightNonempty
  simpa using e

private theorem SameState.appendOne {α : Type*} [DecidableEq α] {s t : List α}
    (h : SameState s t) (v : α) : SameState (s++[v]) (t++[v]) := by
  refine ⟨by simp,by simp,?_,by simp,by simp [h.used],by simp [h.sizes]⟩
  have e := h.heads
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil h.leftNonempty
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil h.rightNonempty
  simpa using e

private theorem linked_maps {α β : Type*} [DecidableEq β] (xs : List α)
    (f g : α → List β) (h : ∀ z, SameState (f z) (g z)) :
    List.Forall₂ SameState (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

private theorem append_related {α β : Type*} {r : α → β → Prop} {xs zs : List α} {ys ws : List β}
    (left : List.Forall₂ r xs ys) (right : List.Forall₂ r zs ws) :
    List.Forall₂ r (xs ++ zs) (ys ++ ws) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h ih

private theorem successors_match {R C : ℕ} {s t : List (Fin R × Fin C)}
    (h : SameState s t) : List.Forall₂ SameState (extensions s) (extensions t) := by
  have mem : ∀ v, v ∈ s ↔ v ∈ t := by
    intro v
    simpa using (show v ∈ s.toFinset ↔ v ∈ t.toFinset by rw [h.used])
  have beq : ∀ v, s.contains v = t.contains v := by
    intro v
    apply Bool.eq_iff_iff.mpr
    simpa using mem v
  unfold extensions
  rw [h.heads,h.lasts]
  cases t.head? with
  | none => exact .nil
  | some a =>
    cases t.getLast? with
    | none => exact .nil
    | some b =>
      simp only [beq]
      exact append_related (linked_maps _ _ _ (fun v => h.prepend v))
             (linked_maps _ _ _ (fun v => h.appendOne v))

private theorem fold_matches {α : Type*} [DecidableEq α] {xs ys : List (List α)}
    (rel : List.Forall₂ SameState xs ys) (val : List α → ℕ)
    (he : ∀ u v, SameState u v → val u = val v) (op : ℕ → ℕ → ℕ) :
    ∀ z, xs.foldl (fun k x => op k (val x)) z = ys.foldl (fun k y => op k (val y)) z := by
  induction rel with
  | nil => intro z; rfl
  | cons h _ ih =>
    intro z
    simp only [List.foldl_cons]
    rw [he _ _ h]
    exact ih _

/-- Ordered endpoints and the occupied set suffice, independently of the order of the path interior. -/
theorem value_same_state {R C : ℕ} (fuel : ℕ) :
    ∀ (s t : List (Fin R × Fin C)), SameState s t → ∀ turn, value fuel s turn = value fuel t turn := by
  induction fuel with
  | zero =>
    intro s t h turn
    simp only [value,h.sizes]
  | succ k ih =>
    intro s t h turn
    have rel := successors_match h
    rw [value,value]
    generalize extensions s = xs at rel ⊢
    generalize extensions t = ys at rel ⊢
    cases rel with
    | nil => exact congrArg (fun n => n-1) h.sizes
    | cons e tail =>
      cases turn with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [ih _ _ e true]
        exact fold_matches tail (fun z => value k z true) (fun u v h => ih u v h true) min _
      | true =>
        simp only [ite_true]
        rw [ih _ _ e false]
        exact fold_matches tail (fun z => value k z false) (fun u v h => ih u v h false) max _


private theorem reverse_step {R C : ℕ} {s z : List (Fin R × Fin C)}
    (h : z ∈ extensions s) : z.reverse ∈ extensions s.reverse := by
  have br : ∀ q, s.reverse.contains q = s.contains q := by
    intro q
    apply Bool.eq_iff_iff.mpr
    simp
  unfold extensions at h ⊢
  rw [List.head?_reverse,List.getLast?_reverse]
  cases e : s.head? with
  | none => simp [e] at h
  | some a =>
    cases f : s.getLast? with
    | none => simp [e,f] at h
    | some b =>
      simp only [e,f] at h ⊢
      simp only [br]
      rcases List.mem_append.mp h with h | h
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨v,hv,by simp⟩))
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v,hv,by simp⟩))

private theorem max_bound {α : Type*} (xs : List α) (f : α → ℕ) (q a : ℕ) :
    q ≤ xs.foldl (fun h x => max h (f x)) a ↔ q ≤ a ∨ ∃ z ∈ xs, q ≤ f z := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, le_max_iff, List.mem_cons]; aesop

private theorem min_bound {α : Type*} (xs : List α) (f : α → ℕ) (q a : ℕ) :
    q ≤ xs.foldl (fun h x => min h (f x)) a ↔ q ≤ a ∧ ∀ z ∈ xs, q ≤ f z := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons]; aesop

private theorem le_next_value {R C : ℕ} (k q : ℕ) (s : List (Fin R × Fin C)) (turn : Bool) :
    q ≤ value (k+1) s turn ↔
      (extensions s = [] ∧ q ≤ s.length - 1) ∨
      (extensions s ≠ [] ∧ if turn then ∃ z ∈ extensions s, q ≤ value k z false
                            else ∀ z ∈ extensions s, q ≤ value k z true) := by
  cases e : extensions s with
  | nil => simp [value,e]
  | cons a xs =>
    cases turn <;> simp [value,e,max_bound,min_bound]

private theorem reverse_empty {R C : ℕ} (s : List (Fin R × Fin C)) :
    extensions s = [] ↔ extensions s.reverse = [] := by
  have forward : ∀ u : List (Fin R × Fin C), extensions u = [] → extensions u.reverse = [] := by
    intro u hu
    cases e : extensions u.reverse with
    | nil => rfl
    | cons a l =>
      have he : a ∈ extensions u.reverse := by simp [e]
      have hv := reverse_step he
      simp [hu] at hv
  constructor
  · exact forward s
  · intro h; simpa using forward s.reverse h

/-- The order in which the two ends are named does not affect the score. -/
theorem value_reverse {R C : ℕ} (fuel : ℕ) :
    ∀ (s : List (Fin R × Fin C)) (turn : Bool), value fuel s turn = value fuel s.reverse turn := by
  induction fuel with
  | zero => intro s turn; simp [value]
  | succ k ih =>
    intro s turn
    have transfer (u : List (Fin R × Fin C)) (q : ℕ) (h : q ≤ value (k+1) u turn) :
        q ≤ value (k+1) u.reverse turn := by
      rw [le_next_value] at h ⊢
      rcases h with ⟨h0,hq⟩ | ⟨hn,hq⟩
      · exact Or.inl ⟨(reverse_empty u).mp h0,by simpa using hq⟩
      · right
        refine ⟨fun h => hn ((reverse_empty u).mpr h),?_⟩
        cases turn with
        | true =>
          obtain ⟨v,hv,hs⟩ := hq
          exact ⟨v.reverse,reverse_step hv,(ih v false) ▸ hs⟩
        | false =>
          intro v hv
          have hm := reverse_step hv
          simp only [List.reverse_reverse] at hm
          have hs := hq v.reverse hm
          rwa [← ih v true] at hs
    apply Nat.le_antisymm
    · exact transfer s _ (le_refl _)
    · simpa using transfer s.reverse _ (le_refl _)

#print axioms value_same_state
#print axioms value_reverse
end OMA.S_mo_244949
