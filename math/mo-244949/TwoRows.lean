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


/- Qi Wang (@augustuswindsor), with OpenAI Codex.
   From a rung at the left edge, the snake mirrors the hunter's choice of row in
   the next column. Two moves always fill the next column and realign the ends.
   A simple path on the board contains at most 2*C vertices. -/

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

private abbrev Square (C : ℕ) := Fin 2 × Fin C
private def topCell {C : ℕ} (j : Fin C) : Square C := (0,j)
private def botCell {C : ℕ} (j : Fin C) : Square C := (1,j)

private structure Paired {C : ℕ} (j : Fin C) (s : List (Square C)) : Prop where
  head : s.head? = some (topCell j)
  tail : s.getLast? = some (botCell j)
  occupied : ∀ v, v ∈ s ↔ v.2.val ≤ j.val
  size : s.length = 2*(j.val+1)

private theorem grid_mem {R C : ℕ} (v : Fin R × Fin C) : v ∈ points R C := by
  rcases v with ⟨r,c⟩
  simp [points]

private theorem step_form {R C : ℕ} {s z : List (Fin R × Fin C)} {u v : Fin R × Fin C}
    (h : s.head? = some u) (t : s.getLast? = some v) :
    z ∈ extensions s ↔
     (∃ w, Adj u w = true ∧ w ∉ s ∧ w :: s = z) ∨
     (∃ w, Adj v w = true ∧ w ∉ s ∧ s ++ [w] = z) := by
  simp [extensions,h,t,List.mem_map,List.mem_filter,grid_mem,and_assoc]

private theorem next_only {C : ℕ} {r : Fin 2} {j k : Fin C} {v : Square C}
    (step : k.val = j.val+1) (adj : Adj (r,j) v = true) (outside : j.val < v.2.val) :
    v = (r,k) := by
  rcases v with ⟨row,col⟩
  simp only [Adj,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at adj
  rcases adj with ⟨hr,hc | hc⟩ | ⟨hc,_⟩
  · change j.val + 1 = col.val at hc
    exact Prod.ext hr.symm (Fin.ext (hc.symm.trans step.symm))
  · change j.val < col.val at outside
    omega
  · change j.val < col.val at outside
    have eq := congrArg Fin.val hc
    omega

private theorem paired_next {C : ℕ} {j k : Fin C} {s : List (Square C)}
    (step : k.val=j.val+1) (ps : Paired j s) :
    Paired k ((topCell k :: s) ++ [botCell k]) := by
  refine ⟨by simp,by rw [List.getLast?_append]; rfl,?_,by simp [ps.size]; omega⟩
  intro v
  simp only [List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,ps.occupied]
  constructor
  · rintro (rfl | h | rfl)
    · exact le_rfl
    · omega
    · exact le_rfl
  · intro hv
    by_cases prev : v.2.val ≤ j.val
    · exact Or.inr (Or.inl prev)
    · have hc : v.2 = k := Fin.ext (by omega)
      rcases v with ⟨r,c⟩
      change c = k at hc
      subst c
      fin_cases r <;> simp [topCell,botCell]

private theorem paired_play {C : ℕ} {j k : Fin C} {s : List (Square C)}
    (step : k.val=j.val+1) (ps : Paired j s) :
    extensions s ≠ [] ∧
      ∀ z ∈ extensions s, ((topCell k :: s) ++ [botCell k]) ∈ extensions z := by
  have atEven (r : Fin 2) : Adj (r,j) (r,k) = true := by simp [Adj,step]
  have fresh (r : Fin 2) : (r,k) ∉ s := by
    rw [ps.occupied]; change ¬ k.val ≤ j.val; omega
  have topFresh := fresh 0
  have botFresh := fresh 1
  have topOk : (topCell k :: s) ∈ extensions s :=
    (step_form ps.head ps.tail).mpr (Or.inl ⟨_,atEven 0,topFresh,rfl⟩)
  have sn : s ≠ [] := by intro he; have bad := ps.head; simp [he] at bad
  refine ⟨fun he => by simp [he] at topOk,?_⟩
  intro z hz
  rcases (step_form ps.head ps.tail).mp hz with ⟨w,hw,hf,rfl⟩ | ⟨w,hw,hf,rfl⟩
  · have out : j.val < w.2.val := Nat.lt_of_not_ge (fun h => hf ((ps.occupied w).mpr h))
    have eq : w = topCell k := next_only step hw out
    subst w
    have tail : (topCell k :: s).getLast? = some (botCell j) := by
      obtain ⟨v,vs,hs⟩ := List.exists_cons_of_ne_nil sn
      simpa [hs] using ps.tail
    apply (step_form (by rfl) tail).mpr
    right; refine ⟨botCell k,atEven 1,?_,rfl⟩
    simpa [topCell,botCell] using botFresh
  · have out : j.val < w.2.val := Nat.lt_of_not_ge (fun h => hf ((ps.occupied w).mpr h))
    have eq : w = botCell k := next_only step hw out
    subst w
    have head : (s++[botCell k]).head? = some (topCell j) := by
      obtain ⟨v,vs,hs⟩ := List.exists_cons_of_ne_nil sn
      simpa [hs] using ps.head
    apply (step_form head (v := botCell k) (by simp)).mpr
    left; refine ⟨topCell k,atEven 0,?_,rfl⟩
    simpa [topCell,botCell] using topFresh

private theorem paired_finished {C : ℕ} {j : Fin C} {s : List (Square C)}
    (last : j.val+1 = C) (ps : Paired j s) : extensions s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  rcases (step_form ps.head ps.tail).mp hz with ⟨w,_,hf,_⟩ | ⟨w,_,hf,_⟩ <;>
    exact hf ((ps.occupied w).mpr (by have h := w.2.isLt; omega))

private theorem paired_lower {C : ℕ} (fuel : ℕ) :
    ∀ (j : Fin C) (s : List (Square C)), Paired j s →
      2*(C-(j.val+1)) ≤ fuel → 2*C-1 ≤ value fuel s false := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro j s ps enough
    by_cases done : j.val+1 = C
    · have empty := paired_finished done ps
      have len := ps.size
      cases fuel <;> simp [value,empty,len,done]
    · have next_lt : j.val+1 < C := by have := j.isLt; omega
      let k : Fin C := ⟨j.val+1,next_lt⟩
      have step : k.val=j.val+1 := rfl
      have playable := paired_play step ps
      have possible := paired_next step ps
      have two : 2 ≤ fuel := by omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f+2 := ⟨fuel-2,by omega⟩
      apply (le_next_value _ _ _ false).mpr
      right; refine ⟨playable.1,?_⟩
      intro z hz
      have reply := playable.2 z hz
      apply (le_next_value _ _ _ true).mpr
      right; refine ⟨fun e => by simp [e] at reply,?_⟩
      exact ⟨_,reply,ih f (by omega) k _ possible (by omega)⟩

private theorem step_nodup {R C : ℕ} {s z : List (Fin R × Fin C)}
    (nd : s.Nodup) (legal : z ∈ extensions s) : z.Nodup := by
  cases h : s.head? with
  | none => simp [extensions,h] at legal
  | some a =>
    cases t : s.getLast? with
    | none => simp [extensions,h,t] at legal
    | some b =>
      rcases (step_form h t).mp legal with ⟨w,_,hn,rfl⟩ | ⟨w,_,hn,rfl⟩
      · exact List.nodup_cons.mpr ⟨hn,nd⟩
      · simp [List.nodup_append,nd]; aesop

private theorem capacity {R C : ℕ} (fuel : ℕ) : ∀ s : List (Fin R × Fin C),
    s.Nodup → ∀ turn, value fuel s turn ≤ R*C-1 := by
  induction fuel with
  | zero =>
    intro s nd turn
    have card := nd.length_le_card
    simp only [Fintype.card_prod,Fintype.card_fin] at card
    simpa [value] using Nat.sub_le_sub_right card 1
  | succ f ih =>
    intro s nd turn
    by_contra! tooBig
    have lower := (le_next_value f (R*C-1+1) s turn).mp (by omega)
    rcases lower with ⟨_,goal⟩ | ⟨nonempty,child⟩
    · have card := nd.length_le_card
      simp only [Fintype.card_prod,Fintype.card_fin] at card
      omega
    · cases turn with
      | true =>
        obtain ⟨z,hz,large⟩ := child
        have := ih z (step_nodup nd hz) false
        omega
      | false =>
        obtain ⟨z,rest,he⟩ := List.exists_cons_of_ne_nil nonempty
        have hz : z ∈ extensions s := by simp [he]
        have large := child z hz
        have := ih z (step_nodup nd hz) true
        omega

private theorem adj_distinct {R C : ℕ} {p q : Fin R × Fin C} (a : Adj p q = true) : p ≠ q := by
  rintro rfl
  simp [Adj] at a

/-- On every two-row board with at least one column the snake can visit every point. -/
theorem two_row_value (C : ℕ) (hc : 0 < C) : gameValue 2 C = 2*C-1 := by
  let zero : Fin C := ⟨0,hc⟩
  let s := [topCell zero,botCell zero]
  have ps : Paired zero s := by
    refine ⟨rfl,rfl,?_,rfl⟩
    rintro ⟨r,c⟩
    fin_cases r <;> simp [s,topCell,botCell,zero,Fin.ext_iff]
  have lower := paired_lower (2*C) zero s ps (by dsimp [zero]; omega)
  unfold gameValue
  let es := (((points 2 C).flatMap fun p => (points 2 C).map fun q => (p,q)).filter
      (fun e => Adj e.1 e.2))
  change es.foldl _ 0 = _
  have mem (u v : Square C) : (u,v) ∈ es ↔ Adj u v = true := by
    simp [es,grid_mem]
  apply Nat.le_antisymm
  · by_contra! large
    rcases (max_bound es (fun e => value (2*C) [e.1,e.2] false) (2*C-1+1) 0).mp (by omega) with impossible | ⟨⟨u,v⟩,hm,hs⟩
    · omega
    · have dist := adj_distinct ((mem u v).mp hm)
      have upper := capacity (2*C) [u,v] (by simp [dist]) false
      change 2*C-1+1 ≤ value (2*C) [u,v] false at hs
      omega
  · apply (max_bound es _ _ _).mpr
    exact Or.inr ⟨(topCell zero,botCell zero),(mem _ _).mpr (by simp [Adj,topCell,botCell]),lower⟩

#print axioms two_row_value

end OMA.S_mo_244949
