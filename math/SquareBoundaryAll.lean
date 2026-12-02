import Mathlib

/-!
# Exact dispersion on the boundary of a unit square

Every n at least two has an extremal configuration and a matching upper bound.
For n at least four, the proof scales the required separation to one and uses
the cyclic margins of the occupied sides. The upper-right quarter circle
provides the sharp bounds at adjacent sides.
-/

namespace SquareBoundary

private noncomputable def f (x : ℝ) : ℝ := Real.sqrt (1 - x^2)

private theorem f_nonneg (x : ℝ) : 0 ≤ f x := Real.sqrt_nonneg _

private theorem compare_squares {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt) (show 0 < x+y by linarith)
  nlinarith only [hp, h]

private theorem square_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y by linarith)]

private theorem f_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : (f x)^2 = 1 - x^2 := by
  exact Real.sq_sqrt (sub_nonneg.mpr (by simpa using square_mono hx hx'))

private theorem f_le_one (x : ℝ) : f x ≤ 1 := by
  unfold f
  simpa using Real.sqrt_le_sqrt (show 1-x^2 ≤ 1 by nlinarith only [sq_nonneg x])

private theorem f_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f y ≤ f x := by
  exact Real.sqrt_le_sqrt (sub_le_sub_left (square_mono hx hxy) 1)

private theorem f_f {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : f (f x) = x := by
  unfold f at ⊢
  change Real.sqrt (1 - (f x)^2) = x
  rw [f_sq hx hx', sub_sub_cancel]
  exact Real.sqrt_sq hx

private theorem f_zero : f 0 = 1 := by norm_num [f]

private theorem f_le_of_corner {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (h : 1 ≤ x^2 + y^2) : f x ≤ y := by
  exact compare_squares hy (by linarith only [f_sq hx hx', h])

private theorem f_concave {x y a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) : a*f x + b*f y ≤ f (a*x+b*y) := by
  have hz : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hz' : a*x+b*y ≤ 1 := by
    calc
      a*x+b*y ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
        (mul_le_mul_of_nonneg_left hy' hb)
      _ = 1 := by linarith
  have hxx : x^2+(f x)^2 = 1 := by linarith only [f_sq hx hx']
  have hyy : y^2+(f y)^2 = 1 := by linarith only [f_sq hy hy']
  have hid : (a*x+b*y)^2+(a*f x+b*f y)^2 =
      (a+b)*(a*(x^2+(f x)^2)+b*(y^2+(f y)^2)) -
        a*b*((x-y)^2+(f x-f y)^2) := by ring
  rw [hxx, hyy] at hid
  simp only [mul_one, hab] at hid
  have hd : 0 ≤ a*b*((x-y)^2+(f x-f y)^2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact compare_squares (f_nonneg _) (by linarith only [hid, hd, f_sq hz hz'])

private noncomputable def h (r t : ℝ) : ℝ := f (r-f t)

private theorem h_antitone {r x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hx' : f x ≤ r) : h r y ≤ h r x :=
  f_antitone (sub_nonneg.mpr hx') (sub_le_sub_left (f_antitone hx hxy) r)

private theorem h_concave {r x y a b : ℝ}
    (hr : r ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hxr : f x ≤ r) (hyr : f y ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) : a*h r x + b*h r y ≤ h r (a*x+b*y) := by
  have hxr' : r-f x ≤ 1 := by linarith [f_nonneg x]
  have hyr' : r-f y ≤ 1 := by linarith [f_nonneg y]
  have hmix' : a*(r-f x)+b*(r-f y) = r-(a*f x+b*f y) := by
    calc
      _ = (a+b)*r-(a*f x+b*f y) := by ring
      _ = _ := by rw [hab, one_mul]
  have hz : 0 ≤ r-f (a*x+b*y) := by
    have hmin : min x y ≤ a*x+b*y := by
      calc
        _ = a*min x y+b*min x y := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    have hnonneg : 0 ≤ min x y := le_min hx hy
    have hminr : f (min x y) ≤ r := by
      rcases le_total x y with hxy | hyx
      · rwa [min_eq_left hxy]
      · rwa [min_eq_right hyx]
    exact sub_nonneg.mpr ((f_antitone hnonneg hmin).trans hminr)
  have hc : a*(r-f x)+b*(r-f y) ≥ r-f (a*x+b*y) := by
    rw [hmix']
    exact sub_le_sub_left (f_concave hx hx' hy hy' ha hb hab) r
  exact (f_concave (sub_nonneg.mpr hxr) hxr' (sub_nonneg.mpr hyr) hyr' ha hb hab).trans
    (f_antitone hz hc)

private theorem endpoint_bound {r u v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : f r ≤ u) (hv : f r ≤ v) (huv : u+v ≤ r) :
    1 + h r (r-f r) ≤ h r u + h r v := by
  let x := f r
  let y := r-x
  let w := r-u
  have hx : 0 ≤ x := f_nonneg r
  have hxy : x ≤ y := by dsimp [x,y] at *; linarith
  have hy' : y ≤ 1 := by dsimp [y]; linarith
  have hfx : f x = r := f_f hr hr'
  have hfy : f y ≤ r := (f_antitone hx hxy).trans_eq hfx
  have hfv : f v ≤ r := (f_antitone hx hv).trans_eq hfx
  have hwv : v ≤ w := by dsimp [w]; linarith
  have hw : h r w ≤ h r v := h_antitone (hx.trans hv) hwv hfv
  have hxval : h r x = 1 := by simp [h, hfx, f_zero]
  have hsum : h r x+h r y ≤ h r u+h r w := by
    rcases hxy.eq_or_lt with heq | hlt
    · have heqU : u = x := by dsimp [y] at heq; linarith
      have heqW : w = x := by dsimp [w]; dsimp [y] at heq; linarith
      simp [← heq, heqU, heqW]
    · let a := (y-u)/(y-x)
      let b := (u-x)/(y-x)
      have hd : 0 < y-x := sub_pos.mpr hlt
      have hu' : u ≤ y := by dsimp [y]; linarith
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu') hd.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu) hd.le
      have hab : a+b = 1 := by dsimp [a,b]; field_simp [ne_of_gt hd]; ring
      have hcomb : a*x+b*y = u := by dsimp [a,b]; field_simp [ne_of_gt hd]; ring
      have hcomb' : b*x+a*y = w := by
        calc
          _ = (b+a)*(x+y)-(a*x+b*y) := by ring
          _ = w := by rw [add_comm b a, hab, one_mul, hcomb]; dsimp [w,y]; ring
      have h₁ := h_concave hr' hx (hxy.trans hy') (hx.trans hxy) hy' hfx.le hfy ha hb hab
      have h₂ := h_concave hr' hx (hxy.trans hy') (hx.trans hxy) hy' hfx.le hfy hb ha
        (by rw [add_comm b a, hab])
      rw [hcomb] at h₁
      rw [hcomb'] at h₂
      calc
        h r x+h r y = (a+b)*(h r x+h r y) := by rw [hab, one_mul]
        _ = (a*h r x+b*h r y)+(b*h r x+a*h r y) := by ring
        _ ≤ _ := add_le_add h₁ h₂
  have hfinal := hsum.trans (add_le_add_right hw (h r u))
  rw [hxval] at hfinal
  exact hfinal

/-- The additive side length beyond q for a separated packing of 4q+3 points. -/
noncomputable def rho : ℝ := (Real.sqrt 6+Real.sqrt 2)/4

private noncomputable def d : ℝ := Real.sqrt 2/2

private theorem d_sq : d^2 = 1/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold d
  nlinarith only [hs]

private theorem rho_nonneg : 0 ≤ rho := by unfold rho; positivity

private theorem rho_le_one : rho ≤ 1 := by
  have h₂ : Real.sqrt 2 ≤ 3/2 := compare_squares (by norm_num) (by norm_num)
  have h₆ : Real.sqrt 6 ≤ 5/2 := compare_squares (by norm_num) (by norm_num)
  unfold rho
  linarith only [h₂,h₆]

private theorem f_rho : f rho = rho-d := by
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₆ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have horder : Real.sqrt 2 ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by norm_num)
  have hnonneg : 0 ≤ rho-d := by unfold rho d; linarith only [horder]
  have hsum : (rho-d)^2+rho^2 = 1 := by
    unfold rho d
    nlinarith only [h₂,h₆]
  apply le_antisymm
  · exact compare_squares hnonneg (by linarith only [f_sq rho_nonneg rho_le_one, hsum])
  · exact compare_squares (f_nonneg rho) (by linarith only [f_sq rho_nonneg rho_le_one, hsum])

/-- Corner obstruction for three consecutive heavy sides and one ordinary side.
The variables are endpoint margins in cyclic order and all four corner pairs
have squared distance at least 1. -/
theorem threeHeavyMargins {r a₀ b₀ u v a₂ b₂ a₃ b₃ : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃)
    (h₀ : a₀+b₀ ≤ r) (h₁ : u+v ≤ r) (h₂ : a₂+b₂ ≤ r) (h₃ : a₃+b₃ ≤ 1+r)
    (hc₀ : 1 ≤ b₀^2+u^2) (hc₁ : 1 ≤ v^2+a₂^2)
    (hc₂ : 1 ≤ b₂^2+a₃^2) (hc₃ : 1 ≤ b₃^2+a₀^2) : rho ≤ r := by
  have huR : u ≤ r := by linarith only [h₁,hv]
  have hvR : v ≤ r := by linarith only [h₁,hu]
  have hb₀R : b₀ ≤ r := by linarith only [h₀,ha₀]
  have ha₂R : a₂ ≤ r := by linarith only [h₂,hb₂]
  have hu' : f r ≤ u := f_le_of_corner hr hr' hu
    (by linarith only [hc₀,square_mono hb₀ hb₀R])
  have hv' : f r ≤ v := f_le_of_corner hr hr' hv
    (by linarith only [hc₁,square_mono ha₂ ha₂R])
  have hfU := f_le_of_corner hu (huR.trans hr') hb₀ (by linarith only [hc₀])
  have hfV := f_le_of_corner hv (hvR.trans hr') ha₂ hc₁
  have hleft : a₀ ≤ r-f u := by linarith only [h₀,hfU]
  have hright : b₂ ≤ r-f v := by linarith only [h₂,hfV]
  have hupperU : r-f u ≤ 1 := by linarith only [hr', f_nonneg u]
  have hupperV : r-f v ≤ 1 := by linarith only [hr', f_nonneg v]
  have hlast : h r u ≤ b₃ := (f_antitone ha₀ hleft).trans
    (f_le_of_corner ha₀ (hleft.trans hupperU) hb₃ (by linarith only [hc₃]))
  have hfirst : h r v ≤ a₃ := (f_antitone hb₂ hright).trans
    (f_le_of_corner hb₂ (hright.trans hupperV) ha₃ hc₂)
  have hend := endpoint_bound hr hr' hu' hv' h₁
  let t := r-f r
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hu',hv',h₁,hu]
  have ht' : t ≤ 1 := by dsimp [t]; linarith only [hr', f_nonneg r]
  have hfT : f t ≤ r := by
    have htLarge : f r ≤ t := by dsimp [t]; linarith only [hu',hv',h₁]
    exact (f_antitone (f_nonneg r) htLarge).trans_eq (f_f hr hr')
  have hz : f (r-f t) ≤ r := by
    change 1+h r t ≤ h r u+h r v at hend
    dsimp only [h] at hend hlast hfirst
    linarith only [hend, hlast, hfirst, h₃]
  have hz₀ : 0 ≤ r-f t := sub_nonneg.mpr hfT
  have hz₁ : r-f t ≤ 1 := by linarith only [hr', f_nonneg t]
  have hcomp : f r ≤ r-f t := f_le_of_corner hr hr' hz₀ (by
    linarith only [f_sq hz₀ hz₁, square_mono (f_nonneg _) hz])
  have htF : f t ≤ t := by dsimp [t]; linarith only [hcomp]
  have hd : d ≤ t := compare_squares ht (by
    linarith only [f_sq ht ht', square_mono (f_nonneg _) htF, d_sq])
  by_contra! hs
  have hf := f_antitone hr hs.le
  rw [f_rho] at hf
  dsimp [t] at hd
  linarith only [hs,hf,hd]

#print axioms SquareBoundary.threeHeavyMargins

abbrev Point := ℝ × ℝ

/-- Squared Euclidean distance in Cartesian coordinates. -/
def dsq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

/-- Boundary of the axis-aligned square with corners (0,0) and (L,L). -/
def onBoundary (L : ℝ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ L ∧
    (p.1 = 0 ∨ p.1 = L ∨ p.2 = 0 ∨ p.2 = L)

private def edge (L : ℝ) (e : Fin 4) (t : ℝ) : Point :=
  match e.val with
  | 0 => (t,0)
  | 1 => (L,t)
  | 2 => (L-t,L)
  | _ => (0,L-t)

private theorem edge_param {L : ℝ} {p : Point} (hp : onBoundary L p) :
    ∃ e : Fin 4, ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ p = edge L e t := by
  rcases p with ⟨x,y⟩
  rcases hp with ⟨hx,hx',hy,hy',hx₀ | hxL | hy₀ | hyL⟩
  · change x = 0 at hx₀
    refine ⟨3,L-y,by linarith,by linarith,?_⟩
    norm_num [edge,hx₀]
  · change x = L at hxL
    refine ⟨1,y,hy,hy',?_⟩
    norm_num [edge,hxL]
  · change y = 0 at hy₀
    refine ⟨0,x,hx,hx',?_⟩
    norm_num [edge,hy₀]
  · change y = L at hyL
    refine ⟨2,L-x,by linarith,by linarith,?_⟩
    norm_num [edge,hyL]

private theorem same_edge (L t u : ℝ) (e : Fin 4) :
    dsq (edge L e t) (edge L e u) = (t-u)^2 := by
  fin_cases e <;> norm_num [edge,dsq] <;> ring

private theorem at_corner (L b a : ℝ) (e : Fin 4) :
    dsq (edge L e (L-b)) (edge L (e+1) a) = b^2+a^2 := by
  fin_cases e
  · change dsq (edge L 0 (L-b)) (edge L 1 a) = _
    change (L-b-L)^2+(0-a)^2 = _
    ring
  · change dsq (edge L 1 (L-b)) (edge L 2 a) = _
    change (L-(L-a))^2+(L-b-L)^2 = _
    ring
  · change dsq (edge L 2 (L-b)) (edge L 3 a) = _
    change (L-(L-b)-0)^2+(L-(L-a))^2 = _
    ring
  · change dsq (edge L 3 (L-b)) (edge L 0 a) = _
    change (0-a)^2+(L-(L-b)-0)^2 = _
    ring

private theorem edge_margins {L : ℝ} (s : Finset ℝ) (hs : 0 < s.card)
    (hside : ∀ x ∈ s, 0 ≤ x ∧ x ≤ L)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ (x-y)^2) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ∈ s ∧ L-b ∈ s ∧
      a+b+(s.card:ℝ) ≤ L+1 := by
  let f := s.orderEmbOfFin rfl
  have hmem (i : Fin s.card) : f i ∈ s := ((s.orderIsoOfFin rfl) i).property
  let first : Fin s.card := ⟨0,hs⟩
  let last : Fin s.card := ⟨s.card-1,by omega⟩
  have hfit (j : ℕ) (hj : j < s.card) : f first+(j:ℝ) ≤ f ⟨j,hj⟩ := by
    induction j with
    | zero =>
      simp [first]
    | succ j ih =>
      let i : Fin s.card := ⟨j,by omega⟩
      let k : Fin s.card := ⟨j+1,hj⟩
      have hlt : i < k := by change j < j+1; omega
      have hinc : f i < f k := f.strictMono hlt
      have hsq := hgap (f k) (hmem k) (f i) (hmem i) (ne_of_gt hinc)
      have hone : 1 ≤ f k-f i := compare_squares (by linarith only [hinc]) (by simpa using hsq)
      have ih' : f first+(j:ℝ) ≤ f i := ih i.isLt
      change f first+((j+1:ℕ):ℝ) ≤ f k
      push_cast
      linarith only [ih',hone]
  have hspan := hfit (s.card-1) last.isLt
  change f first+((s.card-1:ℕ):ℝ) ≤ f last at hspan
  rw [Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one] at hspan
  refine ⟨f first,L-f last,(hside _ (hmem first)).1,
    sub_nonneg.mpr (hside _ (hmem last)).2,hmem first,?_,?_⟩
  · simpa using hmem last
  · linarith only [hspan]

private theorem count_pattern {q : ℕ} (m : Fin 4 → ℕ)
    (hs : m 0+m 1+m 2+m 3 = 4*q+3) (hc : ∀ e, m e ≤ q+1) :
    ∃ c : Fin 4, m c = q ∧ m (c+1) = q+1 ∧ m (c+2) = q+1 ∧ m (c+3) = q+1 := by
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc 2
  have h₃ := hc 3
  by_cases e₀ : m 0 = q
  · exact ⟨0,e₀,by change m 1 = _; omega,by change m 2 = _; omega,
      by change m 3 = _; omega⟩
  by_cases e₁ : m 1 = q
  · exact ⟨1,e₁,by change m 2 = _; omega,by change m 3 = _; omega,
      by change m 0 = _; omega⟩
  by_cases e₂ : m 2 = q
  · exact ⟨2,e₂,by change m 3 = _; omega,by change m 0 = _; omega,
      by change m 1 = _; omega⟩
  exact ⟨3,by omega,by change m 0 = _; omega,by change m 1 = _; omega,
    by change m 2 = _; omega⟩

private def dilate (x : ℝ) (p : Point) : Point := (x*p.1,x*p.2)

private theorem dilate_boundary {x L : ℝ} (hx : 0 ≤ x) {p : Point}
    (hp : onBoundary L p) : onBoundary (x*L) (dilate x p) := by
  rcases hp with ⟨ha,ha',hb,hb',he⟩
  refine ⟨mul_nonneg hx ha,mul_le_mul_of_nonneg_left ha' hx,mul_nonneg hx hb,
    mul_le_mul_of_nonneg_left hb' hx,?_⟩
  rcases he with h | h | h | h <;> simp [dilate,h]

private theorem dsq_dilate (x : ℝ) (p q : Point) :
    dsq (dilate x p) (dilate x q) = x^2*dsq p q := by
  unfold dsq dilate
  ring

private theorem edge_on_boundary {L t : ℝ} (e : Fin 4) (ht : 0 ≤ t) (ht' : t ≤ L) :
    onBoundary L (edge L e t) := by
  have hL : 0 ≤ L := ht.trans ht'
  have hLt : 0 ≤ L-t := sub_nonneg.mpr ht'
  have hLt' : L-t ≤ L := by linarith only [ht]
  fin_cases e
  · exact ⟨ht,ht',le_rfl,hL,Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨hL,le_rfl,ht,ht',Or.inr (Or.inl rfl)⟩
  · exact ⟨hLt,hLt',hL,le_rfl,Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨le_rfl,hL,hLt,hLt',Or.inl rfl⟩

private theorem dsq_symm (p q : Point) : dsq p q = dsq q p := by
  unfold dsq
  ring

private theorem opposite_separation (L t u : ℝ) (e : Fin 4) :
    L^2 ≤ dsq (edge L e t) (edge L (e+2) u) := by
  fin_cases e
  · change L^2 ≤ (t-(L-u))^2+(0-L)^2
    nlinarith only [sq_nonneg (t-(L-u))]
  · change L^2 ≤ (L-0)^2+(t-(L-u))^2
    nlinarith only [sq_nonneg (t-(L-u))]
  · change L^2 ≤ (L-t-u)^2+(L-0)^2
    nlinarith only [sq_nonneg (L-t-u)]
  · change L^2 ≤ (0-L)^2+(L-t-u)^2
    nlinarith only [sq_nonneg (L-t-u)]

private def edge_count (q : ℕ) (e : Fin 4) : ℕ := if e.val = 3 then q else q+1

private noncomputable def start_margin (e : Fin 4) : ℝ :=
  match e.val with
  | 0 => 0
  | 1 => f rho
  | 2 => d
  | _ => rho

private noncomputable def end_margin (e : Fin 4) : ℝ :=
  match e.val with
  | 0 => rho
  | 1 => d
  | 2 => f rho
  | _ => 1

private theorem margin_total (q : ℕ) (e : Fin 4) :
    start_margin e+end_margin e+(edge_count q e:ℝ) = (q:ℝ)+rho+1 := by
  fin_cases e
  · change 0+rho+((q+1:ℕ):ℝ) = _
    push_cast
    ring
  · change f rho+d+((q+1:ℕ):ℝ) = _
    push_cast
    linarith only [f_rho]
  · change d+f rho+((q+1:ℕ):ℝ) = _
    push_cast
    linarith only [f_rho]
  · change rho+1+(q:ℝ) = _
    ring

private theorem margin_corner (e : Fin 4) : (end_margin e)^2+(start_margin (e+1))^2 = 1 := by
  fin_cases e
  · change rho^2+(f rho)^2 = 1
    linarith only [f_sq rho_nonneg rho_le_one]
  · change d^2+d^2 = 1
    linarith only [d_sq]
  · change (f rho)^2+rho^2 = 1
    linarith only [f_sq rho_nonneg rho_le_one]
  · change (1:ℝ)^2+0^2 = 1
    norm_num

private theorem d_nonneg : 0 ≤ d := by unfold d; positivity

private theorem d_le_one : d ≤ 1 :=
  compare_squares (by norm_num) (by rw [d_sq]; norm_num)

private theorem f_d : f d = d := by
  have hs := f_sq d_nonneg d_le_one
  exact le_antisymm
    (compare_squares d_nonneg (by linarith only [hs,d_sq]))
    (compare_squares (f_nonneg _) (by linarith only [hs,d_sq]))

private noncomputable def c₁ : ℝ := 1-d

private noncomputable def radicalOne : ℝ := Real.sqrt (2-c₁^2)

/-- Additive side-length threshold for the residue one case. -/
noncomputable def rhoOne : ℝ := (radicalOne-c₁)/2

private theorem c₁_nonneg : 0 ≤ c₁ := by unfold c₁; linarith only [d_le_one]

private theorem c₁_le_one : c₁ ≤ 1 := by unfold c₁; linarith only [d_nonneg]

private theorem radicalOne_sq : radicalOne^2 = 2-c₁^2 :=
  Real.sq_sqrt (by nlinarith only [square_mono c₁_nonneg c₁_le_one])

private theorem rhoOne_nonneg : 0 ≤ rhoOne := by
  have h := compare_squares (Real.sqrt_nonneg (2-c₁^2)) (show c₁^2 ≤ radicalOne^2 by
    linarith only [radicalOne_sq,square_mono c₁_nonneg c₁_le_one])
  change c₁ ≤ radicalOne at h
  unfold rhoOne
  linarith only [h]

private theorem rhoOne_le_one : rhoOne ≤ 1 := by
  have h : radicalOne ≤ 2 := compare_squares (by norm_num)
    (by nlinarith only [radicalOne_sq,sq_nonneg c₁])
  unfold rhoOne
  linarith only [h,c₁_nonneg]

private theorem f_rhoOne : f rhoOne = 1+rhoOne-d := by
  have hs : rhoOne^2+(rhoOne+c₁)^2 = 1 := by
    unfold rhoOne
    nlinarith only [radicalOne_sq]
  have hp : 0 ≤ rhoOne+c₁ := add_nonneg rhoOne_nonneg c₁_nonneg
  have hf : f rhoOne = rhoOne+c₁ := le_antisymm
    (compare_squares hp (by linarith only [f_sq rhoOne_nonneg rhoOne_le_one,hs]))
    (compare_squares (f_nonneg _) (by linarith only [f_sq rhoOne_nonneg rhoOne_le_one,hs]))
  unfold c₁ at hf
  linarith only [hf]

private theorem f_three_fifths : f (3/5) = 4/5 := by
  have hs : (f (3/5))^2 = (4/5:ℝ)^2 := by
    rw [f_sq (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num : (3/5:ℝ) ≤ 1)]
    norm_num
  exact le_antisymm (compare_squares (by norm_num) hs.le)
    (compare_squares (f_nonneg _) hs.ge)

private theorem rhoOne_lt_three_fifths : rhoOne < 3/5 := by
  by_contra! h
  have hf := f_antitone (by norm_num : (0:ℝ) ≤ 3/5) h
  have hd : d < 4/5 := by
    by_contra! h
    have hh := square_mono (by norm_num : (0:ℝ) ≤ 4/5) h
    rw [d_sq] at hh
    norm_num at hh
  rw [f_rhoOne,f_three_fifths] at hf
  linarith only [h,hf,hd]

private theorem three_fifths_lt_d : (3/5:ℝ) < d := by
  by_contra! h
  have hs := square_mono d_nonneg h
  rw [d_sq] at hs
  norm_num at hs

/-- The additive part of the scaled side length for n ≥ 4. -/
noncomputable def slack (r : Fin 4) : ℝ :=
  match r.val with
  | 0 => 0
  | 1 => rhoOne
  | 2 => d
  | _ => rho

private theorem slack_nonneg (r : Fin 4) : 0 ≤ slack r := by
  fin_cases r
  · exact le_rfl
  · exact rhoOne_nonneg
  · exact d_nonneg
  · exact rho_nonneg

private theorem slack_le_one (r : Fin 4) : slack r ≤ 1 := by
  fin_cases r
  · exact zero_le_one
  · exact rhoOne_le_one
  · exact d_le_one
  · exact rho_le_one

private def largeCount (q : ℕ) (r e : Fin 4) : ℕ :=
  match r.val with
  | 0 => q
  | 1 => if e.val = 0 then q+1 else q
  | 2 => if e.val = 0 ∨ e.val = 2 then q+1 else q
  | _ => edge_count q e

private noncomputable def largeStart (r e : Fin 4) : ℝ :=
  match r.val with
  | 0 => 0
  | 1 =>
      match e.val with
      | 0 => 0
      | 1 => f rhoOne
      | 2 => d
      | _ => rhoOne
  | 2 => if e.val = 0 ∨ e.val = 2 then 0 else d
  | _ => start_margin e

private noncomputable def largeEnd (r e : Fin 4) : ℝ :=
  match r.val with
  | 0 => 1
  | 1 =>
      match e.val with
      | 0 => rhoOne
      | 1 => d
      | 2 => f rhoOne
      | _ => 1
  | 2 => if e.val = 0 ∨ e.val = 2 then d else 1
  | _ => end_margin e

private theorem large_start_nonneg (r e : Fin 4) : 0 ≤ largeStart r e := by
  fin_cases r <;> fin_cases e
  all_goals first | exact le_rfl | exact f_nonneg _ | exact d_nonneg |
    exact rhoOne_nonneg | exact rho_nonneg

private theorem large_end_nonneg (r e : Fin 4) : 0 ≤ largeEnd r e := by
  fin_cases r <;> fin_cases e
  all_goals first | exact zero_le_one | exact f_nonneg _ | exact d_nonneg |
    exact rhoOne_nonneg | exact rho_nonneg

private theorem large_total (q : ℕ) (r e : Fin 4) :
    largeStart r e+largeEnd r e+(largeCount q r e:ℝ) = (q:ℝ)+slack r+1 := by
  fin_cases r
  · fin_cases e <;> change 0+1+(q:ℝ) = (q:ℝ)+0+1 <;> ring
  · fin_cases e
    · change 0+rhoOne+((q+1:ℕ):ℝ) = (q:ℝ)+rhoOne+1
      push_cast
      ring
    · change f rhoOne+d+(q:ℝ) = (q:ℝ)+rhoOne+1
      linarith only [f_rhoOne]
    · change d+f rhoOne+(q:ℝ) = (q:ℝ)+rhoOne+1
      linarith only [f_rhoOne]
    · change rhoOne+1+(q:ℝ) = (q:ℝ)+rhoOne+1
      ring
  · fin_cases e
    · change 0+d+((q+1:ℕ):ℝ) = (q:ℝ)+d+1
      push_cast
      ring
    · change d+1+(q:ℝ) = (q:ℝ)+d+1
      ring
    · change 0+d+((q+1:ℕ):ℝ) = (q:ℝ)+d+1
      push_cast
      ring
    · change d+1+(q:ℝ) = (q:ℝ)+d+1
      ring
  · exact margin_total q e

private theorem large_corner (r e : Fin 4) :
    (largeEnd r e)^2+(largeStart r (e+1))^2 = 1 := by
  fin_cases r
  · change (1:ℝ)^2+0^2 = 1
    norm_num
  · fin_cases e
    · change rhoOne^2+(f rhoOne)^2 = 1
      linarith only [f_sq rhoOne_nonneg rhoOne_le_one]
    · change d^2+d^2 = 1
      linarith only [d_sq]
    · change (f rhoOne)^2+rhoOne^2 = 1
      linarith only [f_sq rhoOne_nonneg rhoOne_le_one]
    · change (1:ℝ)^2+0^2 = 1
      norm_num
  · fin_cases e
    · change d^2+d^2 = 1
      linarith only [d_sq]
    · change (1:ℝ)^2+0^2 = 1
      norm_num
    · change d^2+d^2 = 1
      linarith only [d_sq]
    · change (1:ℝ)^2+0^2 = 1
      norm_num
  · exact margin_corner e

private theorem large_count_total (q : ℕ) (r : Fin 4) :
    largeCount q r 0+largeCount q r 1+largeCount q r 2+largeCount q r 3 = 4*q+r.val := by
  fin_cases r
  · change q+q+q+q = 4*q+0
    omega
  · change (q+1)+q+q+q = 4*q+1
    omega
  · change (q+1)+q+(q+1)+q = 4*q+2
    omega
  · change (q+1)+(q+1)+(q+1)+q = 4*q+3
    omega

private abbrev LargeIndex (q : ℕ) (r : Fin 4) := Σ e : Fin 4, Fin (largeCount q r e)

private noncomputable def largePosition (q : ℕ) (r : Fin 4) (i : LargeIndex q r) : ℝ :=
  largeStart r i.1+(i.2.val:ℝ)

private theorem large_position_lower {q : ℕ} {r : Fin 4} (i : LargeIndex q r) :
    largeStart r i.1 ≤ largePosition q r i := le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem large_position_upper {q : ℕ} {r : Fin 4} (i : LargeIndex q r) :
    largeEnd r i.1 ≤ (q:ℝ)+slack r-largePosition q r i := by
  have hs : (i.2.val:ℝ)+1 ≤ (largeCount q r i.1:ℝ) := by
    exact_mod_cast (show i.2.val+1 ≤ largeCount q r i.1 from i.2.isLt)
  have ht := large_total q r i.1
  unfold largePosition
  linarith only [hs,ht]

private theorem large_adjacent (q : ℕ) (r e : Fin 4)
    (i : Fin (largeCount q r e)) (j : Fin (largeCount q r (e+1))) :
    1 ≤ dsq (edge ((q:ℝ)+slack r) e (largePosition q r ⟨e,i⟩))
      (edge ((q:ℝ)+slack r) (e+1) (largePosition q r ⟨e+1,j⟩)) := by
  let L := (q:ℝ)+slack r
  let a := largePosition q r ⟨e+1,j⟩
  let b := L-largePosition q r ⟨e,i⟩
  have hrew : largePosition q r ⟨e,i⟩ = L-b := by dsimp [b]; ring
  change 1 ≤ dsq (edge L e (largePosition q r ⟨e,i⟩)) (edge L (e+1) a)
  rw [hrew,at_corner]
  have hb := square_mono (large_end_nonneg r e) (large_position_upper (q := q) ⟨e,i⟩)
  have ha := square_mono (large_start_nonneg r (e+1)) (large_position_lower (q := q) ⟨e+1,j⟩)
  change (largeEnd r e)^2 ≤ b^2 at hb
  change (largeStart r (e+1))^2 ≤ a^2 at ha
  linarith only [hb,ha,large_corner r e]

private theorem square_diff_of_distinct_nat {i j : ℕ} (hne : i ≠ j) :
    (1:ℝ) ≤ ((i:ℝ)-(j:ℝ))^2 := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hcast : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hsep := square_mono (by norm_num : (0:ℝ) ≤ 1)
      (show 1 ≤ (j:ℝ)-(i:ℝ) by linarith only [hcast])
    nlinarith only [hsep]
  · have hcast : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hsep := square_mono (by norm_num : (0:ℝ) ≤ 1)
      (show 1 ≤ (i:ℝ)-(j:ℝ) by linarith only [hcast])
    nlinarith only [hsep]

theorem scaledPackingAllRemainders (q : ℕ) (hq : 1 ≤ q) (r : Fin 4) :
    ∃ p : Fin (4*q+r.val) → Point, (∀ i, onBoundary ((q:ℝ)+slack r) (p i)) ∧
      ∀ i j, i ≠ j → 1 ≤ dsq (p i) (p j) := by
  let L := (q:ℝ)+slack r
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hq',slack_nonneg r]
  have hcard : Fintype.card (LargeIndex q r) = 4*q+r.val := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,Fin.sum_univ_four]
    exact large_count_total q r
  let index := (Fintype.equivFinOfCardEq hcard).symm
  let packing (i : LargeIndex q r) := edge L i.1 (largePosition q r i)
  have hboundary (i : LargeIndex q r) : onBoundary L (packing i) := by
    have hlo := (large_start_nonneg r i.1).trans (large_position_lower i)
    have hhi : largePosition q r i ≤ L := by
      have hi := large_position_upper i
      linarith only [hi,large_end_nonneg r i.1]
    exact edge_on_boundary i.1 hlo hhi
  refine ⟨packing ∘ index, fun i => hboundary (index i), ?_⟩
  have hpacking (i j : LargeIndex q r) (hne : i ≠ j) :
      1 ≤ dsq (packing i) (packing j) := by
    rcases i with ⟨e,i⟩
    rcases j with ⟨g,j⟩
    have directions : e = g ∨ g = e+1 ∨ e = g+1 ∨ g = e+2 := by
      fin_cases e <;> fin_cases g <;> decide
    rcases directions with heq | heq | heq | heq
    · subst g
      have hne' : i.val ≠ j.val := by
        intro hval
        have hEq : i = j := Fin.ext hval
        subst j
        exact hne rfl
      change 1 ≤ dsq (edge L e (largePosition q r ⟨e,i⟩)) (edge L e (largePosition q r ⟨e,j⟩))
      rw [same_edge]
      change 1 ≤ (largeStart r e+(i.val:ℝ)-(largeStart r e+(j.val:ℝ)))^2
      nlinarith only [square_diff_of_distinct_nat hne']
    · subst g
      exact large_adjacent q r e i j
    · subst e
      rw [dsq_symm]
      exact large_adjacent q r g j i
    · subst g
      have hsq : 1 ≤ L^2 := by simpa using square_mono (by norm_num : (0:ℝ) ≤ 1) hL
      exact hsq.trans (opposite_separation L _ _ e)
  intro i j hij
  exact hpacking _ _ (fun heq => hij (index.injective heq))

#print axioms SquareBoundary.scaledPackingAllRemainders

private structure BoundaryBudget (n : ℕ) (L : ℝ) where
  count : Fin 4 → ℕ
  start : Fin 4 → ℝ
  finish : Fin 4 → ℝ
  count_total : count 0+count 1+count 2+count 3 = n
  start_nonneg : ∀ j, 0 ≤ start j
  finish_nonneg : ∀ j, 0 ≤ finish j
  fits : ∀ j, start j+finish j+(count j:ℝ) ≤ L+1
  corner : ∀ j, 0 < count j → 0 < count (j+1) →
    1 ≤ (finish j)^2+(start (j+1))^2

/-- One coordinate assignment per point, including at the vertices, gives an
exact count and gives the corner inequality whenever both sides are nonempty. -/
private theorem boundary_budget {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (p : Fin n → Point) (hp : ∀ i, onBoundary L (p i))
    (hsep : ∀ i j, i ≠ j → 1 ≤ dsq (p i) (p j)) :
    Nonempty (BoundaryBudget n L) := by
  classical
  choose e t ht ht' he using fun i => edge_param (hp i)
  let fiber : Fin 4 → Finset (Fin n) := fun j => Finset.univ.filter fun i => e i = j
  let S : Fin 4 → Finset ℝ := fun j => (fiber j).image t
  let m : Fin 4 → ℕ := fun j => (S j).card
  have hdescription (j : Fin 4) (x : ℝ) : x ∈ S j ↔ ∃ i, e i = j ∧ t i = x := by
    simp [S,fiber,Finset.mem_image,Finset.mem_filter]
  have hcard (j : Fin 4) : m j = (fiber j).card := by
    apply Finset.card_image_of_injOn
    intro i hi k hk hik
    have hie : e i = j := (Finset.mem_filter.mp hi).2
    have hke : e k = j := (Finset.mem_filter.mp hk).2
    by_contra hne
    have hs := hsep i k hne
    rw [he i,he k,hie,hke,hik,same_edge] at hs
    norm_num at hs
  have hsum : m 0+m 1+m 2+m 3 = n := by
    have hs := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin 4)) e
    simpa [Fin.sum_univ_four,hcard,fiber] using hs
  have hmargins (j : Fin 4) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (0 < m j → a ∈ S j ∧ L-b ∈ S j) ∧ a+b+(m j:ℝ) ≤ L+1 := by
    by_cases hj : 0 < m j
    · obtain ⟨a,b,ha,hb,hsa,hsb,hab⟩ := edge_margins (S j) hj
        (fun x hx => by
          obtain ⟨i,_,rfl⟩ := (hdescription _ _).mp hx
          exact ⟨ht i,ht' i⟩)
        (fun x hx y hy hne => by
          obtain ⟨i,hei,rfl⟩ := (hdescription _ _).mp hx
          obtain ⟨k,hek,rfl⟩ := (hdescription _ _).mp hy
          have hs := hsep i k (fun h => hne (congrArg t h))
          simpa only [he i,he k,hei,hek,same_edge] using hs)
      exact ⟨a,b,ha,hb,fun _ => ⟨hsa,hsb⟩,hab⟩
    · have hzero : m j = 0 := by omega
      exact ⟨0,0,le_rfl,le_rfl,fun hc => False.elim (hj hc),by simp [hzero]; linarith⟩
  choose a b ha hb hmem hfit using hmargins
  refine ⟨⟨m,a,b,hsum,ha,hb,hfit,?_⟩⟩
  intro j hj hj'
  obtain ⟨i,hie,hit⟩ := (hdescription _ _).mp (hmem j hj).2
  obtain ⟨k,hke,hkt⟩ := (hdescription _ _).mp (hmem (j+1) hj').1
  have hjne : j ≠ j+1 := by fin_cases j <;> decide
  have hik : i ≠ k := by
    intro h
    subst k
    exact hjne (hie.symm.trans hke)
  simpa only [he i,he k,hie,hke,hit,hkt,at_corner] using hsep i k hik

private theorem margin_cap {n q : ℕ} {L : ℝ} (B : BoundaryBudget n L)
    (hL : L < (q:ℝ)) (j : Fin 4) : B.count j ≤ q := by
  by_contra! h
  have hcast : (q:ℝ)+1 ≤ (B.count j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
  linarith only [B.fits j,B.start_nonneg j,B.finish_nonneg j,hL,hcast]

private theorem square_corner_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 1 ≤ a^2+b^2) : 1 ≤ a+b :=
  compare_squares (add_nonneg ha hb) (by nlinarith only [hc,mul_nonneg ha hb])

private theorem zero_remainder_bound (q : ℕ) (hq : 1 ≤ q) {L : ℝ}
    (B : BoundaryBudget (4*q) L) : (q:ℝ) ≤ L := by
  by_contra! hL
  have cap := margin_cap B hL
  have h₀ := cap 0
  have h₁ := cap 1
  have h₂ := cap 2
  have h₃ := cap 3
  have hs := B.count_total
  have counts (j : Fin 4) : B.count j = q := by
    fin_cases j
    · change B.count 0 = q
      omega
    · change B.count 1 = q
      omega
    · change B.count 2 = q
      omega
    · change B.count 3 = q
      omega
  have fits (j : Fin 4) : B.start j+B.finish j < 1 := by
    have h := B.fits j
    rw [counts j] at h
    linarith only [h,hL]
  have hj (j : Fin 4) : 0 < B.count j := by rw [counts j]; omega
  have corner (j : Fin 4) : 1 ≤ B.finish j+B.start (j+1) :=
    square_corner_sum (B.finish_nonneg j) (B.start_nonneg (j+1)) (B.corner j (hj j) (hj (j+1)))
  have hc₀ : 1 ≤ B.finish 0+B.start 1 := corner 0
  have hc₁ : 1 ≤ B.finish 1+B.start 2 := corner 1
  have hc₂ : 1 ≤ B.finish 2+B.start 3 := corner 2
  have hc₃ : 1 ≤ B.finish 3+B.start 0 := corner 3
  linarith only [fits 0,fits 1,fits 2,fits 3,hc₀,hc₁,hc₂,hc₃]

private theorem first_heavy {n q : ℕ} {L : ℝ} (B : BoundaryBudget n L)
    (hn : 4*q < n) (cap : ∀ j, B.count j ≤ q+1) :
    ∃ j : Fin 4, B.count j = q+1 := by
  by_contra! h
  have hs := B.count_total
  have h₀ := cap 0
  have h₁ := cap 1
  have h₂ := cap 2
  have h₃ := cap 3
  have n₀ := h 0
  have n₁ := h 1
  have n₂ := h 2
  have n₃ := h 3
  omega

private theorem rotate_sum (m : Fin 4 → ℕ) (j : Fin 4) :
    m j+m (j+1)+m (j+2)+m (j+3) = m 0+m 1+m 2+m 3 := by
  fin_cases j
  · rfl
  · change m 1+m 2+m 3+m 0 = _
    omega
  · change m 2+m 3+m 0+m 1 = _
    omega
  · change m 3+m 0+m 1+m 2 = _
    omega

private theorem next_two (j : Fin 4) : j+1+1 = j+2 := by fin_cases j <;> decide
private theorem next_three (j : Fin 4) : j+2+1 = j+3 := by fin_cases j <;> decide
private theorem next_zero (j : Fin 4) : j+3+1 = j := by fin_cases j <;> decide

private theorem heavy_margin {n q : ℕ} {L : ℝ} (B : BoundaryBudget n L)
    {j : Fin 4} (hc : B.count j = q+1) :
    B.start j+B.finish j ≤ L-(q:ℝ) := by
  have h := B.fits j
  rw [hc,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

private theorem ordinary_margin {n q : ℕ} {L : ℝ} (B : BoundaryBudget n L)
    {j : Fin 4} (hc : B.count j = q) :
    B.start j+B.finish j ≤ 1+(L-(q:ℝ)) := by
  have h := B.fits j
  rw [hc] at h
  linarith only [h]

private theorem no_adjacent_heavy {n q : ℕ} {L : ℝ} (B : BoundaryBudget n L)
    (hL : L-(q:ℝ) < d) (j : Fin 4) (hc : B.count j = q+1) :
    B.count (j+1) ≠ q+1 := by
  intro hn
  have hs := heavy_margin B hc
  have ht := heavy_margin B hn
  have hb := B.finish_nonneg j
  have ha := B.start_nonneg (j+1)
  have hbr : B.finish j ≤ L-(q:ℝ) := by linarith only [hs,B.start_nonneg j]
  have har : B.start (j+1) ≤ L-(q:ℝ) := by linarith only [ht,B.finish_nonneg (j+1)]
  have hcorner := B.corner j (by omega) (by omega)
  have hnonneg : 0 ≤ L-(q:ℝ) := hb.trans hbr
  have hd : 0 < d+(L-(q:ℝ)) := by linarith only [hL,hnonneg]
  have hstrict := mul_pos (sub_pos.mpr hL) hd
  nlinarith only [hstrict,d_sq,hcorner,square_mono ha har,square_mono hb hbr]

private theorem f_of_bounded_corner {r x y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ r) (hy : 0 ≤ y) (hc : 1 ≤ x^2+y^2) :
    f r ≤ y := f_le_of_corner hr hr' hy (by linarith only [hc,square_mono hx hx'])

private theorem concave_endpoint_sum (G : ℝ → ℝ) {r u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ r) (hdec : G r ≤ G 0)
    (hc : ∀ t : ℝ, 0 ≤ t → t ≤ r → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      b*r = t → a*G 0+b*G r ≤ G t) : G 0+G r ≤ G u+G v := by
  have hr0 : 0 ≤ r := by linarith only [hu,hv,huv]
  rcases hr0.eq_or_lt with heq | hr
  · have hequ : u = 0 := by linarith only [hu,hv,huv,heq]
    have heqv : v = 0 := by linarith only [hu,hv,huv,heq]
    simp [hequ,heqv,← heq]
  · have huR : u ≤ r := by linarith only [huv,hv]
    have hvR : v ≤ r := by linarith only [huv,hu]
    have chord (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ r) :
        (1-t/r)*G 0+(t/r)*G r ≤ G t := by
      have hb : 0 ≤ t/r := div_nonneg ht hr.le
      have ha : 0 ≤ 1-t/r := sub_nonneg.mpr ((div_le_iff₀ hr).2 (by simpa using ht'))
      have htr : (t/r)*r = t := by field_simp
      exact hc t ht ht' (1-t/r) (t/r) ha hb (by ring) htr
    have huv' : u/r+v/r ≤ 1 := by
      rw [← add_div]
      exact (div_le_iff₀ hr).2 (by simpa using huv)
    have hh := mul_nonneg (sub_nonneg.mpr huv') (sub_nonneg.mpr hdec)
    nlinarith only [chord u hu huR,chord v hv hvR,hh]

private theorem f_endpoint_sum {r u v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ r) : 1+f r ≤ f u+f v := by
  rw [← f_zero]
  apply concave_endpoint_sum f hu hv huv (f_antitone (le_refl 0) hr)
  intro t _ _ a b ha hb hab heq
  have hc := f_concave (le_refl (0:ℝ)) zero_le_one hr hr' ha hb hab
  simpa only [mul_zero,zero_add,heq] using hc

private theorem two_remainder_bound (q : ℕ) (hq : 1 ≤ q) {L : ℝ}
    (B : BoundaryBudget (4*q+2) L) : (q:ℝ)+d ≤ L := by
  by_contra! hL
  have hrD : L-(q:ℝ) < d := by linarith only [hL]
  have hL' : L < ((q+1:ℕ):ℝ) := by push_cast; linarith only [hL,d_le_one]
  have cap := margin_cap B hL'
  obtain ⟨e,he⟩ := first_heavy B (by omega) cap
  have hs := (rotate_sum B.count e).trans B.count_total
  have ha := cap (e+1)
  have hb := cap (e+2)
  have hc := cap (e+3)
  have hna := no_adjacent_heavy B hrD e he
  have hnc : B.count (e+3) ≠ q+1 := by
    intro hh
    exact no_adjacent_heavy B hrD (e+3) hh ((next_zero e).symm ▸ he)
  have hea : B.count (e+1) = q := by omega
  have heb : B.count (e+2) = q+1 := by omega
  have hec : B.count (e+3) = q := by omega
  have h₀ := heavy_margin B he
  have h₂ := heavy_margin B heb
  have h₁ := ordinary_margin B hea
  have h₃ := ordinary_margin B hec
  let r := L-(q:ℝ)
  have hr : 0 ≤ r := by linarith only [h₀,B.start_nonneg e,B.finish_nonneg e]
  have hr' : r ≤ 1 := hrD.le.trans d_le_one
  have hc₀ := B.corner e (by omega) (by omega)
  have hc₁ := B.corner (e+1) (by omega) (by rw [next_two]; omega)
  have hc₂ := B.corner (e+2) (by omega) (by rw [next_three]; omega)
  have hc₃ := B.corner (e+3) (by omega) (by rw [next_zero]; omega)
  rw [next_two] at hc₁
  rw [next_three] at hc₂
  rw [next_zero] at hc₃
  have f₀ := f_le_of_corner (B.finish_nonneg e)
    (show B.finish e ≤ 1 by linarith only [hr',h₀,B.start_nonneg e]) (B.start_nonneg (e+1)) hc₀
  have f₁ := f_le_of_corner (B.start_nonneg (e+2))
    (show B.start (e+2) ≤ 1 by linarith only [hr',h₂,B.finish_nonneg (e+2)])
    (B.finish_nonneg (e+1)) (by linarith only [hc₁])
  have f₂ := f_le_of_corner (B.finish_nonneg (e+2))
    (show B.finish (e+2) ≤ 1 by linarith only [hr',h₂,B.start_nonneg (e+2)])
    (B.start_nonneg (e+3)) hc₂
  have f₃ := f_le_of_corner (B.start_nonneg e)
    (show B.start e ≤ 1 by linarith only [hr',h₀,B.finish_nonneg e])
    (B.finish_nonneg (e+3)) (by linarith only [hc₃])
  have hf₀ := f_endpoint_sum hr hr' (B.start_nonneg e) (B.finish_nonneg e) h₀
  have hf₂ := f_endpoint_sum hr hr' (B.start_nonneg (e+2)) (B.finish_nonneg (e+2)) h₂
  have hf : f r ≤ r := by linarith only [h₁,h₃,f₀,f₁,f₂,f₃,hf₀,hf₂]
  have hfd := f_antitone hr hrD.le
  change f d ≤ f r at hfd
  rw [f_d] at hfd
  linarith only [hf,hfd,hrD]

private theorem one_corner_argument {r u v a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hr : 0 ≤ r) (hsmall : r < rhoOne)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃)
    (h₀ : u+v ≤ r) (h₁ : a₁+b₁ ≤ 1+r) (h₂ : a₂+b₂ ≤ 1+r) (h₃ : a₃+b₃ ≤ 1+r)
    (hc₀ : 1 ≤ v^2+a₁^2) (hc₁ : 1 ≤ b₁^2+a₂^2)
    (hc₂ : 1 ≤ b₂^2+a₃^2) (hc₃ : 1 ≤ b₃^2+u^2) : False := by
  have hr' : r ≤ 1 := hsmall.le.trans rhoOne_le_one
  let z := 1+r-f r
  let G (x : ℝ) := f (1+r-f x)
  have hz : 0 ≤ z := by dsimp [z]; linarith only [hr,f_le_one r]
  have hzd : z < d := by
    have hfr := f_antitone hr hsmall.le
    rw [f_rhoOne] at hfr
    dsimp [z]
    linarith only [hfr,hsmall]
  have hz' : z ≤ 1 := hzd.le.trans d_le_one
  have huR : u ≤ r := by linarith only [hv,h₀]
  have hvR : v ≤ r := by linarith only [hu,h₀]
  have hfu : f u ≤ b₃ := f_le_of_corner hu (huR.trans hr') hb₃ (by linarith only [hc₃])
  have hfv : f v ≤ a₁ := f_le_of_corner hv (hvR.trans hr') ha₁ hc₀
  have hleft : a₃ ≤ 1+r-f u := by linarith only [h₃,hfu]
  have hright : b₁ ≤ 1+r-f v := by linarith only [h₁,hfv]
  have hinner {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ r) : 1+r-f t ≤ z :=
    sub_le_sub_left (f_antitone ht ht') (1+r)
  have hgu : G u ≤ b₂ := (f_antitone ha₃ hleft).trans
    (f_le_of_corner ha₃ (hleft.trans ((hinner hu huR).trans hz')) hb₂ (by linarith only [hc₂]))
  have hgv : G v ≤ a₂ := (f_antitone hb₁ hright).trans
    (f_le_of_corner hb₁ (hright.trans ((hinner hv hvR).trans hz')) ha₂ hc₁)
  have hG0 : G 0 = f r := by dsimp [G]; rw [f_zero]; ring_nf
  have hGr : G r = f z := rfl
  have hdec : G r ≤ G 0 := by
    rw [hG0,hGr]
    exact f_antitone hr (by dsimp [z]; linarith only [f_le_one r])
  have hchord : ∀ t : ℝ, 0 ≤ t → t ≤ r → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      b*r = t → a*G 0+b*G r ≤ G t := by
    intro t ht ht' a b ha hb hab heq
    have hs := f_concave (le_refl (0:ℝ)) zero_le_one hr hr' ha hb hab
    simp only [mul_zero,zero_add,heq] at hs
    have hmix : 1+r-f t ≤ a*r+b*z := by
      have he : a*r+b*z = 1+r-(a*f 0+b*f r) := by
        rw [f_zero]
        dsimp [z]
        calc
          _ = (a+b)*(1+r)-(a*1+b*f r) := by ring
          _ = _ := by rw [hab,one_mul]
      rw [he]
      exact sub_le_sub_left hs _
    have hx : 0 ≤ 1+r-f t := by linarith only [hr,f_le_one t]
    rw [hG0,hGr]
    exact (f_concave hr hr' hz hz' ha hb hab).trans (f_antitone hx hmix)
  have hsum := concave_endpoint_sum G hu hv h₀ hdec hchord
  rw [hG0,hGr] at hsum
  have hf : f z ≤ z := by dsimp [z] at *; linarith only [hsum,hgu,hgv,h₂]
  have hfd := f_antitone hz hzd.le
  rw [f_d] at hfd
  linarith only [hzd,hf,hfd]

private theorem one_remainder_bound (q : ℕ) (hq : 1 ≤ q) {L : ℝ}
    (B : BoundaryBudget (4*q+1) L) : (q:ℝ)+rhoOne ≤ L := by
  by_contra! hL
  let r := L-(q:ℝ)
  have hsmall : r < rhoOne := by dsimp [r]; linarith only [hL]
  have hrD : r < d := hsmall.trans (rhoOne_lt_three_fifths.trans three_fifths_lt_d)
  have hL' : L < ((q+1:ℕ):ℝ) := by push_cast; linarith only [hL,rhoOne_le_one]
  have cap := margin_cap B hL'
  obtain ⟨e,he⟩ := first_heavy B (by omega) cap
  have hs := (rotate_sum B.count e).trans B.count_total
  have ha := cap (e+1)
  have hb := cap (e+2)
  have hc := cap (e+3)
  have hna := no_adjacent_heavy B hrD e he
  have hnc : B.count (e+3) ≠ q+1 := by
    intro hh
    exact no_adjacent_heavy B hrD (e+3) hh ((next_zero e).symm ▸ he)
  have h₀ := heavy_margin B he
  have hr : 0 ≤ r := by linarith only [h₀,B.start_nonneg e,B.finish_nonneg e]
  have hr' : r ≤ 1 := hrD.le.trans d_le_one
  have hr3 : r < 3/5 := hsmall.trans rhoOne_lt_three_fifths
  have hf3 := f_antitone hr hr3.le
  rw [f_three_fifths] at hf3
  have two_heavy {j : Fin 4} (hj : B.count j = q+1)
      (hm : B.count (j+1) = q) (hk : B.count (j+2) = q+1) : False := by
    have hA := heavy_margin B hj
    have hB := ordinary_margin B hm
    have hC := heavy_margin B hk
    have hc₀ := B.corner j (by omega) (by omega)
    have hc₁ := B.corner (j+1) (by omega) (by rw [next_two]; omega)
    rw [next_two] at hc₁
    have hf₀ := f_of_bounded_corner hr hr' (B.finish_nonneg j)
      (show B.finish j ≤ r by linarith only [hA,B.start_nonneg j])
      (B.start_nonneg (j+1)) hc₀
    have hf₁ := f_of_bounded_corner hr hr' (B.start_nonneg (j+2))
      (show B.start (j+2) ≤ r by linarith only [hC,B.finish_nonneg (j+2)])
      (B.finish_nonneg (j+1)) (by linarith only [hc₁])
    linarith only [hB,hf₀,hf₁,hr3,hf3]
  by_cases heb : B.count (e+2) = q+1
  · by_cases hea : B.count (e+1) = q
    · exact two_heavy he hea heb
    · have hec : B.count (e+3) = q := by omega
      refine two_heavy heb (by rw [next_three]; exact hec) ?_
      have hrw : e+2+2 = e := by fin_cases e <;> decide
      rwa [hrw]
  · have hea : B.count (e+1) = q := by omega
    have heb' : B.count (e+2) = q := by omega
    have hec : B.count (e+3) = q := by omega
    have h₁ := ordinary_margin B hea
    have h₂ := ordinary_margin B heb'
    have h₃ := ordinary_margin B hec
    have hc₀ := B.corner e (by omega) (by omega)
    have hc₁ := B.corner (e+1) (by omega) (by rw [next_two]; omega)
    have hc₂ := B.corner (e+2) (by omega) (by rw [next_three]; omega)
    have hc₃ := B.corner (e+3) (by omega) (by rw [next_zero]; omega)
    rw [next_two] at hc₁
    rw [next_three] at hc₂
    rw [next_zero] at hc₃
    exact one_corner_argument hr hsmall (B.start_nonneg e) (B.finish_nonneg e)
      (B.start_nonneg (e+1)) (B.finish_nonneg (e+1))
      (B.start_nonneg (e+2)) (B.finish_nonneg (e+2))
      (B.start_nonneg (e+3)) (B.finish_nonneg (e+3))
      h₀ h₁ h₂ h₃ hc₀ hc₁ hc₂ hc₃

private theorem three_remainder_bound (q : ℕ) (hq : 1 ≤ q) {L : ℝ}
    (B : BoundaryBudget (4*q+3) L) : (q:ℝ)+rho ≤ L := by
  by_contra! hL
  have hL' : L < ((q+1:ℕ):ℝ) := by push_cast; linarith only [hL,rho_le_one]
  have hcap := margin_cap B hL'
  obtain ⟨e,he,he₁,he₂,he₃⟩ := count_pattern B.count B.count_total hcap
  have hordinary := ordinary_margin B he
  have hleft := heavy_margin B he₁
  have hmiddle := heavy_margin B he₂
  have hright := heavy_margin B he₃
  have c₀ := B.corner e (by omega) (by omega)
  have c₁ := B.corner (e+1) (by omega) (by rw [next_two]; omega)
  have c₂ := B.corner (e+2) (by omega) (by rw [next_three]; omega)
  have c₃ := B.corner (e+3) (by omega) (by rw [next_zero]; omega)
  rw [next_two] at c₁
  rw [next_three] at c₂
  rw [next_zero] at c₃
  have hbound := threeHeavyMargins
    (r := L-(q:ℝ)) (by linarith only [hleft,B.start_nonneg (e+1),B.finish_nonneg (e+1)])
    (by push_cast at hL'; linarith only [hL'])
    (B.start_nonneg (e+1)) (B.finish_nonneg (e+1))
    (B.start_nonneg (e+2)) (B.finish_nonneg (e+2))
    (B.start_nonneg (e+3)) (B.finish_nonneg (e+3))
    (B.start_nonneg e) (B.finish_nonneg e)
    hleft hmiddle hright hordinary c₁ c₂ c₃ c₀
  linarith only [hbound,hL]

theorem scaledUpperAllRemainders (q : ℕ) (hq : 1 ≤ q) (r : Fin 4) (L : ℝ)
    (p : Fin (4*q+r.val) → Point) (hp : ∀ i, onBoundary L (p i))
    (hsep : ∀ i j, i ≠ j → 1 ≤ dsq (p i) (p j)) : (q:ℝ)+slack r ≤ L := by
  have hi := hp ⟨0,by omega⟩
  obtain ⟨B⟩ := boundary_budget (hi.1.trans hi.2.1) p hp hsep
  fin_cases r
  · have h := zero_remainder_bound q hq B
    change (q:ℝ)+0 ≤ L
    simpa only [add_zero] using h
  · exact one_remainder_bound q hq B
  · exact two_remainder_bound q hq B
  · exact three_remainder_bound q hq B

#print axioms SquareBoundary.scaledUpperAllRemainders

/-- IsOptimal n D says that D is attained and that every configuration has
some distinct pair with distance at most D. Distances are squared in Lean. -/
def IsOptimal (n : ℕ) (D : ℝ) : Prop :=
  (∃ p : Fin n → Point, (∀ i, onBoundary 1 (p i)) ∧
    ∀ i j, i ≠ j → D^2 ≤ dsq (p i) (p j)) ∧
  (∀ p : Fin n → Point, (∀ i, onBoundary 1 (p i)) →
    ∃ i j, i ≠ j ∧ dsq (p i) (p j) ≤ D^2)

private theorem from_scaled {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L)
    (hexists : ∃ p : Fin n → Point, (∀ i, onBoundary L (p i)) ∧
      ∀ i j, i ≠ j → 1 ≤ dsq (p i) (p j))
    (hupper : ∀ K : ℝ, ∀ p : Fin n → Point, (∀ i, onBoundary K (p i)) →
      (∀ i j, i ≠ j → 1 ≤ dsq (p i) (p j)) → L ≤ K) :
    IsOptimal n (1/L) := by
  constructor
  · obtain ⟨p,hp,hsep⟩ := hexists
    let scale := 1/L
    have hs : 0 ≤ scale := by dsimp [scale]; positivity
    have hsL : scale*L = 1 := by dsimp [scale]; field_simp
    refine ⟨fun i => dilate scale (p i), ?_,?_⟩
    · intro i
      simpa only [hsL] using (dilate_boundary hs (hp i))
    · intro i j hij
      rw [dsq_dilate]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hsep i j hij) (sq_nonneg scale)
  · intro p hp
    by_contra! hsep
    let first : Fin n := ⟨0,by omega⟩
    let second : Fin n := ⟨1,by omega⟩
    have hne : first ≠ second := by
      intro h
      have hv := congrArg Fin.val h
      simp [first,second] at hv
    let values := ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => ij.1 ≠ ij.2).image
      fun ij => dsq (p ij.1) (p ij.2)
    have hvalue {i j : Fin n} (hij : i ≠ j) : dsq (p i) (p j) ∈ values :=
      Finset.mem_image.mpr ⟨(i,j),by simp [hij],rfl⟩
    have hnonempty : values.Nonempty := ⟨_,hvalue hne⟩
    let m := values.min' hnonempty
    have hm : 1 / L^2 < m := by
      obtain ⟨⟨i,j⟩,hij,hmin⟩ := Finset.mem_image.mp (values.min'_mem hnonempty)
      have hne' : i ≠ j := (Finset.mem_filter.mp hij).2
      change 1 / L^2 < values.min' hnonempty
      rw [← hmin]
      simpa only [div_pow,one_pow] using hsep i j hne'
    have hm₀ : 0 < m := lt_trans (by positivity) hm
    let scale := 1 / Real.sqrt m
    have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm₀
    have hs₂ : (Real.sqrt m)^2 = m := Real.sq_sqrt hm₀.le
    have hscale : 0 ≤ scale := by dsimp [scale]; positivity
    have hsL : scale < L := by
      have hprod : 1 < m*L^2 := (div_lt_iff₀ (sq_pos_of_pos hL)).1 hm
      have hsq : 1 < (L * Real.sqrt m)^2 := by
        rw [mul_pow,hs₂,mul_comm]
        exact hprod
      have hone : 1 < L * Real.sqrt m := by
        by_contra! hnot
        have hbound := square_mono (mul_nonneg hL.le hs.le) hnot
        nlinarith only [hbound,hsq]
      exact (div_lt_iff₀ hs).2 hone
    have hscaled (i : Fin n) : onBoundary scale (dilate scale (p i)) := by
      simpa only [mul_one] using dilate_boundary hscale (hp i)
    have hseparated (i j : Fin n) (hij : i ≠ j) :
        1 ≤ dsq (dilate scale (p i)) (dilate scale (p j)) := by
      have hmin := values.min'_le (dsq (p i) (p j)) (hvalue hij)
      rw [dsq_dilate]
      dsimp [scale]
      rw [div_pow,one_pow,hs₂,div_mul_eq_mul_div,one_mul]
      exact (le_div_iff₀ hm₀).2 (by simpa using hmin)
    exact (not_le_of_gt hsL) (hupper scale _ hscaled hseparated)

theorem optimal_all_remainders (q : ℕ) (hq : 1 ≤ q) (r : Fin 4) :
    IsOptimal (4*q+r.val) (1/((q:ℝ)+slack r)) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply from_scaled (by omega) (by linarith only [hq',slack_nonneg r])
  · exact scaledPackingAllRemainders q hq r
  · exact scaledUpperAllRemainders q hq r

private theorem square_unit_difference {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : (x-y)^2 ≤ 1 := by
  have h₁ : 0 ≤ 1+(x-y) := by linarith only [hx,hy']
  have h₂ : 0 ≤ 1-(x-y) := by linarith only [hy,hx']
  nlinarith only [mul_nonneg h₁ h₂]

private def diagonalPoints (i : Fin 2) : Point := if i.val = 0 then (0,0) else (1,1)

private theorem optimal_two : IsOptimal 2 (Real.sqrt 2) := by
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨diagonalPoints, ?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [diagonalPoints,onBoundary]
    · intro i j hij
      rw [hs]
      fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | norm_num [diagonalPoints,dsq]
  · intro p hp
    refine ⟨0,1,by decide,?_⟩
    rw [hs]
    calc
      dsq (p 0) (p 1) ≤ 1+1 := add_le_add
        (square_unit_difference (hp 0).1 (hp 0).2.1 (hp 1).1 (hp 1).2.1)
        (square_unit_difference (hp 0).2.2.1 (hp 0).2.2.2.1 (hp 1).2.2.1 (hp 1).2.2.2.1)
      _ = 2 := by norm_num

private noncomputable def triangleHeight : ℝ := 2-Real.sqrt 3

private noncomputable def threeDistance : ℝ := Real.sqrt 6-Real.sqrt 2

private theorem triangle_height_nonneg : 0 ≤ triangleHeight := by
  have hs : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  exact sub_nonneg.mpr (compare_squares (by norm_num) (by rw [hs]; norm_num))

private theorem triangle_height_le_one : triangleHeight ≤ 1 := by
  have hs : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hlo : 1 ≤ Real.sqrt 3 :=
    compare_squares (Real.sqrt_nonneg _) (by rw [hs]; norm_num)
  unfold triangleHeight
  linarith only [hlo]

private theorem threeDistance_sq : threeDistance^2 = 1+triangleHeight^2 := by
  have h₂ : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h₃ : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have h₆ : Real.sqrt 6 = Real.sqrt 2*Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  unfold triangleHeight threeDistance
  calc
    _ = (Real.sqrt 2)^2*(Real.sqrt 3-1)^2 := by rw [h₆]; ring
    _ = _ := by rw [h₂]; nlinarith only [h₃]

private theorem threeDistance_sq_other : threeDistance^2 = 2*(1-triangleHeight)^2 := by
  have h₃ : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  rw [threeDistance_sq]
  unfold triangleHeight
  nlinarith only [h₃]

private theorem no_three_large_in_strip {x y z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hzx : z ≤ x)
    (h₁ : threeDistance^2 < x^2+y^2)
    (h₂ : threeDistance^2 < (1-y)^2+z^2)
    (h₃ : threeDistance^2 < 1+(x-z)^2) : False := by
  have hdiff : triangleHeight < x-z := by
    by_contra! hn
    have hs := square_mono (sub_nonneg.mpr hzx) hn
    linarith only [threeDistance_sq,h₃,hs]
  have hyT : triangleHeight < y := by
    by_contra! hn
    have hxSq := square_mono hx hx'
    have hySq := square_mono hy hn
    nlinarith only [threeDistance_sq,h₁,hxSq,hySq]
  have hyt : 1-y ≤ 1-triangleHeight := by linarith only [hyT]
  have hzt : z ≤ 1-triangleHeight := by linarith only [hdiff,hx']
  have hySq := square_mono (sub_nonneg.mpr hy') hyt
  have hzSq := square_mono hz hzt
  nlinarith only [threeDistance_sq_other,h₂,hySq,hzSq]

private theorem no_three_large_in_edges {a b c : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h₁ : threeDistance^2 < (1-a)^2+b^2)
    (h₂ : threeDistance^2 < (1-b)^2+c^2)
    (h₃ : threeDistance^2 < 1+(1-a-c)^2) : False := by
  rcases le_total c (1-a) with h | h
  · exact no_three_large_in_strip (sub_nonneg.mpr ha') (by linarith only [ha])
      hb hb' hc h h₁ h₂ h₃
  · exact no_three_large_in_strip hc hc' (sub_nonneg.mpr hb') (by linarith only [hb])
      (sub_nonneg.mpr ha') h (by nlinarith only [h₂]) (by nlinarith only [h₁])
      (by nlinarith only [h₃])

private theorem unit_adjacent (e : Fin 4) (x y : ℝ) :
    dsq (edge 1 e x) (edge 1 (e+1) y) = (1-x)^2+y^2 := by
  calc
    _ = dsq (edge 1 e (1-(1-x))) (edge 1 (e+1) y) := by rw [sub_sub_cancel]
    _ = _ := at_corner 1 (1-x) y e

private theorem unit_opposite (e : Fin 4) (x y : ℝ) :
    dsq (edge 1 e x) (edge 1 (e+2) y) = 1+(1-x-y)^2 := by
  fin_cases e
  · change (x-(1-y))^2+(0-1)^2 = _
    ring
  · change (1-0)^2+(x-(1-y))^2 = _
    ring
  · change (1-x-y)^2+(1-0)^2 = _
    ring
  · change (0-1)^2+(1-x-y)^2 = _
    ring

private theorem three_edge_pattern (a b c : Fin 4) :
    a = b ∨ a = c ∨ b = c ∨ ∃ e : Fin 4,
      (a = e ∧ b = e+1 ∧ c = e+2) ∨ (a = e ∧ c = e+1 ∧ b = e+2) ∨
      (b = e ∧ a = e+1 ∧ c = e+2) ∨ (b = e ∧ c = e+1 ∧ a = e+2) ∨
      (c = e ∧ a = e+1 ∧ b = e+2) ∨ (c = e ∧ b = e+1 ∧ a = e+2) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private noncomputable def threePoints (i : Fin 3) : Point :=
  match i.val with
  | 0 => (0,triangleHeight)
  | 1 => (1-triangleHeight,1)
  | _ => (1,0)

private theorem optimal_three : IsOptimal 3 threeDistance := by
  constructor
  · refine ⟨threePoints, ?_,?_⟩
    · intro i
      have ht := triangle_height_nonneg
      have ht' := triangle_height_le_one
      have ht₀ : 0 ≤ 1-triangleHeight := sub_nonneg.mpr ht'
      have ht₁ : 1-triangleHeight ≤ 1 := by linarith only [ht]
      fin_cases i
      · exact ⟨le_rfl,zero_le_one,ht,ht',Or.inl rfl⟩
      · exact ⟨ht₀,ht₁,zero_le_one,le_rfl,Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨zero_le_one,le_rfl,le_rfl,zero_le_one,Or.inr (Or.inl rfl)⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | (norm_num [threePoints,dsq]; nlinarith only [threeDistance_sq,threeDistance_sq_other])
  · intro p hp
    by_contra! hsep
    choose e t ht ht' he using fun i => edge_param (hp i)
    have same (i j : Fin 3) (hij : i ≠ j) (hj : e i = e j) : False := by
      have hs := hsep i j hij
      rw [he i,he j,hj,same_edge] at hs
      have hin := square_unit_difference (ht i) (ht' i) (ht j) (ht' j)
      nlinarith only [hs,hin,threeDistance_sq,sq_nonneg triangleHeight]
    have consecutive (i j k : Fin 3) (a : Fin 4)
        (hi : e i = a) (hj : e j = a+1) (hk : e k = a+2) : False := by
      have hn₁ : a ≠ a+1 := by fin_cases a <;> decide
      have hn₂ : a+1 ≠ a+2 := by fin_cases a <;> decide
      have hn₃ : a ≠ a+2 := by fin_cases a <;> decide
      have hij : i ≠ j := fun heq => hn₁ (hi.symm.trans ((congrArg e heq).trans hj))
      have hjk : j ≠ k := fun heq => hn₂ (hj.symm.trans ((congrArg e heq).trans hk))
      have hik : i ≠ k := fun heq => hn₃ (hi.symm.trans ((congrArg e heq).trans hk))
      have h₁ := hsep i j hij
      have h₂ := hsep j k hjk
      have h₃ := hsep i k hik
      rw [he i,he j,hi,hj,unit_adjacent] at h₁
      rw [he j,he k,hj,hk,← next_two a,unit_adjacent] at h₂
      rw [he i,he k,hi,hk,unit_opposite] at h₃
      exact no_three_large_in_edges (ht i) (ht' i) (ht j) (ht' j) (ht k) (ht' k) h₁ h₂ h₃
    rcases three_edge_pattern (e 0) (e 1) (e 2) with h | h | h | ⟨a,h⟩
    · exact same 0 1 (by decide) h
    · exact same 0 2 (by decide) h
    · exact same 1 2 (by decide) h
    · rcases h with h | h | h | h | h | h
      · exact consecutive 0 1 2 a h.1 h.2.1 h.2.2
      · exact consecutive 0 2 1 a h.1 h.2.1 h.2.2
      · exact consecutive 1 0 2 a h.1 h.2.1 h.2.2
      · exact consecutive 1 2 0 a h.1 h.2.1 h.2.2
      · exact consecutive 2 0 1 a h.1 h.2.1 h.2.2
      · exact consecutive 2 1 0 a h.1 h.2.1 h.2.2

/-- The optimum distance, with explicit small cases and the quotient-remainder
formula for n ≥ 4. -/
noncomputable def optimalDistance (n : ℕ) : ℝ :=
  if n = 2 then Real.sqrt 2
  else if n = 3 then Real.sqrt 6-Real.sqrt 2
  else 1/((n/4:ℕ)+(slack ⟨n%4, Nat.mod_lt _ (by decide)⟩))

theorem optimalDistance_nonneg (n : ℕ) : 0 ≤ optimalDistance n := by
  unfold optimalDistance
  split_ifs
  · exact Real.sqrt_nonneg 2
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))
  · exact div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) (slack_nonneg _))

/-- For every n ≥ 2, the stated distance is attained on the unit square
boundary, and any placement contains two distinct indices at or below it. -/
theorem unitSquareBoundaryPacking (n : ℕ) (hn : 2 ≤ n) :
    IsOptimal n (optimalDistance n) := by
  by_cases h₂ : n = 2
  · subst n
    exact optimal_two
  by_cases h₃ : n = 3
  · subst n
    exact optimal_three
  let q := n/4
  let r : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
  have hsize : 4*q+r.val = n := by dsimp [q,r]; omega
  have hq : 1 ≤ q := by dsimp [q]; omega
  have h := optimal_all_remainders q hq r
  simpa only [hsize,optimalDistance,if_neg h₂,if_neg h₃] using h

#print axioms SquareBoundary.unitSquareBoundaryPacking

end SquareBoundary
