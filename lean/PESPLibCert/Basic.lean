import Init

/-!
# Basic Integer Summation and Divisibility Lemmas (Zero Classical.choice)

All proofs in this module use only `Init` and constructive decidability,
introducing no `Classical.choice` axiom (axioms strictly ⊆ `{propext, Quot.sound}`).
-/

namespace PESPLibCert

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

@[simp] theorem sumInt_nil : sumInt [] = 0 := rfl
@[simp] theorem sumInt_cons (x : Int) (xs : List Int) : sumInt (x :: xs) = x + sumInt xs := rfl

theorem sumInt_append (xs ys : List Int) :
    sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem sumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun a => f a + g a)) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    clear ih
    omega

theorem sumInt_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun a => f a - g a)) = sumInt (l.map f) - sumInt (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    clear ih
    omega

theorem sumInt_map_const_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt (l.map (fun a => c * f a)) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

theorem sumInt_map_mul_const {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt (l.map (fun a => f a * c)) = sumInt (l.map f) * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_mul]

theorem sumInt_map_zero {α : Type} (l : List α) (f : α → Int)
    (hz : ∀ a ∈ l, f a = 0) :
    sumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = 0 := hz x (List.Mem.head _)
    have hxs : sumInt (xs.map f) = 0 := ih (fun a ha => hz a (List.Mem.tail _ ha))
    simp [hx, hxs]

theorem sumInt_map_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ sumInt (l.map f) := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx : 0 ≤ f x := h x (List.Mem.head _)
    have hxs : 0 ≤ sumInt (xs.map f) := ih (fun a ha => h a (List.Mem.tail _ ha))
    exact Int.add_nonneg hx hxs

theorem sumInt_map_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ a ∈ l, f a ≤ g a) :
    sumInt (l.map f) ≤ sumInt (l.map g) := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx : f x ≤ g x := h x (List.Mem.head _)
    have hxs : sumInt (xs.map f) ≤ sumInt (xs.map g) := ih (fun a ha => h a (List.Mem.tail _ ha))
    exact Int.add_le_add hx hxs

theorem sumInt_map_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ a ∈ l, f a = g a) :
    sumInt (l.map f) = sumInt (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun a ha => h a (List.Mem.tail _ ha))
    simp [hx, hxs]

theorem nat_beq_self (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ m ih => exact ih

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

theorem sumInt_range_indicator (n k : Nat) (hk : k < n) (v : Int) :
    sumInt ((List.range n).map (fun i => if k == i then v else 0)) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    rw [List.range_succ, List.map_append, sumInt_append]
    simp only [List.map_cons, List.map_nil, sumInt_cons, sumInt_nil, Int.add_zero]
    cases hb : (k == m) with
    | true =>
      have hkm : k = m := Nat.eq_of_beq_eq_true hb
      subst hkm
      have hzero : sumInt ((List.range k).map (fun i => if k == i then v else 0)) = 0 := by
        apply sumInt_map_zero
        intro i hi
        have hlt : i < k := List.mem_range.mp hi
        have hne : (k == i) = false := nat_beq_false_of_ne (fun h => by subst h; exact Nat.lt_irrefl _ hlt)
        rw [hne]; rfl
      rw [hzero, Int.zero_add]; rfl
    | false =>
      have hne : k ≠ m := fun heq => by subst heq; rw [nat_beq_self] at hb; cases hb
      have hlt : k < m := match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with | Or.inl he => False.elim (hne he) | Or.inr h => h
      rw [ih hlt]; exact Int.add_zero v

theorem sumInt_range_swap {α : Type} (ts : List α) (n : Nat)
    (idx : α → Nat) (coeff : α → Int) (y : Nat → Int)
    (hbound : ∀ t ∈ ts, idx t < n) :
    sumInt (ts.map (fun t => coeff t * y (idx t))) =
      sumInt ((List.range n).map (fun i =>
        sumInt (ts.map (fun t => if idx t == i then coeff t else 0)) * y i)) := by
  induction ts with
  | nil =>
    simp only [List.map_nil, sumInt_nil, Int.zero_mul]
    symm
    exact sumInt_map_zero (List.range n) _ (fun _ _ => rfl)
  | cons t ts ih =>
    have ht : idx t < n := hbound t (List.Mem.head _)
    have hts : ∀ t' ∈ ts, idx t' < n := fun t' h => hbound t' (List.Mem.tail _ h)
    have hstep := ih hts
    have hsplit :
        sumInt ((List.range n).map (fun i =>
          ((if idx t == i then coeff t else 0) +
            sumInt (ts.map (fun t' => if idx t' == i then coeff t' else 0))) * y i)) =
        sumInt ((List.range n).map (fun i => (if idx t == i then coeff t * y (idx t) else 0))) +
        sumInt ((List.range n).map (fun i =>
          sumInt (ts.map (fun t' => if idx t' == i then coeff t' else 0)) * y i)) := by
      rw [← sumInt_map_add]
      apply sumInt_map_congr
      intro i _
      rw [Int.add_mul]
      cases hb : (idx t == i) with
      | true =>
        have hEq : idx t = i := Nat.eq_of_beq_eq_true hb
        subst hEq; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
    simp only [List.map_cons, sumInt_cons]
    rw [hsplit, sumInt_range_indicator n (idx t) ht (coeff t * y (idx t)), ← hstep]

theorem sumInt_cuts_swap {α β : Type} (cuts : List α) (n : Nat)
    (mult : α → Int) (terms : α → List β)
    (idx : β → Nat) (coeff : α → β → Int) (y : Nat → Int)
    (hbound : ∀ c ∈ cuts, ∀ t ∈ terms c, idx t < n) :
    sumInt (cuts.map (fun c => mult c * sumInt ((terms c).map (fun t => coeff c t * y (idx t))))) =
      sumInt ((List.range n).map (fun i =>
        sumInt (cuts.map (fun c => mult c * sumInt ((terms c).map (fun t => if idx t == i then coeff c t else 0)))) * y i)) := by
  induction cuts with
  | nil =>
    simp only [List.map_nil, sumInt_nil, Int.zero_mul]
    symm
    exact sumInt_map_zero (List.range n) _ (fun _ _ => rfl)
  | cons c cs ih =>
    have hc : ∀ t ∈ terms c, idx t < n := hbound c (List.Mem.head _)
    have hcs : ∀ c' ∈ cs, ∀ t ∈ terms c', idx t < n :=
      fun c' hc' => hbound c' (List.Mem.tail _ hc')
    have h1 := sumInt_range_swap (terms c) n idx (coeff c) y hc
    have h2 := ih hcs
    simp only [List.map_cons, sumInt_cons]
    rw [h1, h2, ← sumInt_map_const_mul, ← sumInt_map_add]
    apply sumInt_map_congr
    intro i _
    rw [Int.add_mul, Int.mul_assoc]

theorem box_term_le (d U y : Int) (hy0 : 0 ≤ y) (hyU : y ≤ U) :
    (if d < 0 then d * U else 0) ≤ d * y := by
  if hd : d < 0 then
    simp only [hd, ↓reduceIte]
    have hdiff : 0 ≤ (-d) * (U - y) := Int.mul_nonneg (by omega) (by omega)
    have hmul : (-d) * (U - y) = -(d * U - d * y) := by
      rw [Int.neg_mul, Int.mul_sub]
    omega
  else
    simp only [hd, ↓reduceIte]
    exact Int.mul_nonneg (by omega) hy0

theorem exact_dual_bound (S obj B : Int) (hS : 0 < S) (hB : B ≤ S * obj) :
    (B + S - 1) / S ≤ obj := by
  have h1 : B + S - 1 ≤ S * obj + (S - 1) := by omega
  have h2 : (B + S - 1) / S ≤ (S * obj + (S - 1)) / S :=
    Int.ediv_le_ediv hS h1
  have h3 : (S * obj + (S - 1)) / S = obj := by
    rw [Int.mul_comm, Int.mul_add_ediv_right _ _ (by omega)]
    have h4 : (S - 1) / S = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega
  omega

end PESPLibCert
