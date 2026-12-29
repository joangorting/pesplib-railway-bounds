import Init
import PESPLibCert.Basic

/-!
# Graph Circulation Theorem (Vertex Flow Conservation => Zero Potential Sum)

Proves constructively (without `Classical.choice` or `Finset`) that if an
integer weighting `g` on a list of directed edges satisfies net flow zero at
every endpoint vertex, then `sum g_e * (pi(dst e) - pi(src e)) = 0` for every
vertex potential `pi : Nat → Int`, and consequently every periodic tension
`x_e = (pi(dst e) - pi(src e)) + T * p_e` satisfies `sum g_e * x_e ≡ 0 (mod T)`.
-/

namespace PESPLibCert

def netFlow {α : Type} (src dst : α → Nat) (g : α → Int) (ts : List α) (v : Nat) : Int :=
  sumInt (ts.map (fun t =>
    (if dst t == v then g t else 0) - (if src t == v then g t else 0)))

def potSum {α : Type} (src dst : α → Nat) (g : α → Int) (ts : List α) (pi : Nat → Int) : Int :=
  sumInt (ts.map (fun t => g t * (pi (dst t) - pi (src t))))

def zeroAt (pi : Nat → Int) (v : Nat) : Nat → Int :=
  fun u => if u == v then 0 else pi u

theorem potSum_zeroAt {α : Type} (src dst : α → Nat) (g : α → Int)
    (ts : List α) (pi : Nat → Int) (v : Nat) :
    potSum src dst g ts pi =
      potSum src dst g ts (zeroAt pi v) + pi v * netFlow src dst g ts v := by
  unfold potSum netFlow
  rw [← sumInt_map_const_mul, ← sumInt_map_add]
  apply sumInt_map_congr
  intro t _
  unfold zeroAt
  cases hd : (dst t == v) <;> cases hs : (src t == v)
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.mul_zero, Int.add_zero]
  · have hse : src t = v := Nat.eq_of_beq_eq_true hs
    rw [hse]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.zero_sub, Int.mul_sub, Int.mul_neg]
    rw [Int.mul_comm (pi v) (g t), Int.sub_eq_add_neg]
  · have hde : dst t = v := Nat.eq_of_beq_eq_true hd
    rw [hde]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub, Int.sub_zero, Int.mul_sub, Int.mul_neg]
    rw [Int.mul_comm (pi v) (g t), Int.add_comm, Int.sub_eq_add_neg]
  · have hde : dst t = v := Nat.eq_of_beq_eq_true hd
    have hse : src t = v := Nat.eq_of_beq_eq_true hs
    rw [hde, hse]
    simp only [↓reduceIte, Int.sub_self, Int.mul_zero, Int.add_zero]

theorem potSum_eq_zero_of_netFlow_aux {α : Type} (src dst : α → Nat) (g : α → Int)
    (ts : List α) (vs : List Nat) (pi : Nat → Int)
    (hflow : ∀ v ∈ vs, netFlow src dst g ts v = 0)
    (hrest : ∀ t ∈ ts, (src t ∈ vs ∨ pi (src t) = 0) ∧ (dst t ∈ vs ∨ pi (dst t) = 0)) :
    potSum src dst g ts pi = 0 := by
  induction vs generalizing pi with
  | nil =>
    unfold potSum
    apply sumInt_map_zero
    intro t ht
    have ⟨hs, hd⟩ := hrest t ht
    have hs0 : pi (src t) = 0 := match hs with | Or.inr h => h
    have hd0 : pi (dst t) = 0 := match hd with | Or.inr h => h
    simp [hs0, hd0]
  | cons v vs ih =>
    have hv0 : netFlow src dst g ts v = 0 := hflow v (List.Mem.head _)
    rw [potSum_zeroAt src dst g ts pi v, hv0, Int.mul_zero, Int.add_zero]
    apply ih (zeroAt pi v)
    · intro u hu
      exact hflow u (List.Mem.tail _ hu)
    · intro t ht
      have ⟨hs, hd⟩ := hrest t ht
      constructor
      · match hs with
        | Or.inl hmem =>
          match List.mem_cons.mp hmem with
          | Or.inl heq =>
            apply Or.inr
            unfold zeroAt; rw [heq, nat_beq_self]; rfl
          | Or.inr htail =>
            exact Or.inl htail
        | Or.inr h0 =>
          apply Or.inr
          unfold zeroAt
          cases hb : (src t == v) with | true => rfl | false => exact h0
      · match hd with
        | Or.inl hmem =>
          match List.mem_cons.mp hmem with
          | Or.inl heq =>
            apply Or.inr
            unfold zeroAt; rw [heq, nat_beq_self]; rfl
          | Or.inr htail =>
            exact Or.inl htail
        | Or.inr h0 =>
          apply Or.inr
          unfold zeroAt
          cases hb : (dst t == v) with | true => rfl | false => exact h0

def termVertices {α : Type} (src dst : α → Nat) : List α → List Nat
  | [] => []
  | t :: ts => src t :: dst t :: termVertices src dst ts

theorem mem_termVertices_src {α : Type} (src dst : α → Nat) (ts : List α)
    (t : α) (ht : t ∈ ts) : src t ∈ termVertices src dst ts := by
  induction ts with
  | nil => cases ht
  | cons x xs ih =>
    cases ht with
    | head => exact List.Mem.head _
    | tail _ htail => exact List.Mem.tail _ (List.Mem.tail _ (ih htail))

theorem mem_termVertices_dst {α : Type} (src dst : α → Nat) (ts : List α)
    (t : α) (ht : t ∈ ts) : dst t ∈ termVertices src dst ts := by
  induction ts with
  | nil => cases ht
  | cons x xs ih =>
    cases ht with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ htail => exact List.Mem.tail _ (List.Mem.tail _ (ih htail))

theorem potSum_eq_zero_of_flow_conserved {α : Type} (src dst : α → Nat) (g : α → Int)
    (ts : List α) (pi : Nat → Int)
    (hflow : ∀ v ∈ termVertices src dst ts, netFlow src dst g ts v = 0) :
    potSum src dst g ts pi = 0 := by
  apply potSum_eq_zero_of_netFlow_aux src dst g ts (termVertices src dst ts) pi hflow
  intro t ht
  exact ⟨Or.inl (mem_termVertices_src src dst ts t ht),
         Or.inl (mem_termVertices_dst src dst ts t ht)⟩

theorem circulation_mod_T {α : Type} (src dst : α → Nat) (g : α → Int)
    (ts : List α) (T : Int) (pi : Nat → Int) (p : α → Int)
    (hflow : ∀ v ∈ termVertices src dst ts, netFlow src dst g ts v = 0) :
    sumInt (ts.map (fun t => g t * ((pi (dst t) - pi (src t)) + T * p t))) =
      T * sumInt (ts.map (fun t => g t * p t)) := by
  have hpot : sumInt (ts.map (fun t => g t * (pi (dst t) - pi (src t)))) = 0 :=
    potSum_eq_zero_of_flow_conserved src dst g ts pi hflow
  have h1 : sumInt (ts.map (fun t => g t * ((pi (dst t) - pi (src t)) + T * p t))) =
      sumInt (ts.map (fun t => g t * (pi (dst t) - pi (src t)) + T * (g t * p t))) := by
    apply sumInt_map_congr
    intro t _
    rw [Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm (g t) T, Int.mul_assoc]
  rw [h1, sumInt_map_add, hpot, Int.zero_add, sumInt_map_const_mul]

end PESPLibCert
