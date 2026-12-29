import Init
import PESPLibCert.Basic

/-!
# PESP Flip-Inequality Soundness (Lindner-Masing 2025 Thm. 2.12 & 3.1; Odijk 1994/1996; Nachtigall 1996/1998)

Pure constructive proof (zero `Classical.choice`, zero `sorry`) of the exact
cycle/flip inequality for arbitrary integer circulations `g` and flip masks `fl`.
-/

namespace PESPLibCert

theorem flip_core_ineq (T alpha P N q : Int)
    (hT : 0 < T) (ha1 : 0 ≤ alpha) (ha2 : alpha ≤ T)
    (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hmod : P - N = alpha + T * q) :
    alpha * (T - alpha) ≤ (T - alpha) * P + alpha * N := by
  if hq : 0 ≤ q then
    have hTq : 0 ≤ T * q := Int.mul_nonneg (by omega) hq
    have hPge : alpha ≤ P := by omega
    have h1 : (T - alpha) * alpha ≤ (T - alpha) * P :=
      Int.mul_le_mul_of_nonneg_left hPge (by omega)
    have h2 : 0 ≤ alpha * N := Int.mul_nonneg ha1 hN
    have hcomm : (T - alpha) * alpha = alpha * (T - alpha) := Int.mul_comm _ _
    omega
  else
    have hq1 : q ≤ -1 := by omega
    have hTq : T * q ≤ -T := by
      have : 0 ≤ T * (-1 - q) := Int.mul_nonneg (by omega) (by omega)
      have : T * (-1 - q) = -T - T * q := by rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      omega
    have hNge : T - alpha ≤ N := by omega
    have h1 : alpha * (T - alpha) ≤ alpha * N :=
      Int.mul_le_mul_of_nonneg_left hNge ha1
    have h2 : 0 ≤ (T - alpha) * P := Int.mul_nonneg (by omega) hP
    omega

def edgeP (g : Int) (fl : Bool) (U y : Int) : Int :=
  match fl with
  | false => if 0 ≤ g then g * y else 0
  | true  => if 0 ≤ g then 0 else (-g) * (U - y)

def edgeN (g : Int) (fl : Bool) (U y : Int) : Int :=
  match fl with
  | false => if 0 ≤ g then 0 else (-g) * y
  | true  => if 0 ≤ g then g * (U - y) else 0

def edgeCoeff (T alpha g : Int) (fl : Bool) : Int :=
  match fl with
  | false => if 0 ≤ g then (T - alpha) * g else alpha * (-g)
  | true  => if 0 ≤ g then -(alpha * g) else -((T - alpha) * (-g))

def edgeConst (T alpha g : Int) (fl : Bool) (U : Int) : Int :=
  match fl with
  | false => 0
  | true  => if 0 ≤ g then (alpha * g) * U else ((T - alpha) * (-g)) * U

theorem edgeP_nonneg (g : Int) (fl : Bool) (U y : Int)
    (hy0 : 0 ≤ y) (hyU : y ≤ U) : 0 ≤ edgeP g fl U y := by
  cases fl with
  | false =>
    unfold edgeP
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte]; exact Int.mul_nonneg hg hy0
    else
      simp only [hg, ↓reduceIte]; omega
  | true =>
    unfold edgeP
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte]; omega
    else
      simp only [hg, ↓reduceIte]; exact Int.mul_nonneg (by omega) (by omega)

theorem edgeN_nonneg (g : Int) (fl : Bool) (U y : Int)
    (hy0 : 0 ≤ y) (hyU : y ≤ U) : 0 ≤ edgeN g fl U y := by
  cases fl with
  | false =>
    unfold edgeN
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte]; omega
    else
      simp only [hg, ↓reduceIte]; exact Int.mul_nonneg (by omega) hy0
  | true =>
    unfold edgeN
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte]; exact Int.mul_nonneg hg (by omega)
    else
      simp only [hg, ↓reduceIte]; omega

theorem edge_linear_id (T alpha g : Int) (fl : Bool) (U y : Int) :
    (T - alpha) * edgeP g fl U y + alpha * edgeN g fl U y =
      edgeCoeff T alpha g fl * y + edgeConst T alpha g fl U := by
  cases fl with
  | false =>
    unfold edgeP edgeN edgeCoeff edgeConst
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte, Int.mul_zero, Int.add_zero]
      rw [Int.mul_assoc]
    else
      simp only [hg, ↓reduceIte, Int.mul_zero, Int.zero_add, Int.add_zero]
      rw [Int.mul_assoc]
  | true =>
    unfold edgeP edgeN edgeCoeff edgeConst
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte, Int.mul_zero, Int.zero_add, Int.mul_sub, Int.neg_mul, Int.mul_assoc]
      omega
    else
      simp only [hg, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.mul_sub, Int.neg_mul, Int.mul_assoc]
      omega

theorem edge_diff_id (g : Int) (fl : Bool) (l u y : Int) :
    edgeP g fl (u - l) y - edgeN g fl (u - l) y =
      g * (l + y) - g * (if fl then u else l) := by
  cases fl with
  | false =>
    unfold edgeP edgeN
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte, Bool.false_eq_true, Int.sub_zero]
      rw [Int.mul_add]; omega
    else
      simp only [hg, ↓reduceIte, Bool.false_eq_true, Int.zero_sub]
      rw [Int.neg_mul, Int.neg_neg, Int.mul_add]; omega
  | true =>
    unfold edgeP edgeN
    if hg : 0 ≤ g then
      simp only [hg, ↓reduceIte, Int.zero_sub]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]; omega
    else
      simp only [hg, ↓reduceIte, Int.sub_zero]
      rw [Int.neg_mul, Int.mul_add, Int.mul_sub, Int.mul_sub]; omega

theorem flip_ineq_sound {α : Type} (edges : List α)
    (T alpha : Int) (g l u y : α → Int) (fl : α → Bool)
    (hT : 0 < T) (ha1 : 0 ≤ alpha) (ha2 : alpha ≤ T)
    (hbox : ∀ e ∈ edges, 0 ≤ y e ∧ y e ≤ u e - l e)
    (q_per q_al : Int)
    (hcyc : sumInt (edges.map (fun e => g e * (l e + y e))) = T * q_per)
    (halp : -sumInt (edges.map (fun e => g e * (if fl e then u e else l e))) = alpha + T * q_al) :
    alpha * (T - alpha) - sumInt (edges.map (fun e => edgeConst T alpha (g e) (fl e) (u e - l e))) ≤
      sumInt (edges.map (fun e => edgeCoeff T alpha (g e) (fl e) * y e)) := by
  let P := sumInt (edges.map (fun e => edgeP (g e) (fl e) (u e - l e) (y e)))
  let N := sumInt (edges.map (fun e => edgeN (g e) (fl e) (u e - l e) (y e)))
  have hP : 0 ≤ P := sumInt_map_nonneg edges _ (fun e he =>
    edgeP_nonneg (g e) (fl e) (u e - l e) (y e) (hbox e he).1 (hbox e he).2)
  have hN : 0 ≤ N := sumInt_map_nonneg edges _ (fun e he =>
    edgeN_nonneg (g e) (fl e) (u e - l e) (y e) (hbox e he).1 (hbox e he).2)
  have hPN : P - N = alpha + T * (q_per + q_al) := by
    have hsub : P - N = sumInt (edges.map (fun e =>
        edgeP (g e) (fl e) (u e - l e) (y e) - edgeN (g e) (fl e) (u e - l e) (y e))) :=
      (sumInt_map_sub edges _ _).symm
    have heq : sumInt (edges.map (fun e =>
        edgeP (g e) (fl e) (u e - l e) (y e) - edgeN (g e) (fl e) (u e - l e) (y e))) =
        sumInt (edges.map (fun e => g e * (l e + y e) - g e * (if fl e then u e else l e))) :=
      sumInt_map_congr edges _ _ (fun e _ => edge_diff_id (g e) (fl e) (l e) (u e) (y e))
    rw [hsub, heq, sumInt_map_sub, hcyc, Int.mul_add]
    omega
  have hcore := flip_core_ineq T alpha P N (q_per + q_al) hT ha1 ha2 hP hN hPN
  have hlin : (T - alpha) * P + alpha * N =
      sumInt (edges.map (fun e => edgeCoeff T alpha (g e) (fl e) * y e)) +
      sumInt (edges.map (fun e => edgeConst T alpha (g e) (fl e) (u e - l e))) := by
    show (T - alpha) * sumInt (edges.map _) + alpha * sumInt (edges.map _) = _
    rw [← sumInt_map_const_mul, ← sumInt_map_const_mul, ← sumInt_map_add, ← sumInt_map_add]
    exact sumInt_map_congr edges _ _ (fun e _ => edge_linear_id T alpha (g e) (fl e) (u e - l e) (y e))
  omega

end PESPLibCert
