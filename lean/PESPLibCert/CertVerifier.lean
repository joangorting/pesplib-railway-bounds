import Init
import PESPLibCert.Basic
import PESPLibCert.Circulation
import PESPLibCert.FlipSoundness

/-!
# End-to-End Executable PESP Dual-Certificate Verifier and Soundness Theorem

Defines a self-contained PESP instance, feasible periodic timetable `(pi, p)`,
exact objective `objective inst pi p = sum w_e * y_e`, an executable Boolean
certificate checker `verifyCert`, and proves end-to-end (with ZERO `sorry` and
ZERO `Classical.choice`):

  `verifyCert inst scale cuts claimedLB = true`
  `→ FeasibleTimetable inst pi p`
  `→ claimedLB ≤ objective inst pi p`
-/

namespace PESPLibCert

structure Arc where
  src : Nat
  dst : Nat
  lo  : Int
  hi  : Int
  w   : Int
  deriving Repr, DecidableEq

structure PESPInstance where
  T    : Int
  arcs : List Arc
  deriving Repr, DecidableEq

structure CertTerm where
  arcIdx : Nat
  gamma  : Int
  flip   : Bool
  deriving Repr, DecidableEq

structure CertCut where
  mult  : Int
  terms : List CertTerm
  deriving Repr, DecidableEq

def defaultArc : Arc := { src := 0, dst := 0, lo := 0, hi := 0, w := 0 }

def getArc (arcs : List Arc) (i : Nat) : Arc :=
  arcs.getD i defaultArc

/-- Periodic tension on arc `i` induced by vertex potentials `pi` and integer offsets `p`. -/
def tension (inst : PESPInstance) (pi : Nat → Int) (p : Nat → Int) (i : Nat) : Int :=
  let a := getArc inst.arcs i
  (pi a.dst - pi a.src) + inst.T * p i

/-- Weighted-slack variable `y_i = x_i - lo_i`. -/
def slack (inst : PESPInstance) (pi : Nat → Int) (p : Nat → Int) (i : Nat) : Int :=
  tension inst pi p i - (getArc inst.arcs i).lo

/-- A periodic timetable `(pi, p)` is feasible if every arc tension lies in `[lo, hi]`. -/
def FeasibleTimetable (inst : PESPInstance) (pi : Nat → Int) (p : Nat → Int) : Prop :=
  ∀ i : Nat, i < inst.arcs.length →
    0 ≤ slack inst pi p i ∧ slack inst pi p i ≤ (getArc inst.arcs i).hi - (getArc inst.arcs i).lo

/-- Objective value `sum_{i < m} w_i * y_i`. -/
def objective (inst : PESPInstance) (pi : Nat → Int) (p : Nat → Int) : Int :=
  sumInt ((List.range inst.arcs.length).map (fun i =>
    (getArc inst.arcs i).w * slack inst pi p i))

/-- Exact Euclidean modulo `(-sumBound) mod T` in `[0, T)`. -/
def cutSumBound (arcs : List Arc) (c : CertCut) : Int :=
  sumInt (c.terms.map (fun t =>
    let a := getArc arcs t.arcIdx
    t.gamma * (if t.flip then a.hi else a.lo)))

def cutAlpha (inst : PESPInstance) (c : CertCut) : Int :=
  (-cutSumBound inst.arcs c) % inst.T

def cutTermCoeff (inst : PESPInstance) (c : CertCut) (t : CertTerm) : Int :=
  edgeCoeff inst.T (cutAlpha inst c) t.gamma t.flip

def cutRhs (inst : PESPInstance) (c : CertCut) : Int :=
  let al := cutAlpha inst c
  al * (inst.T - al) - sumInt (c.terms.map (fun t =>
    let a := getArc inst.arcs t.arcIdx
    edgeConst inst.T al t.gamma t.flip (a.hi - a.lo)))

def checkCut (inst : PESPInstance) (c : CertCut) : Bool :=
  let m := inst.arcs.length
  let srcFn : CertTerm → Nat := fun t => (getArc inst.arcs t.arcIdx).src
  let dstFn : CertTerm → Nat := fun t => (getArc inst.arcs t.arcIdx).dst
  let gFn   : CertTerm → Int := fun t => t.gamma
  let vs := termVertices srcFn dstFn c.terms
  let idxOk := c.terms.all (fun t => decide (t.arcIdx < m))
  let flowOk := vs.all (fun v => decide (netFlow srcFn dstFn gFn c.terms v = 0))
  let al := cutAlpha inst c
  decide (0 ≤ c.mult) && idxOk && flowOk && decide (0 < al) && decide (al < inst.T)

def arcDualCoeff (inst : PESPInstance) (cuts : List CertCut) (i : Nat) : Int :=
  sumInt (cuts.map (fun c =>
    c.mult * sumInt (c.terms.map (fun t =>
      if t.arcIdx == i then cutTermCoeff inst c t else 0))))

def dualScaledBound (inst : PESPInstance) (scale : Int) (cuts : List CertCut) : Int :=
  let totalRhs := sumInt (cuts.map (fun c => c.mult * cutRhs inst c))
  let repair := sumInt ((List.range inst.arcs.length).map (fun i =>
    let a := getArc inst.arcs i
    let d := scale * a.w - arcDualCoeff inst cuts i
    if d < 0 then d * (a.hi - a.lo) else 0))
  totalRhs + repair

/-- Complete executable Boolean certificate verifier. -/
def verifyCert (inst : PESPInstance) (scale : Int) (cuts : List CertCut) (claimedLB : Int) : Bool :=
  decide (0 < inst.T) &&
  decide (0 < scale) &&
  cuts.all (checkCut inst) &&
  decide (claimedLB ≤ (dualScaledBound inst scale cuts + scale - 1) / scale)

/-- Soundness of a single checked cut on any feasible periodic timetable. -/
theorem checkCut_sound (inst : PESPInstance) (c : CertCut)
    (hT : 0 < inst.T) (hc : checkCut inst c = true)
    (pi : Nat → Int) (p : Nat → Int)
    (hfeas : FeasibleTimetable inst pi p) :
    cutRhs inst c ≤ sumInt (c.terms.map (fun t =>
      cutTermCoeff inst c t * slack inst pi p t.arcIdx)) := by
  unfold checkCut at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨_hmult, hidx⟩, hflow⟩, halPos⟩, halLt⟩
  let srcFn : CertTerm → Nat := fun t => (getArc inst.arcs t.arcIdx).src
  let dstFn : CertTerm → Nat := fun t => (getArc inst.arcs t.arcIdx).dst
  let gFn   : CertTerm → Int := fun t => t.gamma
  let lFn   : CertTerm → Int := fun t => (getArc inst.arcs t.arcIdx).lo
  let uFn   : CertTerm → Int := fun t => (getArc inst.arcs t.arcIdx).hi
  let yFn   : CertTerm → Int := fun t => slack inst pi p t.arcIdx
  let flFn  : CertTerm → Bool := fun t => t.flip
  let pFn   : CertTerm → Int := fun t => p t.arcIdx
  have hflowP : ∀ v ∈ termVertices srcFn dstFn c.terms, netFlow srcFn dstFn gFn c.terms v = 0 :=
    fun v hv => hflow v hv
  have hcirc := circulation_mod_T srcFn dstFn gFn c.terms inst.T pi pFn hflowP
  have hcyc : sumInt (c.terms.map (fun t => gFn t * (lFn t + yFn t))) =
      inst.T * sumInt (c.terms.map (fun t => gFn t * pFn t)) := by
    have heq : sumInt (c.terms.map (fun t => gFn t * (lFn t + yFn t))) =
        sumInt (c.terms.map (fun t => gFn t * ((pi (dstFn t) - pi (srcFn t)) + inst.T * pFn t))) := by
      apply sumInt_map_congr
      intro t _
      show t.gamma * ((getArc inst.arcs t.arcIdx).lo +
        (((pi (getArc inst.arcs t.arcIdx).dst - pi (getArc inst.arcs t.arcIdx).src) +
          inst.T * p t.arcIdx) - (getArc inst.arcs t.arcIdx).lo)) =
        t.gamma * ((pi (getArc inst.arcs t.arcIdx).dst - pi (getArc inst.arcs t.arcIdx).src) +
          inst.T * p t.arcIdx)
      congr 1; rw [Int.add_comm, Int.sub_add_cancel]
    rw [heq, hcirc]
  have hbox : ∀ t ∈ c.terms, 0 ≤ yFn t ∧ yFn t ≤ uFn t - lFn t := by
    intro t ht
    have hlt : t.arcIdx < inst.arcs.length := hidx t ht
    exact hfeas t.arcIdx hlt
  have halp : -sumInt (c.terms.map (fun t => gFn t * (if flFn t then uFn t else lFn t))) =
      cutAlpha inst c + inst.T * ((-cutSumBound inst.arcs c) / inst.T) := by
    unfold cutAlpha
    have hdiv := Int.mul_ediv_add_emod (-cutSumBound inst.arcs c) inst.T
    have hsb : cutSumBound inst.arcs c =
        sumInt (c.terms.map (fun t => gFn t * (if flFn t then uFn t else lFn t))) := rfl
    rw [← hsb, Int.add_comm]; exact hdiv.symm
  exact flip_ineq_sound c.terms inst.T (cutAlpha inst c) gFn lFn uFn yFn flFn
    hT (Int.le_of_lt halPos) (Int.le_of_lt halLt) hbox
    (sumInt (c.terms.map (fun t => gFn t * pFn t)))
    ((-cutSumBound inst.arcs c) / inst.T)
    hcyc halp

/-- End-to-End PESP Dual-Certificate Soundness Theorem. -/
theorem verifyCert_sound
    (inst : PESPInstance) (scale : Int) (cuts : List CertCut) (claimedLB : Int)
    (hver : verifyCert inst scale cuts claimedLB = true)
    (pi : Nat → Int) (p : Nat → Int)
    (hfeas : FeasibleTimetable inst pi p) :
    claimedLB ≤ objective inst pi p := by
  unfold verifyCert at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hver
  rcases hver with ⟨⟨⟨hT, hS⟩, hcuts⟩, hclaimed⟩
  -- 1. Sum weighted flip inequalities over all cuts
  have hcutSum :
      sumInt (cuts.map (fun c => c.mult * cutRhs inst c)) ≤
      sumInt (cuts.map (fun c =>
        c.mult * sumInt (c.terms.map (fun t => cutTermCoeff inst c t * slack inst pi p t.arcIdx)))) := by
    apply sumInt_map_le
    intro c hc
    have hcc : checkCut inst c = true := hcuts c hc
    have hmult : 0 ≤ c.mult := by
      unfold checkCut at hcc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
      exact hcc.1.1.1.1
    have hsingle := checkCut_sound inst c hT hcc pi p hfeas
    exact Int.mul_le_mul_of_nonneg_left hsingle hmult
  -- 2. Double-sum swap from cuts to arcs
  have hbound : ∀ c ∈ cuts, ∀ t ∈ c.terms, t.arcIdx < inst.arcs.length := by
    intro c hc t ht
    have hcc : checkCut inst c = true := hcuts c hc
    unfold checkCut at hcc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcc
    exact hcc.1.1.1.2 t ht
  have hswap := sumInt_cuts_swap cuts inst.arcs.length
    (fun c => c.mult) (fun c => c.terms) (fun t => t.arcIdx)
    (fun c t => cutTermCoeff inst c t) (slack inst pi p) hbound
  -- 3. Box-dual repair inequality over all arcs
  have hboxSum :
      sumInt ((List.range inst.arcs.length).map (fun i =>
        let a := getArc inst.arcs i
        let d := scale * a.w - arcDualCoeff inst cuts i
        if d < 0 then d * (a.hi - a.lo) else 0)) ≤
      sumInt ((List.range inst.arcs.length).map (fun i =>
        (scale * (getArc inst.arcs i).w - arcDualCoeff inst cuts i) * slack inst pi p i)) := by
    apply sumInt_map_le
    intro i hi
    have hlt : i < inst.arcs.length := List.mem_range.mp hi
    have hf := hfeas i hlt
    exact box_term_le (scale * (getArc inst.arcs i).w - arcDualCoeff inst cuts i)
      ((getArc inst.arcs i).hi - (getArc inst.arcs i).lo)
      (slack inst pi p i) hf.1 hf.2
  -- 4. Expand reduced-cost sum into scale * objective - totalCutLHS
  have hredExpand :
      sumInt ((List.range inst.arcs.length).map (fun i =>
        (scale * (getArc inst.arcs i).w - arcDualCoeff inst cuts i) * slack inst pi p i)) =
      scale * objective inst pi p -
      sumInt ((List.range inst.arcs.length).map (fun i =>
        arcDualCoeff inst cuts i * slack inst pi p i)) := by
    have hstep1 :
        sumInt ((List.range inst.arcs.length).map (fun i =>
          (scale * (getArc inst.arcs i).w - arcDualCoeff inst cuts i) * slack inst pi p i)) =
        sumInt ((List.range inst.arcs.length).map (fun i =>
          scale * ((getArc inst.arcs i).w * slack inst pi p i) -
          arcDualCoeff inst cuts i * slack inst pi p i)) := by
      apply sumInt_map_congr
      intro i _
      rw [Int.sub_mul, Int.mul_assoc]
    rw [hstep1, sumInt_map_sub, sumInt_map_const_mul]
    rfl
  -- 5. Combine bounds: dualScaledBound <= scale * objective
  have hB : dualScaledBound inst scale cuts ≤ scale * objective inst pi p := by
    unfold dualScaledBound; dsimp only at *
    have h1 : sumInt (cuts.map (fun c => c.mult * cutRhs inst c)) ≤
        sumInt ((List.range inst.arcs.length).map (fun i =>
          arcDualCoeff inst cuts i * slack inst pi p i)) := hswap ▸ hcutSum
    have h2 : sumInt ((List.range inst.arcs.length).map (fun i =>
          if scale * (getArc inst.arcs i).w - arcDualCoeff inst cuts i < 0 then
            (scale * (getArc inst.arcs i).w - arcDualCoeff inst cuts i) *
              ((getArc inst.arcs i).hi - (getArc inst.arcs i).lo)
          else 0)) ≤
        scale * objective inst pi p -
        sumInt ((List.range inst.arcs.length).map (fun i =>
          arcDualCoeff inst cuts i * slack inst pi p i)) := hredExpand ▸ hboxSum
    have hadd := Int.add_le_add h1 h2
    have hcancel : ∀ a b : Int, a + (b - a) = b := fun a b => by omega
    rw [hcancel] at hadd; exact hadd
  -- 6. Apply exact integer ceiling soundness
  have hceil := exact_dual_bound scale (objective inst pi p) (dualScaledBound inst scale cuts) hS hB
  exact Int.le_trans hclaimed hceil

end PESPLibCert
