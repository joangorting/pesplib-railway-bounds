import Init
import PESPLibCert.CertVerifier

/-!
# Concrete Synthetic Non-Trivial PESP Instance Certificate Verified Inside the Lean Kernel

A concrete synthetic 4-vertex, 6-arc periodic railway instance (`T = 60`, NOT a raw
PESPlib subgraph) with both unflipped and flipped cycle cuts and a multi-edge
circulation (`|gamma| = 2`), certified end-to-end inside the Lean 4.36.0 kernel
via `decide +kernel`, together with an explicit kernel-checked non-vacuity
feasibility witness (`concrete_slice_feasible`).
-/

namespace PESPLibCert

def concreteInst : PESPInstance :=
  { T := 60
  , arcs :=
      [ { src := 0, dst := 1, lo := 17, hi := 18, w := 12498 } -- arc 0: drive (span 1)
      , { src := 1, dst := 2, lo := 1,  hi := 5,  w := 10002 } -- arc 1: dwell (span 4)
      , { src := 2, dst := 3, lo := 19, hi := 21, w := 11241 } -- arc 2: drive (span 2)
      , { src := 3, dst := 0, lo := 3,  hi := 62, w := 227   } -- arc 3: transfer (span 59)
      , { src := 3, dst := 0, lo := 15, hi := 17, w := 8500  } -- arc 4: return drive (span 2)
      , { src := 2, dst := 0, lo := 30, hi := 38, w := 4200  } -- arc 5: express return (span 8)
      ]
  }

/-- Three cuts:
    Cut 0: forward cycle 0->1->2->3->0 via arc 4 (sum l = 17+1+19+15 = 52, alpha = 8),
           with arc 1 flipped (u=5 -> sum_bound = 56, alpha = 4).
    Cut 1: forward cycle 0->1->2->0 via arc 5 (sum l = 17+1+30 = 48, alpha = 12), unflipped,
           combined with Cut 0 into a multi-arc certificate.
    Cut 2: multi-edge circulation combining 0->1->2->3->0 (via arc 4) and
           0->1->2->0 (via arc 5) with `gamma = 2` on arc 0 and arc 1
           (sum_bound = 2*17 + 2*1 + 19 + 15 + 30 = 100, alpha = 20). -/
def concreteCuts : List CertCut :=
  [ { mult := 600
    , terms :=
        [ { arcIdx := 0, gamma := 1, flip := false }
        , { arcIdx := 1, gamma := 1, flip := true  }
        , { arcIdx := 2, gamma := 1, flip := false }
        , { arcIdx := 4, gamma := 1, flip := false }
        ]
    }
  , { mult := 250
    , terms :=
        [ { arcIdx := 0, gamma := 1, flip := false }
        , { arcIdx := 1, gamma := 1, flip := false }
        , { arcIdx := 5, gamma := 1, flip := false }
        ]
    }
  , { mult := 50
    , terms :=
        [ { arcIdx := 0, gamma := 2, flip := false }
        , { arcIdx := 1, gamma := 2, flip := false }
        , { arcIdx := 2, gamma := 1, flip := false }
        , { arcIdx := 4, gamma := 1, flip := false }
        , { arcIdx := 5, gamma := 1, flip := false }
        ]
    }
  ]

def concreteScale : Int := 100
def concreteClaimedLB : Int := 3088

def witnessPi : Nat → Int
  | 0 => 0
  | 1 => 18
  | 2 => 23
  | 3 => 43
  | _ => 0

def witnessP : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0

theorem concrete_slice_feasible :
    ∃ pi p, FeasibleTimetable concreteInst pi p := by
  refine ⟨witnessPi, witnessP, ?_⟩
  intro i hi
  have hi6 : i < 6 := hi
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | _ + 6 => omega

theorem concrete_cert_checks :
    verifyCert concreteInst concreteScale concreteCuts concreteClaimedLB = true := by
  decide +kernel

theorem concrete_slice_lower_bound (pi p : Nat → Int)
    (hfeas : FeasibleTimetable concreteInst pi p) :
    concreteClaimedLB ≤ objective concreteInst pi p :=
  verifyCert_sound concreteInst concreteScale concreteCuts concreteClaimedLB
    concrete_cert_checks pi p hfeas

end PESPLibCert
