import Toromi.ProducedMode

namespace Toromi.CubicData
open Sparse

/-- Coefficient of t^j, in physical time, of the reference based at the original datum. -/
def C0 := ThreeShear.input 2
def C1 := ThreeShear.first 1 C0
def C2 := scale (1/2) (ThreeShear.second 1 C0 C1)
def driver2 := merge (laplacian 1 C2) (merge (B C0 C2) (merge (B C1 C1) (B C2 C0)))
def C3 := scale (1/3) driver2

def jet : ℕ → Poly
  | 0 => C0 | 1 => C1 | 2 => C2 | 3 => C3 | _ => []

def reference (t : ℚ) :=
  merge C0 (merge (scale t C1) (merge (scale (t^2) C2) (scale (t^3) C3)))

def ordered (i j : ℕ) := B (jet i) (jet j)

/-- Full projected nonlinear field at each time degree, with both input orders. -/
def layer : ℕ → Poly
  | 0 => ordered 0 0
  | 1 => merge (ordered 0 1) (ordered 1 0)
  | 2 => merge (ordered 0 2) (merge (ordered 1 1) (ordered 2 0))
  | 3 => merge (ordered 0 3) (merge (ordered 1 2) (merge (ordered 2 1) (ordered 3 0)))
  | 4 => merge (ordered 1 3) (merge (ordered 2 2) (ordered 3 1))
  | 5 => merge (ordered 2 3) (ordered 3 2)
  | 6 => ordered 3 3
  | _ => []

/-- The actual coefficients of V′−ΔV−B(V,V), including the three cancellations. -/
def residual : ℕ → Poly
  | 0 => merge C1 (scale (-1) (merge (laplacian 1 C0) (layer 0)))
  | 1 => merge (scale 2 C2) (scale (-1) (merge (laplacian 1 C1) (layer 1)))
  | 2 => merge (scale 3 C3) (scale (-1) (merge (laplacian 1 C2) (layer 2)))
  | 3 => scale (-1) (merge (laplacian 1 C3) (layer 3))
  | 4 => scale (-1) (layer 4)
  | 5 => scale (-1) (layer 5)
  | 6 => scale (-1) (layer 6)
  | _ => []

def key : Wave := ⟨2,2,2⟩
def competing : Wave := ⟨2,1,2⟩
def read (v : Vec) : ℚ := v.y.re-v.z.re
def readB (a b : Poly) := read (leray key (coeff (convolution advect a b) key))

theorem readB_spec (a b : Poly) : readB a b = read (coeff (B a b) key) :=
  congrArg read (Sparse.at_B a b key).symm

def expected : ℕ → ℕ → ℚ
  | 0,3 => 4/27
  | 1,2 => 1/16 | 1,3 => -289/432
  | 2,1 => -1/16 | 2,2 => 3/16 | 2,3 => 653/1728
  | 3,0 => 11/216 | 3,1 => 35/108 | 3,2 => -4301/3456 | 3,3 => 7/4
  | _,_ => 0

def pair (label k : Wave) := decide (k=label ∨ k=label.neg)
def keepPair (label : Wave) := galerkin (pair label)
def omitPair (label : Wave) := galerkin (fun k => !(pair label k))

/-- Marked left inputs meet every right input. Each remaining left input meets the
marked right inputs. An ordered pair with both indices marked is counted once. -/
def tagged (label : Wave) (a b : Poly) :=
  readB (keepPair label a) b + readB (omitPair label a) (keepPair label b)

def cubicSum (f : Poly → Poly → ℚ) := f C0 C3 + f C1 C2 + f C2 C1 + f C3 C0
def ellReading := cubicSum (tagged ProducedMode.outputKey)
def competitorReading := cubicSum (fun a b => tagged competing
  (omitPair ProducedMode.outputKey a) (omitPair ProducedMode.outputKey b))
def remainingReading := cubicSum (fun a b => readB
  (omitPair competing (omitPair ProducedMode.outputKey a))
  (omitPair competing (omitPair ProducedMode.outputKey b)))

def horizon := ProducedMode.tau + ProducedMode.tau^3
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem c3_legal : isReal C3 = true ∧ isSolenoidal C3 = true ∧ meanZero C3 = true := by decide +kernel

theorem support_counts : [C0,C1,C2,C3].map List.length = [6,18,38,74] := by decide +kernel

theorem gradient_rows : ProducedMode.majorant 1 C0 = 4 ∧ ProducedMode.majorant 1 C1 = 21 ∧
    ProducedMode.majorant 1 C2 = 163/2 ∧ ProducedMode.majorant 1 C3 = 4697/18 := by decide +kernel

theorem mass_rows : ProducedMode.majorant 0 C1 = 10 ∧ ProducedMode.majorant 0 C2 = 29 ∧
    ProducedMode.majorant 0 C3 = 4171/54 := by decide +kernel

theorem residual_zero : residual 0 = [] ∧ residual 1 = [] ∧ residual 2 = [] := by decide +kernel

theorem rate_rows (i j : Fin 4) : read (coeff (ordered i.val j.val) key) = expected i.val j.val := by
  unfold ordered
  rw [←readB_spec]
  revert i j
  decide +kernel

/-- Cubic attribution is a disjoint partition by the signed modes in the ordered inputs. -/
theorem cubic_routes : ellReading = 31/216 ∧ competitorReading = 1/18 ∧ remainingReading = 0 ∧
    cubicSum readB = ellReading+competitorReading+remainingReading := by decide +kernel

theorem horizon_budget : Collision.hsq 0 C0 = 3/2 ∧ (3/2 : ℚ) ≤ (123/100)^2 ∧
    123/100 + 10*horizon + 29*horizon^2 + 78*horizon^3 ≤ 5/4 ∧
    4 + 21*horizon + (163/2)*horizon^2 + 261*horizon^3 ≤ 5 ∧
    781 + 631*horizon + 1064*horizon^2 + 1306*horizon^3 ≤ 782 := by decide +kernel

theorem empty_receiver : coeff C0 key = Vec.zero ∧ coeff C1 key = Vec.zero ∧
    coeff C2 key = Vec.zero ∧ coeff C3 key = Vec.zero := by decide +kernel

def axis : Wave := ⟨1,0,0⟩
theorem axis_rows : (coeff C0 axis).y.re = 1/2 ∧ (coeff C1 axis).y.re = -1/2 ∧
    (coeff C2 axis).y.re = 1/8 ∧ (coeff C3 axis).y.re = 17/24 := by decide +kernel

theorem read_merge (a b : Poly) : read (coeff (merge a b) key) =
    read (coeff a key) + read (coeff b key) := by
  rw [at_merge]
  simp only [read,Vec.plus,Gaussian.plus]
  ring

private theorem sum_read {a b : Poly} {x y : ℚ} (h : read (coeff a key) = x)
    (g : read (coeff b key) = y) : read (coeff (merge a b) key) = x+y := by
  rw [read_merge,h,g]

def expectedDegree : ℕ → ℚ
  | 3 => 43/216 | 4 => -17/108 | 5 => -2995/3456 | 6 => 7/4 | _ => 0

private theorem rate_nat : ∀ n : ℕ, n < 7 → read (coeff (layer n) key) = expectedDegree n
  | 0, _ => rate_rows 0 0
  | 1, _ => (sum_read (rate_rows 0 1) (rate_rows 1 0)).trans (by decide +kernel)
  | 2, _ => (sum_read (rate_rows 0 2) (sum_read (rate_rows 1 1) (rate_rows 2 0))).trans (by decide +kernel)
  | 3, _ => (sum_read (rate_rows 0 3) (sum_read (rate_rows 1 2)
      (sum_read (rate_rows 2 1) (rate_rows 3 0)))).trans (by decide +kernel)
  | 4, _ => (sum_read (rate_rows 1 3) (sum_read (rate_rows 2 2) (rate_rows 3 1))).trans (by decide +kernel)
  | 5, _ => (sum_read (rate_rows 2 3) (rate_rows 3 2)).trans (by decide +kernel)
  | 6, _ => rate_rows 3 3
  | _+7, h => by omega

theorem rate_layers (n : Fin 7) : read (coeff (layer n.val) key) = expectedDegree n.val :=
  rate_nat n.val n.isLt

def rateCoefficients := ([0,1,2,3,4,5,6] : List ℕ).map (fun n => read (coeff (layer n) key))
theorem rate_coefficients : rateCoefficients = [0,0,0,43/216,-17/108,-2995/3456,7/4] := by
  exact List.cons_eq_cons.mpr ⟨rate_layers 0, List.cons_eq_cons.mpr ⟨rate_layers 1,
    List.cons_eq_cons.mpr ⟨rate_layers 2,List.cons_eq_cons.mpr ⟨rate_layers 3,
    List.cons_eq_cons.mpr ⟨rate_layers 4,List.cons_eq_cons.mpr ⟨rate_layers 5,
    List.cons_eq_cons.mpr ⟨rate_layers 6,rfl⟩⟩⟩⟩⟩⟩⟩

def ratePolynomial (t : ℚ) := rateCoefficients.foldr (fun x rest => x+t*rest) 0

theorem rate_polynomial (t : ℚ) : ratePolynomial t =
    (43/216)*t^3-(17/108)*t^4-(2995/3456)*t^5+(7/4)*t^6 := by
  rw [ratePolynomial,rate_coefficients]
  simp only [List.foldr_cons,List.foldr_nil]
  ring

end Toromi.CubicData
