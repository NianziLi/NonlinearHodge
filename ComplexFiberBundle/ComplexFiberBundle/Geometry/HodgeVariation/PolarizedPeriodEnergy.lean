import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedPeriodMetric

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*}
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k

variable (π : E → MarkedPeriodMatrix k) (b : E)
    (S : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
    (Y : (FamilyEnd k)ˣ)

def swap : H →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ R R).prod (-ContinuousLinearMap.fst ℝ R R)

theorem swap_sq (v : H) : swap (swap v) = -v := by
  change (-v.1,-v.2) = -v
  rfl

def block (π : E → MarkedPeriodMatrix k) (v : H) (s : E) : H :=
  let P := periodMatrixParts (π s)
  gradientBlock P.1 P.2 v.1 v.2

theorem block_at (hy : (periodMatrixParts (π b)).2 = Y.val) (v : H) :
    swap (block π v b) = J (periodMatrixParts (π b)).1 Y v := by
  unfold block gradientBlock
  dsimp only
  rw [hy,Ring.inverse_unit]
  rfl

def polarizedNear [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ᶠ s in 𝓝 b, ∃ y : Lˣ, (periodMatrixParts (π s)).2 = y.val ∧
    Compatible S (periodMatrixParts (π s)).1 y

/-- The Hodge potential in flat logarithms depends only on their
imaginary part and is thus insensitive to real lattice translations. -/
def potential (s : E) (v : C) : ℝ := S (swap (block π (im v) s)) (im v)

theorem potential_lattice (s : E) (v : C) (m n : R) :
    potential π S s (v + ((m,0),(n,0))) = potential π S s v := by
  unfold potential
  have he : im (v + ((m,0),(n,0))) = im v := by
    rw [map_add,show im ((m,0),(n,0)) = 0 from rfl,add_zero]
  rw [he]

theorem potential_eq (hy : (periodMatrixParts (π b)).2 = Y.val) (v : C) :
    potential π S b v = hodge (periodMatrixParts (π b)).1 Y S (im v) (im v) := by
  rw [potential,block_at π b Y hy]
  rfl

theorem potential_derivative (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hc : Compatible S (periodMatrixParts (π b)).1 Y) (v w : C) :
    fderiv ℝ (potential π S b) v w =
      2 * hodge (periodMatrixParts (π b)).1 Y S (im v) (im w) := by
  let g := hodge (periodMatrixParts (π b)).1 Y S
  have h := ((g.comp im).hasFDerivAt (x := v)).clm_apply (im.hasFDerivAt (x := v))
  rw [show potential π S b = (fun a => (g.comp im) a (im a)) from funext (potential_eq π b S Y hy)]
  rw [h.fderiv]
  change g (im v) (im w) + g (im w) (im v) = 2 * g (im v) (im w)
  rw [show g (im w) (im v) = g (im v) (im w) from hc.symm _ _,two_mul]

theorem dbar_potential (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hc : Compatible S (periodMatrixParts (π b)).1 Y) (v : C) (e : H) :
    antiPeriodDerivative (potential π S b) v e =
      Complex.I * (hodge (periodMatrixParts (π b)).1 Y S (im v) e : ℂ) := by
  rw [antiPeriodDerivative,potential_derivative π b S Y hy hc,
    potential_derivative π b S Y hy hc]
  rw [show im ((e.1,0),(e.2,0)) = 0 from rfl,show im ((0,e.1),(0,e.2)) = e from rfl]
  simp
  ring

/-- Half d dᶜ of the potential on a fiber in holomorphic logarithms. -/
def verticalLevi (s : E) (z u v : C) :=
  (fderiv ℝ (fun p => -(fderiv ℝ (potential π S s) p (B v))) z u -
    fderiv ℝ (fun p => -(fderiv ℝ (potential π S s) p (B u))) z v) / 2

theorem vertical_levi_eq (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hc : Compatible S (periodMatrixParts (π b)).1 Y) (z u v : C) :
    verticalLevi π S b z u v = logMetric (periodMatrixParts (π b)).1 Y S (B u) v := by
  let g := hodge (periodMatrixParts (π b)).1 Y S
  have e (w a : C) : fderiv ℝ (fun p => -(fderiv ℝ (potential π S b) p (B w))) z a =
      -(2 * g (im a) (re w)) := by
    let Lw := (g.flip (re w)).comp im
    have eq : (fun p => -(fderiv ℝ (potential π S b) p (B w))) =
        ⇑((-(2:ℝ)) • Lw) := by
      funext p
      rw [potential_derivative π b S Y hy hc,im_B,smul_apply,smul_eq_mul,neg_mul]
      rfl
    rw [eq,ContinuousLinearMap.fderiv,smul_apply,smul_eq_mul,neg_mul]
    rfl
  rw [verticalLevi,e,e,logMetric,re_B,im_B,map_neg,neg_apply]
  change _ = -g (im u) (re v) + g (re u) (im v)
  rw [show g (re u) (im v) = g (im v) (re u) from hc.symm _ _]
  ring

theorem cotangent_levi_eq (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hc : Compatible S (periodMatrixParts (π b)).1 Y) (z u v : C) :
    let X := (periodMatrixParts (π b)).1
    verticalLevi π S b z (logCoord X Y u) (logCoord X Y v) = metric X Y S (A Y u) v := by
  intro X
  rw [vertical_levi_eq π b S Y hy hc,metric,log_A]

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
