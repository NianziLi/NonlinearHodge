import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernCircleAtlas

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {ι : Type*}


variable {H : LineAtlas n Y ι} {om : Forms n Y} {f : ι → Y → ℝ}
  {k : Bihol n Y} {L : ι → ι → Y → ℂ}

/-- Active frames over y and the line obtained by gluing their complex
coordinates. Every trivialization below is a genuine linear equivalence. -/
abbrev FrameAt (H : LineAtlas n Y ι) (y : Y) := { i : ι // y ∈ H.U i }

def fiber (H : LineAtlas n Y ι) (y : Y) : Submodule ℂ (FrameAt H y → ℂ) where
  carrier := { z | ∀ i j : FrameAt H y, z j = H.τ i j y * z i }
  zero_mem' := fun i j => by simp
  add_mem' := by
    intro z w hz hw i j
    simp only [Pi.add_apply,hz i j,hw i j,mul_add]
  smul_mem' := by
    intro a z hz i j
    simp only [Pi.smul_apply,smul_eq_mul,hz i j,mul_left_comm a]

variable {y : Y}

theorem tau_self (i : FrameAt H y) : H.τ i i y = 1 := by
  have he := H.cocycle i i i y i.2 i.2 i.2
  exact mul_left_cancel₀ (H.nonzero i i y i.2 i.2) (he.trans (mul_one _).symm)

def fiberChart (i : FrameAt H y) : fiber H y ≃ₗ[ℂ] ℂ where
  toFun z := z.val i
  invFun a := ⟨fun j => H.τ i j y * a,fun j l => by
    rw [← mul_assoc,H.cocycle i j l y i.2 j.2 l.2]⟩
  left_inv z := Subtype.ext (funext fun j => (z.property i j).symm)
  right_inv a := by simp [tau_self]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fiberChart_change (i j : FrameAt H y) (z : fiber H y) :
    fiberChart j z = H.τ i j y * fiberChart i z := z.property i j

def chosenFrame (H : LineAtlas n Y ι) (y : Y) : FrameAt H y :=
  ⟨Classical.choose (H.cover y),Classical.choose_spec (H.cover y)⟩

def normSq (H : LineAtlas n Y ι) (f : ι → Y → ℝ) (y : Y) (z : fiber H y) : ℝ :=
  lengthSq (f (chosenFrame H y) y) (fiberChart (chosenFrame H y) z)

theorem normSq_chart (hf : Metric H f) (i : FrameAt H y) (z : fiber H y) :
    normSq H f y z = lengthSq (f i y) (fiberChart i z) := by
  let j := chosenFrame H y
  change lengthSq (f j y) (fiberChart j z) = _
  rw [fiberChart_change i j,metric_change hf i j y i.2 j.2]

abbrev unitCircle (H : LineAtlas n Y ι) (f : ι → Y → ℝ) (y : Y) :=
  {z : fiber H y // normSq H f y z = 1}

/-- All the unit vectors over y, with their period-one angular coordinates
in frame i. -/
def inCircle (hf : Metric H f) (i : FrameAt H y) (t : ℝ) : unitCircle H f y :=
  ⟨(fiberChart i).symm (angleVector (f i y) t), by
    rw [normSq_chart hf i,LinearEquiv.apply_symm_apply,lengthSq_angle]⟩

theorem circle_cover (hf : Metric H f) (i : FrameAt H y) :
    Function.Surjective (inCircle hf i) := by
  intro z
  obtain ⟨t,ht⟩ := unit_coordinates ((normSq_chart hf i z.val).symm.trans z.property)
  refine ⟨t,Subtype.ext ?_⟩
  exact (LinearEquiv.symm_apply_eq _).mpr ht.symm

theorem circle_period (hf : Metric H f) (i : FrameAt H y) (t s : ℝ) :
    inCircle hf i t = inCircle hf i s ↔ ∃ m : ℤ, t = s + m := by
  rw [← angleVector_eq_iff (f i y) t s]
  exact (Subtype.ext_iff.trans (fiberChart i).symm.injective.eq_iff)

def liftAt (hL : HolLift H k L) (y : Y) : fiber H y ≃ₗ[ℂ] fiber H (k.e y) :=
  let i := chosenFrame H y
  let j := chosenFrame H (k.e y)
  ((fiberChart i).trans (LinearEquiv.smulOfNeZero ℂ ℂ (L i j y) (hL.1 i j y i.2 j.2))).trans
    (fiberChart j).symm

theorem liftAt_coord (hL : HolLift H k L) (i : FrameAt H y) (j : FrameAt H (k.e y))
    (z : fiber H y) :
    fiberChart j (liftAt hL y z) = L i j y * fiberChart i z := by
  let p := chosenFrame H y
  let q := chosenFrame H (k.e y)
  have h : fiberChart q (liftAt hL y z) = L p q y * fiberChart p z :=
    (fiberChart q).apply_symm_apply _
  rw [fiberChart_change q j,h,fiberChart_change p i,← mul_assoc,← mul_assoc,
    hL.2.2 p q i j y p.2 q.2 i.2 j.2]

variable [BorelSpace Y]

theorem liftAt_isometry (hf : Metric H f) (hL : UnitaryLift H f k L) (z : fiber H y) :
    normSq H f (k.e y) (liftAt hL.1 y z) = normSq H f y z := by
  let i := chosenFrame H y
  let j := chosenFrame H (k.e y)
  rw [normSq_chart hf j,normSq_chart hf i,liftAt_coord hL.1 i j]
  exact hL.2.1 i j y i.2 j.2 _

abbrev CircleBundle (H : LineAtlas n Y ι) (f : ι → Y → ℝ) :=
  Σ y, unitCircle H f y

def liftCircle (hf : Metric H f) (hL : UnitaryLift H f k L) :
    CircleBundle H f ≃ CircleBundle H f :=
  Equiv.sigmaCongr k.e.toEquiv (fun y =>
    Equiv.subtypeEquiv (liftAt hL.1 y).toEquiv fun z =>
      by
        change normSq H f y z = 1 ↔ normSq H f (k.e y) (liftAt hL.1 y z) = 1
        rw [liftAt_isometry hf hL])

theorem liftCircle_base (hf : Metric H f) (hL : UnitaryLift H f k L)
    (p : CircleBundle H f) : (liftCircle hf hL p).1 = k.e p.1 := rfl

/-- The action on the glued unit circle has the same local phase shift
as the holomorphic multiplier. This shift preserves the connection form. -/
theorem circle_in_angles (hf : Metric H f) (hL : UnitaryLift H f k L)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (i : FrameAt H (c.param x))
    (j : FrameAt H (k.e (c.param x))) :
    ∃ b : Coord n → ℝ, ContDiffAt ℝ ∞ b x ∧
      (∀ t, liftCircle hf hL ⟨c.param x,inCircle hf i t⟩ =
        ⟨k.e (c.param x),inCircle hf j (t + b x)⟩) ∧
      ∀ v s, connection (f j ∘ (move k c).param) x v (s + fderiv ℝ b x v) =
        connection (f i ∘ c.param) x v s := by
  obtain ⟨b,hb,hp,he⟩ := hL.2.2 i j c x hx i.2 j.2
  refine ⟨b,hb,fun t => ?_,he⟩
  change Sigma.mk (β := unitCircle H f) (k.e (c.param x))
    ⟨liftAt hL.1 _ (inCircle hf i t).val,_⟩ = _
  apply congrArg (Sigma.mk (β := unitCircle H f) (k.e (c.param x)))
  apply Subtype.ext
  apply (fiberChart j).injective
  change fiberChart j (liftAt hL.1 _ ((fiberChart i).symm _)) =
    fiberChart j ((fiberChart j).symm _)
  rw [liftAt_coord hL.1 i j,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hp.self_of_nhds t
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
