import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMetricPropagation
import ComplexFiberBundle.Geometry.KahlerFibrations.RegularFrameCocycles

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y S X : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace S] [TopologicalSpace X]
  {ι : Type*} {L : LineAtlas n Y ι} {f : X → S}
  {B T : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [ChartedSpace T X]
  {A : FrameAtlas (evalGroup (polarizedGroup L)) f}
  {m : RelativeMetric B L A} {η : Forms n Y}

local notation "Z" => Coord n

namespace Corrections

variable (D : Corrections m η)

def param (i s : S) (y : Y) := A.j i s ((D.a i s).e y)

def reader (i : S) (x : X) := (D.a i (f x)).e.symm (A.r i x)

theorem smooth_param (h : RegularFrames ℝ B T Z A) (i s : S) (hs : s ∈ D.V i) (y : Y) :
    ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,T) ∞
      (fun p : S × Y => D.param i p.1 p.2) (s,y) := by
  have hp : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,B) ∞
      (Prod.fst : S × Y → S) (s,y) := contMDiffAt_fst
  exact (h.2.1 i s (D.sub i hs) _).comp (s,y) (hp.prodMk (D.smooth i s hs y).1)

theorem smooth_reader (h : RegularFrames ℝ B T Z A) (i : S) (x : X) (hx : f x ∈ D.V i) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,Z) ∞ (D.reader i) x :=
  (D.smooth i (f x) hx (A.r i x)).2.comp x ((h.1 x).prodMk (h.2.2 i x (D.sub i hx)))

/-- In the corrected frames the transition is both polarized and an
isometry of the reference form. -/
theorem transition (i j s : S) (hs : s ∈ D.V i ∩ D.V j) :
    ∃ g : unitaryGroup L η, ∀ y, D.param i s (evalGroup _ g y) = D.param j s y := by
  have ht : s ∈ A.U i ∩ A.U j := ⟨D.sub i hs.1,D.sub j hs.2⟩
  obtain ⟨g,hg⟩ := A.ht i j s ht
  have hcomp := m.compatible i j s ht g.val g.property hg
  let k := (D.a i s)⁻¹ * g.val * D.a j s
  have hi : pull (D.a i s)⁻¹ η = m.form i s := by
    refine (congrArg (pull ((D.a i s)⁻¹)) (D.iso i s hs.1).symm).trans ?_
    rw [← pull_mul,mul_inv_cancel,pull_one]
  have hk : k ∈ unitaryGroup L η := by
    constructor
    · unfold k
      rw [pull_mul,pull_mul,hi,hcomp,D.iso j s hs.2]
    · exact (polarizedGroup L).mul_mem
        ((polarizedGroup L).mul_mem ((polarizedGroup L).inv_mem (D.lift i s hs.1)) g.property)
        (D.lift j s hs.2)
  refine ⟨⟨k,hk⟩,?_⟩
  intro y
  change A.j i s ((D.a i s).e (k.e y)) = _
  simp only [k,mul_eval,inv_eval,Homeomorph.apply_symm_apply]
  exact hg _

/-- Every point has a smooth product chart whose fiber frames pull the
given relative metric back to the fixed polarized metric. -/
def atlas (h : RegularFrames ℝ B T Z A) : FrameAtlas (evalGroup (unitaryGroup L η)) f where
  hρ := evalGroup_injective _
  hf := A.hf
  U := D.V
  hU := D.isOpen
  hcover := D.mem
  j := D.param
  r := D.reader
  hj := fun i p hp => (D.smooth_param h i p.1 hp.1 p.2).continuousAt.continuousWithinAt
  hr := fun i x hx => (D.smooth_reader h i x hx).continuousAt.continuousWithinAt
  hov := fun i s hs y => A.hov i s (D.sub i hs) _
  hl := by
    intro i s hs y
    unfold param reader
    rw [A.hov i s (D.sub i hs),A.hl i s (D.sub i hs),Homeomorph.symm_apply_apply]
  hi := by
    intro i x hx
    unfold param reader
    rw [Homeomorph.apply_symm_apply,A.hi i x (D.sub i hx)]
  ht := D.transition

theorem regular (h : RegularFrames ℝ B T Z A) :
    RegularFrames ℝ B T Z (D.atlas h) :=
  ⟨h.1,D.smooth_param h,D.smooth_reader h⟩

theorem local_frame (h : RegularFrames ℝ B T Z A) (i : S) (s : S)
    (hs : s ∈ (D.atlas h).U i) :
    ∃ j, s ∈ A.U j ∧ ∃ g : polarizedGroup L,
      (∀ y, (D.atlas h).j i s y = A.j j s (evalGroup _ g y)) ∧
        pull g.val (m.form j s) = η :=
  ⟨i,D.sub i hs,⟨D.a i s,D.lift i s hs⟩,fun _ => rfl,D.iso i s hs⟩

/-- A frame is in the reduction exactly when it is an isometry.
This describes the whole subbundle, independently of the correcting
families used to construct its local charts. -/
theorem frame_iff (h : RegularFrames ℝ B T Z A) (p : S × C(Y,X)) :
    (∃ i, p.1 ∈ (D.atlas h).U i ∧ ∃ k : unitaryGroup L η,
      ∀ y, p.2 y = (D.atlas h).j i p.1 (evalGroup _ k y)) ↔
    ∃ j, p.1 ∈ A.U j ∧ ∃ g : polarizedGroup L,
      (∀ y, p.2 y = A.j j p.1 (evalGroup _ g y)) ∧ pull g.val (m.form j p.1) = η := by
  constructor
  · rintro ⟨i,hi,k,hk⟩
    obtain ⟨j,hj,g,hg,hiso⟩ := D.local_frame h i p.1 hi
    refine ⟨j,hj,⟨g.val * k.val,(polarizedGroup L).mul_mem g.property
      (unitary_le L η k.property)⟩,fun y => (hk y).trans (hg _),?_⟩
    change pull (g.val * k.val) (m.form j p.1) = η
    rw [pull_mul,hiso]
    exact k.property.1
  · rintro ⟨j,hj,g,hg,hiso⟩
    let i := p.1
    have hi := D.mem i
    have hs : i ∈ A.U i ∩ A.U j := ⟨D.sub i hi,hj⟩
    obtain ⟨u,hu⟩ := A.ht i j i hs
    let k := (D.a i i)⁻¹ * u.val * g.val
    have hcomp := m.compatible i j i hs u.val u.property hu
    have hinv : pull (D.a i i)⁻¹ η = m.form i i := by
      refine (congrArg (pull ((D.a i i)⁻¹)) (D.iso i i hi).symm).trans ?_
      rw [← pull_mul,mul_inv_cancel,pull_one]
    have hk : k ∈ unitaryGroup L η := by
      constructor
      · unfold k
        rw [pull_mul,pull_mul,hinv,hcomp]
        exact hiso
      · exact (polarizedGroup L).mul_mem
          ((polarizedGroup L).mul_mem ((polarizedGroup L).inv_mem (D.lift i i hi)) u.property)
          g.property
    refine ⟨i,hi,⟨k,hk⟩,?_⟩
    intro y
    change p.2 y = A.j i i ((D.a i i).e (k.e y))
    simp only [k,mul_eval,inv_eval,Homeomorph.apply_symm_apply]
    exact (hg y).trans (hu _).symm

end Corrections

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
