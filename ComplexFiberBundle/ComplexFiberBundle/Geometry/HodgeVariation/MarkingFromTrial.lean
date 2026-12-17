import ComplexFiberBundle.Geometry.HodgeVariation.TrialOpenCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.TrialAtPatch
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}

def pulledCharts {κ T : Type*} (c : T → κ → OpenPartialHomeomorph S ℂ) (φ : Coord n → T)
    (a : Coord n → DirectDiffeo o) (t : Coord n) : κ → OpenPartialHomeomorph S ℂ :=
  markedCurveCharts (motionHomeo (a t)) (c (φ t))

def SpatialHol {κ : Type*} (U : Set (Coord n))
    (c : Coord n → κ → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ i t, t ∈ U → ∀ s, s ∈ (c t i).source →
    (∀ᶠ y in 𝓝 (t,s), y.2 ∈ (c y.1 i).source) ∧
    ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,ℂ) ∞
      (fun y => c y.1 i y.2) (t,s) ∧
    DifferentiableAt ℂ (fun x => c x i s) t

def MarkedMotion (o : SurfaceOrientation S) (U : Set (Coord n)) (a : Coord n → DirectDiffeo o) :
    Prop :=
  ∀ t ∈ U, isotopyClass o (a t) = isotopyClass o (MarkedMaps.unitMark o) ∧
    ∀ s : S,
      ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,SurfaceMarking.Plane) ∞
        (fun y => (a y.1).e y.2) (t,s) ∧
      ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,SurfaceMarking.Plane) ∞
        (fun y => (a y.1).e.symm y.2) (t,s)


section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Q : Patch.{u,u} V o} {b : Q.D}
  {p : B × S → B} [∀ z, ChartedSpace ℂ (Fiber p z)] {m : ∀ z, S ≃ₜ Fiber p z}
  {t : B} {f : Fiber p t ≃ₜ Fiber Q.p b}

theorem centers_motion (E : Extension (Coord n) V o m Q.m f)
    (he : ∀ s, f (m t s) = Q.m b s) : E.motion ⟨t,E.mem⟩ = MarkedMaps.unitMark o := by
  have ht (s : S) : (E.motion ⟨t,E.mem⟩).e s = (MarkedMaps.unitMark o).e s := by
    have h : (Q.m (E.base t) ((E.motion ⟨t,E.mem⟩).e s)).val = (Q.m b s).val :=
      (congrArg Subtype.val (E.change ⟨t,E.mem⟩ s)).symm.trans
        ((E.atCenter (m t s)).trans (congrArg Subtype.val (he s)))
    rw [E.center] at h
    exact (Q.m b).injective (Subtype.ext h)
  have ext {a c : DirectDiffeo o} (e : a.e = c.e) : a = c := by
    cases a
    cases c
    cases e
    rfl
  exact ext (Equiv.ext ht)

theorem param_motion (E : Extension (Coord n) V o m Q.m f)
    (he : ∀ s, f (m t s) = Q.m b s) :
    let φ := E.base ∘ chooseParam t
    let a := E.motion ∘ chooseMotion E.U t E.mem
    φ t.val = b ∧ a t.val = MarkedMaps.unitMark o ∧
    ∃ U : Set (Coord n), IsOpen U ∧ t.val ∈ U ∧ U ⊆ (B : Set (Coord n)) ∧
      (∀ z ∈ U, chooseParam t z ∈ E.U) ∧
      (∀ z ∈ U, ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,V) 1 φ z) ∧ MarkedMotion o U a := by
  intro φ a
  let t' : E.U := ⟨t,E.mem⟩
  have ht : chooseMotion E.U t E.mem t.val = t' := by
    apply Subtype.ext
    rw [chooseMotion_val E.U t E.mem (by simp [E.mem]),choose_apply]
  have hc : chooseParam t t.val ∈ E.U := by simpa using E.mem
  have hd := (chooseMotion_smooth E.U t E.mem t.property hc).continuousAt
  have pl := locallyConstant E.motion E.smooth E.inverseSmooth t'
  rw [← ht] at pl
  have ne := hd.eventually pl
  have nc := (choose_smooth t t.property).continuousAt.eventually (E.U.isOpen.eventually_mem hc)
  obtain ⟨U,hU,ho,hu⟩ := _root_.eventually_nhds_iff.mp
    ((B.isOpen.eventually_mem t.property).and (nc.and ne))
  have ha : a t.val = MarkedMaps.unitMark o := by
    rw [show a t.val = E.motion t' from congrArg E.motion ht]
    exact centers_motion E he
  refine ⟨?_,ha,U,ho,hu,fun x hx => (hU x hx).1,
    fun x hx => (hU x hx).2.1,?_,?_⟩
  · simpa only [φ, Function.comp_apply, choose_apply] using E.center
  · intro x hx
    exact (E.analytic _ (hU x hx).2.1).comp x (choose_hol t (hU x hx).1)
  intro x hx
  refine ⟨(hU x hx).2.2.symm.trans (congrArg (isotopyClass o) ha),?_⟩
  intro s
  have hf : ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,Coord n) ∞ Prod.fst
      (x,s) := contMDiffAt_fst
  have hp : ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane)))
      ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) ∞
      (fun w : Coord n × S => (chooseMotion E.U t E.mem w.1,w.2)) (x,s) :=
    ((chooseMotion_smooth E.U t E.mem (hU x hx).1 (hU x hx).2.1).comp (x,s) hf).prodMk contMDiffAt_snd
  exact ⟨(E.smooth _).comp (x,s) hp,(E.inverseSmooth _).comp (x,s) hp⟩
end

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
