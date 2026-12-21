import NonlinearBKNMorphism.Geometry.Correspondence.MatrixGauge
import NonlinearBKNMorphism.Geometry.Correspondence.FanoMonodromy

/-!
# Invariant functions on the harmonic suspension

An invariant scalar on the model fiber reads as the same scalar in
every compact frame. Hence it descends smoothly and is constant both
horizontally and along the real generators of the Higgs fields.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter FiberFrame
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction cosetAction

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K} {m : MatrixMetric L}

local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "P" => monodromyBundle L
local notation "R" => 𝓘(ℝ,V)
local notation "T" => 𝓘(ℝ,A)

variable (w : L.Y.carrier → ℝ)
    (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    (hi : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)

include hw hi in
theorem invariant_derivative (y : Y) (a : m.algebra) :
    D V ℝ w y (fundamental m.group m.algebra V y a) = 0 := by
  let f := fun k : m.group => k⁻¹ • y
  have he : w ∘ f = fun _ => w y := funext fun k => hi k⁻¹ y
  have h0 : f 1 = y := by simp [f]
  have hf : MDifferentiableAt 𝓘(ℝ,m.algebra) R f 1 :=
    (smooth_inverse_orbit (K := m.group) (L := m.algebra) (E := V) y 1).mdifferentiableAt (by simp)
  have hd := mfderiv_comp (1 : m.group) ((hw (f 1)).mdifferentiableAt (by simp)) hf
  rw [he,mfderiv_const,h0] at hd
  exact DFunLike.congr_fun hd.symm a

namespace SmoothReduction

variable [Nonempty L.Y.carrier] (r : m.SmoothReduction)

/-- The value in a compact frame over the projection of the given point. -/
def descend (x : X) : ℝ := w (FrameAt.read (chosen L m.form r.orbit) x)

include hi

theorem descend_eval {s : K.S.carrier} (e : FrameAt L m.form r.orbit s) (y : Y) :
    r.descend w (e.eval y) = w y := by
  obtain ⟨k,hk⟩ := (chosen L m.form r.orbit s).transition e r.equivariant
  unfold descend
  rw [hk,FrameAt.read_eval]
  exact hi k y

theorem descend_read (e : ∀ t, FrameAt L m.form r.orbit t) :
    r.descend w = w ∘ FrameAt.read e := by
  funext x
  have h := r.descend_eval w hi (e ((P).f x)) (FrameAt.read e x)
  rw [FrameAt.eval_read] at h
  exact h

theorem descend_fiber (i : Chart r.data.associated) {x : X} (hx : x ∈ i.c.source) :
    r.descend w x = w (i.fiber x) := by
  obtain ⟨p,y,rfl⟩ := (atlas K).onto L x
  obtain ⟨g,hg,he,_⟩ := r.data.derivative i p y hx
  let e : FrameAt L m.form r.orbit (endpoint p) := ⟨p,rfl,g,hg⟩
  have hf : e.eval (g⁻¹ • y) = (atlas K).point L p y := by
    change (atlas K).point L p (g • g⁻¹ • y) = _
    rw [smul_inv_smul]
  rw [he,← hf]
  exact r.descend_eval w hi e _

include hw

theorem descend_smooth : ContMDiff T 𝓘(ℝ,ℝ) ∞ (r.descend w) := by
  intro x
  obtain ⟨s,hs⟩ : ∃ s : S, (P).f x = s := ⟨_,rfl⟩
  obtain ⟨e,_,_,he,_,_,_⟩ := r.cartan s 0 s (mem_chart_source _ _)
  obtain ⟨y,hy⟩ := (e s).equiv.surjective ⟨x,hs⟩
  have hxy : (e s).eval y = x := congrArg Subtype.val hy
  rw [r.descend_read w hi e,← hxy]
  exact (hw _).comp _ (he.inverse.self_of_nhds y)

theorem descend_generator (hr : r.Harmonic) (x : X) (a : B) :
    D A ℝ (r.descend w) x (realVertical P x
      (intrinsic (r.splitting hr).θ (r.splitting hr).θbar x a)).val = 0 := by
  obtain ⟨s,hs⟩ : ∃ s : S, (P).f x = s := ⟨_,rfl⟩
  let e := chosen L m.form r.orbit s
  let W := realField (r.splitting hr).θ (r.splitting hr).θbar a
  have hm : FiberComoment.along (P).f W s ∈ r.data.moment.space s :=
    r.cartan.rotated.generators s a
  obtain ⟨b,hb⟩ := (r.data.along_iff m.kahler e W).mp hm
  obtain ⟨y,hy⟩ := e.equiv.surjective ⟨x,hs⟩
  have hxy : e.eval y = x := congrArg Subtype.val hy
  change D A ℝ (r.descend w) x (W x) = 0
  rw [← hxy,hb,e.deriv_val]
  have hd := mfderiv_comp y (f := e.eval)
    (((r.descend_smooth w hw hi) _).mdifferentiableAt (by simp))
    ((e.smooth y).mdifferentiableAt (by simp))
  have he : (r.descend w) ∘ e.eval = w := funext (r.descend_eval w hi e)
  rw [he] at hd
  exact (DFunLike.congr_fun hd.symm _).trans (invariant_derivative w hw hi _ _)

open GeometricData Axes

theorem descend_horizontal (x : X) (a : B) :
    D A ℝ (r.descend w) x (r.connection.lift x a) = 0 := by
  obtain ⟨s,hs⟩ : ∃ s : S, (P).f x = s := ⟨_,rfl⟩
  obtain ⟨e,α,_,_,_,_,hf⟩ := r.cartan s a s (mem_chart_source _ _)
  obtain ⟨y,hy⟩ := (e s).equiv.surjective ⟨x,hs⟩
  let f := FrameAt.coords e s y
  let t := (chartAt B s s,chartAt V y y)
  let U := MovingAction.field m.group y a α t
  have he : f t = x := (FrameAt.center e (mem_chart_source _ _) y).trans
    (congrArg Subtype.val hy)
  obtain ⟨hf₀,hf₁,_⟩ := (hf y).self_of_nhds
  have ha : baseAxis s a ((P).f x) = a := by
    rw [hs]
    simpa only [Axes.axis_id] using (GeometricData.center_axis s a)
  have hv : D A A f t U = r.connection.lift x a := by
    refine hf₁.trans ?_
    change r.connection.lift (f t) (baseAxis s a ((P).f (f t))) = _
    rw [he,ha]
  have hd := mfderiv_comp t (f := f)
    (((r.descend_smooth w hw hi) _).mdifferentiableAt (by simp))
    (hf₀.mdifferentiableAt (by simp))
  have hq : r.descend w ∘ f = (w ∘ (chartAt V y).symm) ∘ Prod.snd :=
    funext fun z => r.descend_eval w hi _ _
  rw [hq,he,mfderiv_eq_fderiv] at hd
  rw [← hv]
  refine (DFunLike.congr_fun hd.symm U).trans ?_
  have hc := (contMDiffOn_chart_symm (I := R) (x := y) (n := ∞)).contMDiffAt
    ((chartAt V y).open_target.mem_nhds ((chartAt V y).map_source (mem_chart_source _ _)))
  have hu : DifferentiableAt ℝ (w ∘ (chartAt V y).symm) t.2 :=
    (contMDiffAt_iff_contDiffAt.mp ((hw _).comp (chartAt V y y) hc)).differentiableAt (by simp)
  rw [fderiv_comp t hu differentiableAt_snd,fderiv_snd]
  change fderiv ℝ (w ∘ (chartAt V y).symm) (chartAt V y y)
    (chartField m.group m.algebra (chartAt V y) (chartAt V y y) (α t.1)) = 0
  rw [MovingAction.at_center,coord_deriv ((hw y).mdifferentiableAt (by simp))]
  exact invariant_derivative w hw hi _ _

end SmoothReduction
end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
