import NonlinearBKNMorphism.Geometry.Correspondence.PathComoment
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothFrameLifts

/-!
# Smooth families of Hamiltonians on the path quotient

An actual compact reduction gives smooth local frames. Reading a
vertical field in a frame at finitely many sample points suffices
to recover smooth infinitesimal generators modulo the action kernel.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def smoothQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance smoothPathMomentAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  smoothQuotient _

set_option maxHeartbeats 1200000

open Filter Global

variable [Nonempty L.Y.carrier]

namespace FrameAt

variable {L form H}
    (e : ∀ r : K.S.carrier, FrameAt L form H r)

def read (x : X) : Y := (e ((bundleP).f x)).equiv.symm ⟨x,rfl⟩

theorem read_eval (r : S) (y : Y) : read e ((e r).eval y) = y := by
  have he (x : X) (hr : (bundleP).f x = r) :
      read e x = (e r).equiv.symm ⟨x,hr⟩ := by
    subst r
    rfl
  rw [he _ ((e r).projects y)]
  exact (e r).equiv.symm_apply_apply y

theorem eval_read (x : X) : (e ((bundleP).f x)).eval (read e x) = x :=
  congrArg Subtype.val ((e ((bundleP).f x)).equiv.apply_symm_apply ⟨x,rfl⟩)

/-- Smoothness of the reduced frames is local on the base. -/
structure SmoothAt (s : S) : Prop where
  eval : ∀ y : Y, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ (fun r => (e r).eval y) s
  inverse : ∀ᶠ r in 𝓝 s, ∀ y : Y, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞
    (read e) ((e r).eval y)

def pull (W : (x : X) → TangentSpace 𝓘(ℝ,A) x) (r : S) (y : Y) : V :=
  D A V ((chartAt V y) ∘ read e) ((e r).eval y) (W ((e r).eval y))

theorem read_smooth {r : S} {y : Y}
    (h : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (read e) ((e r).eval y)) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ ((chartAt V y) ∘ read e) ((e r).eval y) := by
  apply ContMDiffAt.comp _ _ h
  rw [read_eval]
  exact (contMDiffOn_chart (I := 𝓘(ℝ,V)) (x := y) (n := ∞)).contMDiffAt
    ((chartAt V y).open_source.mem_nhds (mem_chart_source _ _))

theorem read_push {r : S} {y : Y}
    (h : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (read e) ((e r).eval y)) (v : V) :
    D A V ((chartAt V y) ∘ read e) ((e r).eval y) ((e r).deriv y v).val = v := by
  have hd := mfderiv_comp y (f := (e r).eval) ((read_smooth e h).mdifferentiableAt (by simp))
    (((e r).smooth y).mdifferentiableAt (by simp))
  have he : ((chartAt V y) ∘ read e) ∘ (e r).eval = chartAt V y :=
    funext fun z => congrArg (chartAt V y) (read_eval e r z)
  rw [he] at hd
  rw [(e r).deriv_val]
  exact (DFunLike.congr_fun hd.symm v).trans
    (DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,V)) (x := y)) v)

theorem smooth_pull {s : S} (hs : SmoothAt e s)
    (W : (x : X) → TangentSpace 𝓘(ℝ,A) x)
    (hW : ∀ y, ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun x => (⟨x,W x⟩ : TangentBundle 𝓘(ℝ,A) X)) ((e s).eval y)) (y : Y) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ (fun r => pull e W r y) s := by
  have hm := ((read_smooth e (hs.inverse.self_of_nhds y)).contMDiffAt_tangentMap
    («X» := ⟨(e s).eval y,W ((e s).eval y)⟩) (m := ∞) (by simp)).comp ((e s).eval y) (hW y)
  have hg := (Bundle.contMDiffAt_totalSpace_iff.mp (hm.comp s (hs.eval y))).2
  simpa only [trivializationAt_model_space_apply] using! hg

end FrameAt

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)
    {s : K.S.carrier} (e : ∀ r : K.S.carrier, FrameAt L form H r)
    (W : (x : CoverAtlas.Space (atlas K) L) → TangentSpace 𝓘(ℝ,K.S.model × L.Y.model) x)

include h

/-- Smooth lifting of an arbitrary admissible field is a consequence
of membership on each fiber and smooth local reduction frames. -/
theorem smooth_generator (hs : FrameAt.SmoothAt e s) {r : S}
    (hW : R.moment.Admissible W r) (hr : s ∈ (chartAt B r).source) :
    ∃ a : S → Z, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Z) ∞ a s ∧
      ∀ᶠ t in 𝓝 s, ∀ y : Y, (W ((e t).eval y) : A) =
        (((e t).deriv y (fundamental K₀ Z V y (a t))).val : A) := by
  let T := HamiltonianAction.action K₀ Z Y V
  let f := FrameAt.pull e W
  have hw (t : S) (ht : t ∈ (chartAt B r).source) :
      ∃ b : Z, ∀ y : Y, (W ((e t).eval y) : A) =
        (((e t).deriv y (fundamental K₀ Z V y b)).val : A) := by
    let y₀ : Y := Classical.arbitrary Y
    have hz : (bundleP).f ((e t).eval y₀) = t := (e t).projects y₀
    have hc := (hW ((e t).eval y₀) (hz.symm ▸ ht)).2
    rw [hz] at hc
    exact (R.along_iff h (e t) W).mp hc
  have hf (t : S) (ht : t ∈ (chartAt B r).source)
      (hi : ∀ y : Y, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (FrameAt.read e) ((e t).eval y)) :
      f t ∈ LinearMap.range T ∧ ∀ y : Y, (W ((e t).eval y) : A) =
        (((e t).deriv y (f t y)).val : A) := by
    obtain ⟨b,hb⟩ := hw t ht
    have he : f t = T b := by
      funext y
      change D A V ((chartAt V y) ∘ FrameAt.read e) ((e t).eval y)
        (W ((e t).eval y)) = fundamental K₀ Z V y b
      erw [hb]
      exact FrameAt.read_push e (hi y) _
    rw [he]
    exact ⟨⟨_,rfl⟩,hb⟩
  have ht := (chartAt B r).open_source.eventually_mem hr
  have hmem : ∀ᶠ t in 𝓝 s, f t ∈ LinearMap.range T :=
    (ht.and hs.inverse).mono fun t h₀ => (hf t h₀.1 h₀.2).1
  obtain ⟨a,ha,he⟩ := SmoothFrameLifts.exists_lift T f s hmem
    (FrameAt.smooth_pull e hs W (fun y => (hW _ (by
      change (atlas K).project L ((e s).eval y) ∈ _
      rw [(e s).projects]
      exact hr)).1))
  refine ⟨a,ha,?_⟩
  filter_upwards [ht,hs.inverse,he] with t ht' hi h₀
  have eq := (hf t ht' hi).2
  rw [h₀] at eq
  exact eq

theorem smooth_value (hs : FrameAt.SmoothAt e s) {r : S}
    (hW : R.moment.Admissible W r) (hr : s ∈ (chartAt B r).source) (y : Y) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (R.moment.value W) ((e s).eval y) := by
  obtain ⟨a,ha,hg⟩ := R.smooth_generator h e W hs hW hr
  let x := (e s).eval y
  have hx : (bundleP).f x = s := (e s).projects y
  have hp : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ (bundleP).f x := (atlas K).project_smooth L x
  rw [← hx] at ha hg
  have hμ := ((R.action.normalized R.associated.o).smooth _).comp x
    (hs.inverse.self_of_nhds y)
  apply (hμ.clm_apply (ha.comp x hp)).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually hg] with z hz
  have he := R.moment_value h (e ((bundleP).f z)) W hz (FrameAt.read e z)
  rw [FrameAt.eval_read] at he
  exact he

/-- Smooth local reduction frames suffice for the full Hamiltonian
identity for all admissible fields, including nonconstant ones. -/
theorem relative_law (c : Chart.Cover R.associated)
    (hs : ∀ r : S, ∃ f : ∀ t, FrameAt L form H t, FrameAt.SmoothAt f r) :
    Hamiltonian.RelativeLaw (P := bundleP) (R.metric h c) R.moment := by
  intro r W hW x hx
  obtain ⟨t,hbase⟩ : ∃ t : S, (bundleP).f x = t := ⟨_,rfl⟩
  have ht : t ∈ (chartAt B r).source := by rwa [← hbase]
  obtain ⟨u,hu⟩ := hs t
  obtain ⟨y,hy⟩ := (u t).equiv.surjective ⟨x,hbase⟩
  have hxy : (u t).eval y = x := congrArg Subtype.val hy
  subst x
  have hm := R.smooth_value h u W hu hW ht y
  refine ⟨hm,?_⟩
  have hr : (bundleP).f ((u t).eval y) ∈ (chartAt B r).source := hx
  have hv := (hW _ hr).2
  rw [hbase] at hv
  obtain ⟨a,ha⟩ := (R.along_iff h (u t) W).mp hv
  intro v
  have he : Hamiltonian.verticalField (P := bundleP) R.moment hW ((u t).eval y) hr =
      (u t).deriv y (fundamental K₀ Z V y a) :=
    Subtype.ext (ha y)
  rw [he]
  exact R.moment_vertical h (u t) W c ha y (hm.mdifferentiableAt (by simp)) v

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
