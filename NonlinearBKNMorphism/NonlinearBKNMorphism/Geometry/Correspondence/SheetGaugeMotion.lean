import NonlinearBKNMorphism.Geometry.Correspondence.SheetGauge
import NonlinearBKNMorphism.Geometry.Correspondence.FrameConnection
import NonlinearBKNMorphism.Geometry.Correspondence.GaugePartsTransition
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeAction

/-!
# Horizontal directions in the chart of a reduction

The vertical term of the flat lift consists of the real part of
the logarithmic derivative acting on the fibre, together with the
complex rotation of the imaginary part. Removing the rotated field
defines the compact connection.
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


open Filter Global Hamiltonian
open GeometricData Sections
variable [Nonempty L.Y.carrier]
open NzLean.DifferentialGeometry.Lemma232

@[instance_reducible] private def gaugeMotionQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance gaugeMotionAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  gaugeMotionQuotient _

set_option maxHeartbeats 900000


variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]


namespace SheetGauge
variable {L form H E} (d : SheetGauge L form H E)
open FiberFrame

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℂ E] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]

local notation "jK" => Subgroup.subtype (stabilizer L form)
local notation "ι" => D Z E jK 1

variable (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (stabilizer L form).subtype)
    (hi : Function.Injective (D Z E (stabilizer L form).subtype 1))
    (σ : CompactConjugation (LinearMap.range (D Z E (stabilizer L form).subtype 1).toLinearMap))
    (horb : ∀ y : L.Y.carrier, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,L.Y.model) (fun g : L.G.Points => g⁻¹ • y))


omit [Nonempty L.Y.carrier] [FiniteDimensional ℂ E] in
include hj in
theorem restrict (y : Y) (a : Z) :
    fundamental G E V y (ι a) = fundamental K₀ Z V y a := by
  have hm := (smooth_inverse_orbit (K := G) (L := E) (E := V) y).mdifferentiable (by simp)
  have he := mfderiv_comp (I := 𝓘(ℝ,Z)) 1 (f := jK) (g := fun g : G => g⁻¹ • y) (hm _)
    (hj.mdifferentiable (by simp) _)
  exact DFunLike.congr_fun he.symm a

omit [Nonempty L.Y.carrier] in
include hj horb in
theorem split_field (y : Y) (r : S) (b a : B) :
    fundamental G E V y (gaugeForm E (d.representative r) b a) =
      fundamental K₀ Z V y (GaugeParts.M hi σ (d.representative r) b a) +
      Complex.I • fundamental K₀ Z V y (GaugeParts.ψ hi σ (d.representative r) b a) := by
  have hI (v : E) : fundamental G E V y (Complex.I • v) =
      Complex.I • fundamental G E V y v :=
    (Suspension.complex_iff (1 : G)
      ((smooth_inverse_orbit (K := G) (L := E) (E := V) y).mdifferentiable
        (by simp) 1)).mp (horb _ 1) v
  rw [GaugeParts.split hi σ (d.representative r) b a,map_add,hI,restrict hj,restrict hj]


omit [Nonempty L.Y.carrier] [TopologicalSpace L.G.Points] in
theorem chart_action (i : Y) {z : V} (hz : z ∈ (chartAt V i).target) (a : Z) :
    D V V (chartAt V i).symm z (chartField K₀ Z (chartAt V i) z a) =
      fundamental K₀ Z V ((chartAt V i).symm z) a :=
  chart_inverse (chartAt V i) contMDiffOn_chart contMDiffOn_chart_symm z hz _

omit [TopologicalSpace (stabilizer L form)] [FiniteDimensional ℂ E] in
theorem motion {r : S} (i : Y) {z : A} (hz : z ∈ ((d.patch r).chart i).target)
    (a : B) (v : V) :
    D A V (d.moving r i) z (a,v) =
      D V V (fun y : Y => d.representative r z.1 • y) ((chartAt V i).symm z.2)
        (D V V (chartAt V i).symm z.2 v -
          fundamental G E V ((chartAt V i).symm z.2) (gaugeForm E (d.representative r) z.1 a)) := by
  have hs : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,V) Prod.snd z := differentiableAt_snd.mdifferentiableAt
  have ht := (mdifferentiable_chart (I := 𝓘(ℝ,V)) (x := i)).symm.mdifferentiableAt hz.2
  have hu := ht.comp z hs
  have hm := gauge_action_fst_deriv ((d.smooth_rep (r := r) hz.1).mdifferentiableAt (by simp)) hu a v
  have hd := mfderiv_comp z ht hs
  rw [mfderiv_eq_fderiv,fderiv_snd] at hd
  unfold D at hm
  rw [hd] at hm
  exact hm


include hj horb

/-- In these coordinates the full compensating field is horizontal for the flat connection. -/
theorem flat_local {r : S} (i : Y) {z : A} (hz : z ∈ ((d.patch r).chart i).target) (a : B) :
    D A A ((d.patch r).chart i).symm z
      ((a,chartField K₀ Z (chartAt V i) z.2 (GaugeParts.M hi σ (d.representative r) z.1 a)) +
       (0,Complex.I • chartField K₀ Z (chartAt V i) z.2
         (GaugeParts.ψ hi σ (d.representative r) z.1 a))) =
      (realConnection L).lift (((d.patch r).chart i).symm z)
        (D B B (chartAt B r).symm z.1 a) := by
  have hI (v : V) : D V V (chartAt V i).symm z.2 (Complex.I • v) =
      Complex.I • D V V (chartAt V i).symm z.2 v :=
    (Suspension.complex_iff z.2
      ((mdifferentiable_chart (I := 𝓘(ℝ,V)) i).symm.mdifferentiableAt hz.2)).mp
        ((mdifferentiable_chart (I := 𝓘(ℂ,V)) i).symm.mdifferentiableAt hz.2) v
  have hv (q : PathCover K) (y : Y) : ((dev).vf q y 0).val = (0 : A) :=
    map_zero (D V A ((dev).showPoint q) y)
  rw [Prod.mk_add_mk,add_zero,d.derivative i hz,d.motion i hz,
    d.split_field hj hi σ horb,map_add,hI,chart_action i hz.2,chart_action i hz.2,
    sub_self,map_zero,hv,add_zero]

/-- The horizontal lift of the compact part in the original flat trivialization. -/
theorem compact_local {r : S} (i : Y) {z : A} (hz : z ∈ ((d.patch r).chart i).target) (a : B) :
    let s := (chartAt B r).symm z.1
    let y := (chartAt V i).symm z.2
    let b := D B B (chartAt B r).symm z.1 a
    D A A ((d.patch r).chart i).symm z
      (a,chartField K₀ Z (chartAt V i) z.2 (GaugeParts.M hi σ (d.representative r) z.1 a)) =
      (show A from (realConnection L).lift (((d.patch r).chart i).symm z) b) +
      (show A from ((d.frame s).deriv y
        (-(Complex.I • fundamental K₀ Z V y (GaugeParts.ψAt B hi σ d.g s b)))).val) := by
  let s := (chartAt B r).symm z.1
  have hs : s ∈ d.U := hz.1.2
  have he : GaugeParts.ψ hi σ (d.representative r) z.1 a =
      GaugeParts.ψAt B hi σ d.g s (D B B (chartAt B r).symm z.1 a) :=
    GaugeParts.ψAt_comp hi σ ((d.smooth s hs).mdifferentiableAt (by simp))
      ((mdifferentiable_chart (I := 𝓘(ℝ,B)) r).symm.mdifferentiableAt hz.1.1) a
  dsimp only
  rw [d.derivative i hz,d.motion i hz,d.split_field hj hi σ horb,
    chart_action i hz.2,he,sub_add_cancel_left]
  let y := (chartAt V i).symm z.2
  let b := D B B (chartAt B r).symm z.1 a
  let v := -(Complex.I • fundamental K₀ Z V y (GaugeParts.ψAt B hi σ d.g s b))
  let F : PathCover K → G → A := fun q g =>
    ((dev).vf q (g • y) (D V V (fun t : Y => g • t) y v)).val
  exact congrArg (fun w : A => (show A from
    (realConnection L).lift (((d.patch r).chart i).symm z) b) + w)
      (congrArg₂ F (d.path_eq hs).symm (d.group_eq hs).symm)

end SheetGauge
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
