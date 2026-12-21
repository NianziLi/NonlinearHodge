import NonlinearBKNMorphism.Geometry.Correspondence.FramePatch
import NonlinearBKNMorphism.Geometry.Correspondence.LeafChartDerivative

/-!
# Compact frames from smooth local representatives

A representative of the reduction in the flat frame over a sheet
gives a chart of the associated space. All derivatives below refer
to the quotient's manifold structure.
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

@[instance_reducible] private def sheetGaugeQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance sheetGaugeAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  sheetGaugeQuotient _

set_option maxHeartbeats 900000


variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]

/-- A smooth representative of the reduction over a sheet. -/
structure SheetGauge where
  p : PathCover K
  U : Set S
  openU : IsOpen U
  source : U ⊆ (branch p).source
  g : S → G
  smooth : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g s
  metric : ∀ s ∈ U, g s • form = HarmonicReduction.family form H (branch p s)

namespace SheetGauge
variable {L form H E} (d : SheetGauge L form H E)



def frame (s : S) : FrameAt L form H s := by
  classical
  exact if hs : s ∈ d.U then
    ⟨branch d.p s,branch_right d.p (d.source hs),d.g s,d.metric s hs⟩
  else (FrameAt.exists_of_base L form H s).some

omit [Nonempty L.Y.carrier] in
theorem path_eq {s : S} (hs : s ∈ d.U) : (d.frame s).p = branch d.p s := by
  rw [frame,dite_eq_left hs]

omit [Nonempty L.Y.carrier] in
theorem group_eq {s : S} (hs : s ∈ d.U) : (d.frame s).g = d.g s := by
  rw [frame,dite_eq_left hs]

omit [Nonempty L.Y.carrier] in
theorem eval_eq {s : S} (hs : s ∈ d.U) (y : Y) :
    (d.frame s).eval y = (atlas K).point L (branch d.p s) (d.g s • y) := by
  rw [FrameAt.eval,d.path_eq hs,d.group_eq hs]

omit [Nonempty L.Y.carrier] in
theorem in_sheet {s : S} (hs : s ∈ d.U) : s ∈ (atlas K).sheet d.p := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [d.openU.eventually_mem hs] with t ht
  exact ⟨branch_right d.p (d.source ht),(branch d.p).continuousAt (d.source ht)⟩

theorem read_eq {x : X} (hx : (bundleP).f x ∈ d.U) :
    FrameAt.read d.frame x = (d.g ((bundleP).f x))⁻¹ • (atlas K).coord L d.p x := by
  have h := FrameAt.eval_read d.frame x
  rw [d.eval_eq hx] at h
  have he := (atlas K).point_injective L (branch d.p ((bundleP).f x))
    (h.trans ((atlas K).read_inverse L _ x (branch_right d.p (d.source hx)).symm).symm)
  exact (eq_inv_smul_iff.mpr he)

def inChart (r : S) : Set B :=
  (chartAt B r).target ∩ (chartAt B r).symm ⁻¹' d.U

def representative (r : S) : B → G := d.g ∘ (chartAt B r).symm

omit [Nonempty L.Y.carrier] in
theorem smooth_rep {r : S} {b : B} (hb : b ∈ d.inChart r) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ (d.representative r) b :=
  (d.smooth _ hb.2).comp b ((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (n := ∞) (x := r)).contMDiffAt
    ((chartAt B r).open_target.mem_nhds hb.1))


omit [Nonempty L.Y.carrier] in
theorem inChart_open (r : S) : IsOpen (d.inChart r) :=
  (chartAt B r).symm.isOpen_inter_preimage d.openU

def moving (r : S) (i : Y) (z : A) : Y :=
  d.representative r z.1 • (chartAt V i).symm z.2

omit [Nonempty L.Y.carrier] in
theorem coords_germ {r : S} (i : Y) {z : A} (hb : z.1 ∈ d.inChart r) :
    FrameAt.coords d.frame r i =ᶠ[𝓝 z]
      fun t => (atlas K).point L (branch d.p ((chartAt B r).symm t.1)) (d.moving r i t) := by
  filter_upwards [((d.inChart_open r).preimage (continuous_fst («X» := B) («Y» := V))).eventually_mem
    (x := z) hb] with t ht
  exact d.eval_eq (s := (chartAt B r).symm t.1) ht.2 _

variable [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]

theorem read_smooth {x : X} (hx : (bundleP).f x ∈ d.U) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (FrameAt.read d.frame) x := by
  have hi := ((d.smooth _ hx).inv.comp x ((atlas K).project_smooth L x))
  have hc := (atlas K).coordinate_smooth L d.p (x := x) (d.in_sheet hx)
  apply (hi.smul hc).congr_of_eventuallyEq
  have hf : Continuous (bundleP).f := ((atlas K).project_smooth L).continuous
  filter_upwards [(d.openU.preimage hf).eventually_mem (x := x) hx] with t ht
  exact d.read_eq ht

omit [Nonempty L.Y.carrier] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] in
theorem moving_smooth {r : S} (i : Y) {z : A} (hb : z.1 ∈ d.inChart r)
    (hy : z.2 ∈ (chartAt V i).target) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (d.moving r i) z := by
  have hs : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ Prod.snd z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have ht : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  exact ((d.smooth_rep hb).comp z ht).smul
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ,V)) (n := ∞) (x := i)).contMDiffAt
      ((chartAt V i).open_target.mem_nhds hy)).comp z hs)


omit [Nonempty L.Y.carrier] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] in
theorem coords_smooth {r : S} (i : Y) {z : A} (hb : z.1 ∈ d.inChart r)
    (hy : z.2 ∈ (chartAt V i).target) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (FrameAt.coords d.frame r i) z := by
  have ht : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hq := (branch_smooth ℝ d.p (d.source hb.2)).comp z
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (n := ∞) (x := r)).contMDiffAt
      ((chartAt B r).open_target.mem_nhds hb.1)).comp z ht)
  exact (((atlas K).point_smooth L _).comp z (hq.prodMk (d.moving_smooth i hb hy))).congr_of_eventuallyEq
    (d.coords_germ i hb)

/-- The compact gauge determines both maps of a product chart. -/
def patch (r : S) : FramePatch L form H r where
  e := d.frame
  U := d.inChart r
  openU := d.inChart_open r
  target _ hz := hz.1
  read_smooth x hx hb := by
    have hr : (chartAt B r).symm (chartAt B r ((bundleP).f x)) ∈ d.U := hb.2
    rw [(chartAt B r).left_inv hx] at hr
    exact d.read_smooth hr
  coords_smooth i _ := d.coords_smooth i

theorem patch_base {r s : S} :
    s ∈ (d.patch r).base ↔ s ∈ (chartAt B r).source ∧ s ∈ d.U := by
  have he : s ∈ (d.patch r).base ↔ s ∈ (chartAt B r).source ∧
      chartAt B r s ∈ d.inChart r := Iff.rfl
  rw [he]
  refine and_congr_right fun hs => ?_
  change _ ∈ (chartAt B r).target ∧ (chartAt B r).symm (chartAt B r s) ∈ d.U ↔ _
  rw [and_iff_right ((chartAt B r).map_source hs),(chartAt B r).left_inv hs]


theorem derivative {r : S} (i : Y) {z : A} (hz : z ∈ ((d.patch r).chart i).target) (w : A) :
    D A A ((d.patch r).chart i).symm z w =
      (show A from (realConnection L).lift (((d.patch r).chart i).symm z)
        (D B B (chartAt B r).symm z.1 w.1)) +
      (show A from ((dev).vf (branch d.p ((chartAt B r).symm z.1)) (d.moving r i z)
        (D A V (d.moving r i) z w)).val) := by
  have h := d.coords_germ (r := r) i (z := z) hz.1
  have he := h.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,A))
  have hf : ((d.patch r).chart i).symm z =
      (atlas K).point L (branch d.p ((chartAt B r).symm z.1)) (d.moving r i z) := h.eq_of_nhds
  rw [hf]
  exact (DFunLike.congr_fun he w).trans
    (leaf_moving_derivative L r d.p z hz.1.1 (d.source hz.1.2)
      ((d.moving_smooth i hz.1 hz.2).mdifferentiableAt (by simp)) w)

end SheetGauge
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
