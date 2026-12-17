import ComplexFiberBundle.Geometry.ParallelTransport.ParametricContinuation
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
import Batteries.Tactic.OpenPrivate

/-! Straight segments in a holomorphic coordinate ball. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

open CoverDolbeault SplittingCochains
open NzLean.HolomorphicConnections.RealBundleTransport
variable {X S E B V ι : Type u}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

/-- A ball in the specified chart, with its whole coordinate ball
inside the chart target. The center need not have coordinate zero. -/
structure Patch (B : Type u) [NormedAddCommGroup B] [ChartedSpace B S] (o : S) where
  radius : ℝ
  positive : 0 < radius
  sub : ball (chartAt B o o) radius ⊆ (chartAt B o).target

variable {o : S}

omit [T2Space S] in
theorem hasPatch (B : Type u) [NormedAddCommGroup B] [ChartedSpace B S] (o : S) :
    Nonempty (Patch B o) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((chartAt B o).open_target.mem_nhds
    ((chartAt B o).map_source (mem_chart_source B o)))
  exact ⟨⟨r,hr,h⟩⟩

namespace Patch

variable (C : Patch B o) {a b : S}

def domain : Set S := (chartAt B o).source ∩
  (chartAt B o) ⁻¹' ball (chartAt B o o) C.radius

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem isOpen : IsOpen C.domain := (chartAt B o).isOpen_inter_preimage isOpen_ball

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem center : o ∈ C.domain :=
  ⟨mem_chart_source B o,mem_ball_self C.positive⟩

def slope (B : Type u) [NormedAddCommGroup B] [ChartedSpace B S] (o a b : S) : B :=
  chartAt B o b - chartAt B o a

def line (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (o a b : S) (t : ℝ) : B :=
  chartAt B o a + t • slope B o a b

def arc (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (o a b : S) (t : ℝ) : S :=
  (chartAt B o).symm (line B o a b t)

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem lineInside (ha : a ∈ C.domain) (hb : b ∈ C.domain) {t : ℝ} (ht : t ∈ timeInterval) :
    line B o a b t ∈ ball (chartAt B o o) C.radius := by
  have h := (convex_ball (chartAt B o o) C.radius)
    (show chartAt B o a ∈ ball _ C.radius from ha.2)
    (show chartAt B o b ∈ ball _ C.radius from hb.2)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [sub_smul,one_smul] at h
  rw [line,slope,smul_sub,← add_sub_assoc,← sub_add_eq_add_sub]
  exact h

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem arcInside (ha : a ∈ C.domain) (hb : b ∈ C.domain) {t : ℝ} (ht : t ∈ timeInterval) :
    arc B o a b t ∈ C.domain := by
  have h := C.lineInside ha hb ht
  refine ⟨(chartAt B o).map_target (C.sub h),?_⟩
  change chartAt B o ((chartAt B o).symm (line B o a b t)) ∈ ball _ C.radius
  rw [(chartAt B o).right_inv (C.sub h)]
  exact h

omit [FiniteDimensional ℂ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [IsManifold 𝓘(ℂ,B) 1 S] [T2Space S] in
theorem arc_zero (ha : a ∈ C.domain) (b : S) : arc B o a b 0 = a := by
  simp only [arc,line,zero_smul,add_zero,(chartAt B o).left_inv ha.1]

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem arc_one (a : S) (hb : b ∈ C.domain) : arc B o a b 1 = b := by
  simp only [arc,line,slope,one_smul,add_sub_cancel,(chartAt B o).left_inv hb.1]

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem lineDeriv (o a b : S) (t : ℝ) :
    HasDerivAt (line B o a b) (slope B o a b) t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (slope B o a b)).const_add
    (chartAt B o a))

omit [T2Space S] in
theorem transition {s : S} {q : B} (hq : q ∈ (chartAt B o).target)
    (hs : (chartAt B o).symm q ∈ (chartAt B s).source) :
    ContDiffAt ℂ ∞ ((chartAt B s) ∘ (chartAt B o).symm) q := by
  let e := chartAt B o
  let e' := chartAt B s
  let W := e.target ∩ e.symm ⁻¹' e'.source
  have hw : IsOpen W := e.symm.isOpen_inter_preimage e'.open_source
  have hd : DifferentiableOn ℂ (e' ∘ e.symm) W := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact ((mdifferentiable_chart (I := 𝓘(ℂ,B)) s).mdifferentiableAt hz.2).comp z
      ((mdifferentiable_chart (I := 𝓘(ℂ,B)) o).mdifferentiableAt_symm hz.1)
  let : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex hw hd).contDiffAt
    (hw.mem_nhds ⟨hq,hs⟩)

open private smoothWithinChart from ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport

/-- The straight segments are smooth in every base chart, including
the one-sided jets required at the two endpoints. -/
def path (ha : a ∈ C.domain) (hb : b ∈ C.domain) : BasePath B S where
  curve := arc B o a b
  continuous := (chartAt B o).symm.continuousOn.comp
    (show Continuous (line B o a b) from continuous_const.add (continuous_id.smul
      continuous_const)).continuousOn (fun _ ht => C.sub (C.lineInside ha hb ht))
  smooth t ht s hs := by
    have h := transition (o := o) (s := s) (C.sub (C.lineInside ha hb ht)) hs
    have hl : ContDiff ℝ ∞ (line B o a b) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact smoothWithinChart ht (((h.restrict_scalars ℝ).comp t hl.contDiffAt).contDiffWithinAt)


omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem arcReverse (o a b : S) (t : ℝ) :
    arc B o a b (1 - t) = arc B o b a t := by
  unfold arc line slope
  rw [sub_smul,one_smul,smul_sub,smul_sub]
  congr 1
  abel

end Patch


variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  {f : X → S} {U : OpenCover X ι}
  (P : AdaptedFibration E B V f U)
  (A : SmoothConnection (E := E) (B := B) (f := f) P.atlas.smoothHomForms)

open private seg seg_maps seg_cont smooth_affine from ComplexFiberBundle.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime

def flipTime (t : ℝ) : ℝ := 1 - t

theorem flipEq : flipTime = seg 1 0 := by
  ext t
  unfold flipTime seg
  ring

theorem flipMaps : MapsTo flipTime timeInterval timeInterval := by
  rw [flipEq]
  exact seg_maps (convex_Icc 0 1) ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩

/-- A reversed path is a smooth total path in the original sense. -/
def reversed (c : TotalPath P) : TotalPath P where
  curve := c.curve ∘ flipTime
  continuous := c.continuous.comp (show Continuous flipTime by rw [flipEq]; exact seg_cont 1 0).continuousOn flipMaps
  smooth t ht i hi := by
    let e := P.atlas.chart i
    let D := timeInterval ∩ (c.curve ∘ flipTime) ⁻¹' (U.U i : Set X)
    have cont := c.continuous.comp (show Continuous flipTime by rw [flipEq]; exact seg_cont 1 0).continuousOn flipMaps
    have ho (r : ℝ) (hr : r ∈ D) : D ∈ 𝓝[timeInterval] r :=
      inter_mem self_mem_nhdsWithin (cont r hr.1 ((U.U i).isOpen.mem_nhds hr.2))
    have hp (r : ℝ) (hr : r ∈ D) : SmoothInChart (e ∘ c.curve) (flipTime r) :=
      c.smooth _ (flipMaps hr.1) i hr.2
    change SmoothInChart ((e ∘ c.curve) ∘ flipTime) t
    have h := flipMaps
    rw [flipEq] at h hp ⊢
    exact smooth_affine h inter_subset_left ho hp t ⟨ht,hi⟩

theorem flipDerivative (t : ℝ) : HasDerivAt flipTime (-1) t := by
  exact (hasDerivAt_id' t).const_sub 1

variable {o a b : S} (C : Patch B o)

/-- Reversal uses only the horizontal ODE and linearity of the lift.
In particular, it does not use a previously trivialized family of fibers. -/
theorem reversedHorizontal (ha : a ∈ C.domain) (hb : b ∈ C.domain)
    (c : TotalPath P) (hc : IsHorizontalLift P A (C.path ha hb) c) :
    IsHorizontalLift P A (C.path hb ha) (reversed P c) := by
  intro t ht
  have ht' := flipMaps ht
  have eq : (C.path ha hb).curve (flipTime t) = (C.path hb ha).curve t :=
    Patch.arcReverse (B := B) o a b t
  refine ⟨((hc _ ht').1).trans eq,?_⟩
  intro i hi
  let x : U.U i := ⟨c.curve (flipTime t),hi⟩
  apply (velocity_iff_matrix P A i x _ _).mpr
  have dt := (chartEquation P A (C.path ha hb) c hc i _ ht' hi).scomp t
    (flipDerivative t).hasDerivWithinAt flipMaps
  have baseEq : baseCoord P (C.path hb ha) i = baseCoord P (C.path ha hb) i ∘ flipTime := by
    ext r
    exact congrArg (P.atlas.base i) (Patch.arcReverse (B := B) o a b r).symm
  have db : DifferentiableWithinAt ℝ (baseCoord P (C.path ha hb) i) timeInterval (flipTime t) := by
    have hh := (P.atlas.base_derivative i x).mdifferentiableAt
    have hb' : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (P.atlas.base i) ((C.path ha hb).curve (flipTime t)) := by
      rw [← (hc _ ht').1]
      exact hh
    have hs := (mdifferentiable_chart (I := 𝓘(ℂ,B)) o).mdifferentiableAt_symm
      (C.sub (C.lineInside ha hb ht'))
    change MDifferentiableAt _ _ _ ((chartAt B o).symm (Patch.line B o a b (flipTime t))) at hb'
    have hd := mdifferentiableAt_iff_differentiableAt.mp
      (hb'.comp (Patch.line B o a b (flipTime t)) hs)
    exact (((hd.restrictScalars ℝ).comp _ (Patch.lineDeriv (B := B) o a b _).differentiableAt)).differentiableWithinAt
  have ub := (db.hasDerivWithinAt.scomp t (flipDerivative t).hasDerivWithinAt flipMaps).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)
  have dt' := dt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  change velocity (totalCoord P c i ∘ flipTime) t =
    liftMatrix P A i (totalCoord P c i (flipTime t)) (velocity (baseCoord P (C.path hb ha) i) t)
  rw [baseEq]
  unfold velocity
  rw [ub,neg_one_smul,map_neg]
  simpa only [neg_one_smul,velocity] using dt'


end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
