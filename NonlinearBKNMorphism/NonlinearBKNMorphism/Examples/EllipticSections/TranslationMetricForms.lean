import NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame
import NonlinearBKNMorphism.Examples.EllipticSections.FlatHarmonic

/-!
# The closed area form and harmonic charts on translation suspensions
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame

open NonlinearHodge.PaperGeometry
open Graphs Graphs.Suspension Graphs.FlatCoordinates Graphs.ComplexCoordinates
open Sections Products Filter Set Topology
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "E" => ℂ × ℂ
local notation "J" => 𝓘(ℂ,ℂ)
local notation "K" => 𝓘(ℂ,ℂ × ℂ)
local notation "R" => 𝓘(ℝ,ℂ)
local notation "T" => 𝓘(ℝ,ℂ × ℂ)

open Bochner Graphs.Hamiltonian Coupling Coupling.Global
open Subfibrations.RestrictedMetric Graphs.Hamiltonian.GeometricData


variable {S X Y : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]


namespace Frame

variable (d : Frame S X Y)

def area (_d : Frame S X Y) : Subfibrations.TwoForm E X := fun _ => Square.totalForm

def preferred (x : X) : OpenPartialHomeomorph X E :=
  (d.chart (d.f x) (d.e (d.f x) x).2).symm

theorem center (x : X) : x ∈ (d.preferred x).source :=
  (d.chart_target _ _ _).mpr ⟨by rw [d.src]; exact mem_chart_source _ _,d.cover _⟩

variable [IsManifold K 1 X]

theorem plot_area (r : S) (y : Y) :
    plot d.area (d.chart r y) = fun _ => Square.totalForm := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
  rw [ha,plot_eval]
  exact congrArg₂ (fun u v : E => Square.totalForm ![u,v])
    (d.real_chart r y z _) (d.real_chart r y z _)

theorem smooth_area : Subfibrations.SmoothTwo d.area := by
  refine smoothTwo_of_charts d.preferred d.center
    (fun _ => d.inverse_smooth _ _) (fun _ => (d.chart_smooth _ _).contMDiffOn) ?_
  intro x
  rw [preferred,OpenPartialHomeomorph.symm_symm,d.plot_area]
  exact contDiffOn_const

theorem closed_area : Subfibrations.ClosedTwo d.area := by
  refine closedTwo_of_charts d.preferred d.center
    (fun _ => d.inverse_smooth _ _) (fun _ => (d.chart_smooth _ _).contMDiffOn) ?_ ?_
  · intro x
    rw [preferred,OpenPartialHomeomorph.symm_symm,d.plot_area]
    exact contDiffOn_const
  · intro x z _
    rw [preferred,OpenPartialHomeomorph.symm_symm,d.plot_area,Square.total_closed]
    rfl

section Metric
variable [IsManifold J 1 S] [IsManifold J 1 Y] [Nonempty Y]
    [IsManifold T ∞ X] [IsManifold R ∞ Y] [IsManifold R ∞ S]
    [T2Space X] [SecondCountableTopology X] [T2Space S] [SecondCountableTopology S]
    [T2Space Y] [SecondCountableTopology Y]

theorem rotation (x : X) (v : E) :
    (inducedJ d.bundle d.connection).J x v = Complex.I • v := by
  let b := realD E ℂ d.bundle.f x v
  change Complex.I • (v - (b,0)) + (Complex.I • b,0) = Complex.I • v
  have hi : Complex.I • (b,(0 : ℂ)) = (Complex.I • b,0) := Prod.ext rfl (smul_zero _)
  rw [smul_sub,hi,sub_add_cancel]

theorem positive (x : X) (v : verticalSpace ℂ ℂ d.bundle.f x) (hv : v ≠ 0) :
    0 < val d.area x ![v.val,(d.bundle.J x v).val] := by
  let w : E := v.val
  have h : w.1 = 0 := (d.projectionD x w).symm.trans v.property
  have hw : w.2 ≠ 0 := fun hh => hv (Subtype.ext (show w = (0:E) from Prod.ext h hh))
  change 0 < Square.totalForm ![w,Complex.I • w]
  rw [Square.total_eval,← Square.areaForm_apply]
  exact Square.positive_area w.2 hw

def metric : FiberwiseKahlerMetric d.bundle :=
  fiberMetric d.bundle d.area d.smooth_area d.closed_area
    (fun _ v w => area_type v.val w.val) d.positive

theorem induces : Induces d.metric d.connection (fun x => bilinear (val d.area x)) where
  alternating x v := by
    let w : E := v
    change Square.totalForm ![w,w] = 0
    rw [Square.total_eval]
    simp [Square.area]
    ring
  restricts _ _ _ := rfl
  orthogonal _ b v := by
    let w : E := v.val
    change Square.totalForm ![(b,0),w] = 0
    rw [Square.total_eval]
    simp [Square.area]

theorem preserves : PreservesFiberForm d.metric d.connection :=
  preserves_of_closed d.bundle d.area d.smooth_area d.closed_area d.induces

end Metric

section Coordinates

open Coupling.LocalField TopologicalSpace

def shift (r : S) : E := (chartAt ℂ r r,0)

def centered (r : S) (y : Y) : OpenPartialHomeomorph E X :=
  (Homeomorph.addLeft (shift r)).toOpenPartialHomeomorph.trans (d.chart r y)

omit [IsManifold K 1 X] in
theorem centered_mem (r : S) (y : Y) (p : E) :
    p ∈ (d.centered r y).source ↔
      (shift r + p).1 ∈ (chartAt ℂ r).target ∧ (shift r + p).2 ∈ d.domain :=
  (show p ∈ (d.centered r y).source ↔ shift r + p ∈ (d.chart r y).source from
    ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩).trans (d.chart_source r y _)

variable [Nonempty Y]

omit [IsManifold K 1 X] in
def domainAt (r : S) : Opens E :=
  ⟨(d.centered r (Classical.arbitrary Y)).source,(d.centered r _).open_source⟩

omit [IsManifold K 1 X] in
theorem centered_source (r : S) (y : Y) : (d.domainAt r : Set E) = (d.centered r y).source := by
  apply Set.ext
  exact fun p => (d.centered_mem r _ p).trans (d.centered_mem r y p).symm

omit [Nonempty Y] in
theorem centeredD (r : S) (y : Y) (p v : E) :
    D E E (d.centered r y) p v = v := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) p).const_add (shift r)
  have hd := ((d.chart_smooth r y (shift r + p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    p (f := fun z => shift r + z) ht.hasMFDerivAt
  change mfderiv T T ((d.chart r y) ∘ fun z => shift r + z) p v = _
  rw [hd.mfderiv]
  exact d.real_chart r y (shift r + p) v

variable [IsManifold T ∞ X]

def family (r : S) : ChartFamily E X (d.domainAt r) Y where
  p := d.centered r
  mem i := (d.centered_source r i).subset
  smooth i := ((d.chart_smooth r i).comp
    (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id))).contMDiffOn
  smooth_inv i := by
    have h : ContMDiff T T ∞ (fun t : E => -shift r + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    intro z hz
    have hi := (d.inverse_smooth r i).contMDiffAt
      ((d.chart r i).open_target.mem_nhds (show z ∈ (d.chart r i).target from hz.1))
    exact ((h _).comp z hi).contMDiffWithinAt

omit [IsManifold T ∞ X] in
theorem family_covers (r : S) (x : X) :
    (d.family r).Covers x ↔ d.f x ∈ (chartAt ℂ r).source := by
  constructor
  · rintro ⟨i,t,ht,rfl⟩
    have h := (d.centered r i).map_source ((d.family r).mem i ht)
    have he := ((d.chart_target r i _).mp h.1).1
    rw [d.src] at he
    exact he
  · intro h
    let i := (d.e r x).2
    have hx : x ∈ (d.centered r i).target :=
      ⟨(d.chart_target _ _ _).mpr ⟨by rw [d.src]; exact h,d.cover _⟩,mem_univ _⟩
    refine ⟨i,(d.centered r i).symm x,?_,(d.centered r i).right_inv hx⟩
    rw [← SetLike.mem_coe,d.centered_source r i]
    exact (d.centered r i).map_target hx

variable [IsManifold R ∞ S]

omit [IsManifold T ∞ X] in
theorem first (r : S) (i : Y) (t : E) (ht : t ∈ d.domainAt r) :
    chartAt ℂ r (d.f ((d.family r).p i t)) = chartAt ℂ r r + axisCoord r t.1 := by
  have h : shift r + t ∈ (d.chart r i).source :=
    ((d.family r).mem i ht).2
  have h₁ := congrArg Prod.fst ((d.chart r i).left_inv h)
  rw [d.chart_first] at h₁
  have he : axisCoord r t.1 = t.1 :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := R) (x := r)) t.1
  rw [he]
  exact h₁

variable [IsManifold J 1 S] [IsManifold J 1 Y]
    [IsManifold R ∞ Y]
    [T2Space X] [SecondCountableTopology X] [T2Space S] [SecondCountableTopology S]
    [T2Space Y] [SecondCountableTopology Y]

def coordinates (x : X) :
    AdaptedCoordinates (P := d.bundle) d.connection x (d.domainAt (d.f x)) Y where
  charts := d.family (d.f x)
  center := (d.family_covers _ x).mpr (mem_chart_source _ _)
  region y hy := (d.family_covers _ y).mp hy
  saturated y hy z hz :=
    (d.family_covers _ z).mpr (by rw [show d.f z = d.f y from hz]; exact (d.family_covers _ y).mp hy)
  adapt := d.first (d.f x)
  hol i t _ v := by
    change D E E (d.centered (d.f x) i) t _ =
      (inducedJ d.bundle d.connection).J _ (D E E (d.centered (d.f x) i) t _)
    rw [d.centeredD,d.centeredD,d.rotation]
    exact Prod.ext (smul_zero _).symm rfl

theorem constant (x : X) : FlatHarmonic.ConstantLift (d.coordinates x) := by
  intro i t ht b
  let c := d.family (d.f x)
  let u := c.push (GeometricData.lifts (P := d.bundle) d.connection (d.f x)) b i t
  let v : E := GeometricData.lifts (P := d.bundle) d.connection (d.f x) b (c.p i t)
  have e : D E E (d.centered (d.f x) i) t u = v := c.dp_dq ht i v
  rw [d.centeredD] at e
  exact congrArg Prod.snd e

def harmonic : HarmonicCharts d.metric d.connection (FlatHarmonic.zeroHiggs d.bundle)
    0 (fun x => d.domainAt (d.f x)) (fun _ => Y) :=
  FlatHarmonic.harmonic d.metric d.coordinates d.constant d.preserves

def unified : UnifiedCharts.{0,0,0,0,0} d.metric d.connection
    (FlatHarmonic.zeroHiggs d.bundle) 0 ℂ := .positive d.harmonic

end Coordinates

end Frame
end NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame
