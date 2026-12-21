import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianConnection
import NonlinearBKNMorphism.Geometry.Correspondence.RelativeBrackets

/-!
# Fiberwise holomorphic charts on a Cartesian bundle

The charts in a saturated family on the original bundle can be transported
through any smooth map of bases. The new charts have the same fiber coordinates,
so that a pulled horizontal lift is holomorphic along each fiber.
-/
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Graphs Sections Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z a

variable {B V D : Type u} {X : Type v} {S : Type w} {Y : Type z} {M : Type a}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
  (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
  (H : RealConnection B V P.f)

local instance familyRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance familyBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "C" => Cartesian p P.f
local notation "Q" => bundle P p hp

open Set Filter TopologicalSpace Graphs.Hamiltonian Coupling.LocalField
open Graphs.Hamiltonian.GeometricData (lifts)
open Coupling.Global (baseAxis)

local notation "F" => D × V
local notation "E" => B × V
local notation "IM" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,B)
local notation "IX" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,F)

set_option maxHeartbeats 1500000

namespace PullFamily

universe j

variable {H} (t : Cartesian p P.f) {O : Opens (B × V)} {ι : Type j}
  (q : AdaptedCoordinates (P := P) H t.val.2 O ι)



def pointOf (b : D) : M := ((chartAt D t.val.1)).symm ((chartAt D t.val.1) t.val.1 + b)
def param (r : F) : E :=
  ((chartAt B (P.f t.val.2)) (p (pointOf (D := D) P p t r.1)) - (chartAt B (P.f t.val.2)) (P.f t.val.2),r.2)

def region (O : Opens E) : Set F :=
  {r | (chartAt D t.val.1) t.val.1 + r.1 ∈ ((chartAt D t.val.1)).target ∧ p (pointOf (D := D) P p t r.1) ∈ ((chartAt B (P.f t.val.2))).source ∧
    param P p t r ∈ O}

def readBack (i : ι) (y : C) : F :=
  ((chartAt D t.val.1) y.val.1 - (chartAt D t.val.1) t.val.1, ((q.charts.p i).symm y.val.2).2)

def imageRegion (i : ι) : Set C :=
  {y | y.val.1 ∈ ((chartAt D t.val.1)).source ∧ y.val.2 ∈ (q.charts.p i).target ∧
    (q.charts.p i).symm y.val.2 ∈ O}

private theorem axis_id {A T : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [TopologicalSpace T] [ChartedSpace A T] [IsManifold 𝓘(ℂ,A) 1 T]
    (s : T) (b : A) : axisCoord s b = b :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,A)) (x := s)) b

omit [NormedSpace ℂ D] [FiniteDimensional ℂ D] [T2Space M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℂ,D) 1 M] in
theorem over_param (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) :
    p (pointOf (D := D) P p t r.1) = P.f (q.charts.p i (param P p t r)) := by
  apply ((chartAt B (P.f t.val.2))).injOn hr.2.1 (q.region _ (q.charts.covers i hr.2.2))
  rw [q.adapt i _ hr.2.2,axis_id]
  unfold param
  dsimp only
  abel

open Classical in
def write (i : ι) (r : F) : C :=
  if hr : r ∈ region (D := D) P p t O then
    ⟨(pointOf (D := D) P p t r.1,q.charts.p i (param P p t r)),over_param (D := D) P p t q i hr⟩
  else t

omit [NormedSpace ℂ D] [FiniteDimensional ℂ D] [T2Space M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℂ,D) 1 M] in
theorem write_val (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) :
    (write (D := D) P p t q i r).val = (pointOf (D := D) P p t r.1,q.charts.p i (param P p t r)) := by
  rw [write,dite_eq_left hr]

omit [NormedSpace ℂ D] [FiniteDimensional ℂ D] [T2Space M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℂ,D) 1 M] in
theorem read_param (i : ι) {y : C} (hy : y ∈ imageRegion (D := D) P p t q i) :
    pointOf (D := D) P p t (readBack (D := D) P p t q i y).1 = y.val.1 ∧
      param P p t (readBack (D := D) P p t q i y) = (q.charts.p i).symm y.val.2 := by
  have he : pointOf (D := D) P p t (readBack (D := D) P p t q i y).1 = y.val.1 := by
    change ((chartAt D t.val.1)).symm ((chartAt D t.val.1) t.val.1 + ((chartAt D t.val.1) y.val.1 - (chartAt D t.val.1) t.val.1)) = _
    rw [show (chartAt D t.val.1) t.val.1 + ((chartAt D t.val.1) y.val.1 - (chartAt D t.val.1) t.val.1) = (chartAt D t.val.1) y.val.1 by abel,((chartAt D t.val.1)).left_inv hy.1]
  refine ⟨he,Prod.ext ?_ rfl⟩
  have h := q.adapt i _ hy.2.2
  rw [(q.charts.p i).right_inv hy.2.1,axis_id] at h
  change (chartAt B (P.f t.val.2)) (p (pointOf (D := D) P p t (readBack (D := D) P p t q i y).1)) - (chartAt B (P.f t.val.2)) (P.f t.val.2) = _
  rw [he,y.property,h,add_sub_cancel_left]

omit [NormedSpace ℂ D] [FiniteDimensional ℂ D] [T2Space M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℂ,D) 1 M] in
theorem maps_read (i : ι) {y : C} (hy : y ∈ imageRegion (D := D) P p t q i) :
    readBack (D := D) P p t q i y ∈ region (D := D) P p t O := by
  obtain ⟨he,hf⟩ := read_param (D := D) P p t q i hy
  refine ⟨?_,?_,hf.symm ▸ hy.2.2⟩
  · change (chartAt D t.val.1) t.val.1 + ((chartAt D t.val.1) y.val.1 - (chartAt D t.val.1) t.val.1) ∈ _
    rw [show (chartAt D t.val.1) t.val.1 + ((chartAt D t.val.1) y.val.1 - (chartAt D t.val.1) t.val.1) = (chartAt D t.val.1) y.val.1 by abel]
    exact ((chartAt D t.val.1)).map_source hy.1
  · rw [he,y.property]
    exact q.region _ ⟨i,_,hy.2.2,(q.charts.p i).right_inv hy.2.1⟩


omit [T2Space M] [SecondCountableTopology M] in
private theorem base_smooth {r : F} (hr : r ∈ region (D := D) P p t O) :
    ContMDiffAt IC IM ∞ (fun y : F => pointOf (D := D) P p t y.1) r := by
  have h₁ : ContMDiffAt IC IM ∞ (fun y : F => (chartAt D t.val.1) t.val.1 + y.1) r :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.add contDiffAt_fst)
  exact ((contMDiffOn_chart_symm (I := IM) (x := t.val.1) (n := ∞)).contMDiffAt
    (((chartAt D t.val.1)).open_target.mem_nhds hr.1)).comp r h₁

include hp in
omit [T2Space M] [SecondCountableTopology M] in
private theorem param_smooth {r : F} (hr : r ∈ region (D := D) P p t O) :
    ContMDiffAt IC IX ∞ (param P p t) r := by
  have h₁ := (hp _).comp r (base_smooth P p t hr)
  have h₂ := (contMDiffOn_chart (I := IS) (x := P.f t.val.2) (n := ∞)).contMDiffAt
    (((chartAt B (P.f t.val.2))).open_source.mem_nhds hr.2.1)
  have hs : ContMDiffAt IC 𝓘(ℝ,V) ∞ Prod.snd r := contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact ((h₂.comp r h₁).sub contMDiffAt_const).prodMk_space hs

include hp in
omit [T2Space M] [SecondCountableTopology M] in
private theorem region_open (O : Opens E) : IsOpen (region (D := D) P p t O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have h₁ : ContinuousAt (fun y : F => (chartAt D t.val.1) t.val.1 + y.1) r :=
    continuousAt_const.add continuousAt_fst
  have h₂ := ((hp _).comp r (base_smooth P p t hr)).continuousAt
  filter_upwards [h₁.eventually (((chartAt D t.val.1)).open_target.eventually_mem hr.1),
    h₂.eventually (((chartAt B (P.f t.val.2))).open_source.eventually_mem hr.2.1),
    (param_smooth P p hp t hr).continuousAt.eventually (O.isOpen.eventually_mem hr.2.2)]
    with y hy hz hw
  exact ⟨hy,hz,hw⟩

omit [NormedSpace ℂ D] [FiniteDimensional ℂ D] [T2Space M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℂ,D) 1 M] in
private theorem range_open (i : ι) : IsOpen (imageRegion (D := D) P p t q i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hn := (q.charts.p i).symm.continuousAt hy.2.1
  have hs : ContinuousAt (fun y : C => y.val.2) y := continuous_subtype_val.snd.continuousAt
  have hf : ContinuousAt (fun y : C => y.val.1) y := continuous_subtype_val.fst.continuousAt
  filter_upwards [hf.eventually (((chartAt D t.val.1)).open_source.eventually_mem hy.1),
    hs.eventually ((q.charts.p i).open_target.eventually_mem hy.2.1),
    (hn.comp (f := fun u : C => u.val.2) hs).eventually (O.isOpen.eventually_mem hy.2.2)] with u hu hv hw
  exact ⟨hu,hv,hw⟩


include hp in
omit [T2Space M] [SecondCountableTopology M] in
private theorem write_smooth (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) :
    letI := atlas P p hp
    ContMDiffAt IC IC ∞ (write (D := D) P p t q i) r := by
  let _ := atlas P p hp
  have hs : ContMDiffAt IC ((IM).prod IX) ∞ (Subtype.val ∘ write (D := D) P p t q i) r := by
    apply ((base_smooth P p t hr).prodMk
      ((q.charts.forward hr.2.2 i).comp r (param_smooth P p hp t hr))).congr_of_eventuallyEq
    filter_upwards [(region_open P p hp t O).eventually_mem hr] with y hy
    exact write_val (D := D) P p t q i hy
  rw [contMDiffAt_iff_target]
  refine ⟨tendsto_subtype_rng.mpr hs.continuousAt,?_⟩
  obtain ⟨g,hg,he⟩ := (smooth P p hp).read (write (D := D) P p t q i r)
  change ContMDiffAt IC IC ∞ (chartAt F (write (D := D) P p t q i r) ∘ write (D := D) P p t q i) r
  rw [he]
  exact hg.comp (f := Subtype.val ∘ write (D := D) P p t q i) r hs

include hp in
omit [T2Space M] [SecondCountableTopology M] in
private theorem read_smooth (i : ι) {y : C} (hy : y ∈ imageRegion (D := D) P p t q i) :
    letI := atlas P p hp
    ContMDiffAt IC IC ∞ (readBack (D := D) P p t q i) y := by
  let _ := atlas P p hp
  have hs := smooth P p hp
  have h₁ := (contMDiffOn_chart (I := IM) (x := t.val.1) (n := ∞)).contMDiffAt
    (((chartAt D t.val.1)).open_source.mem_nhds hy.1)
  have h₂ := (q.charts.smooth_inv i).contMDiffAt
    ((q.charts.p i).open_target.mem_nhds hy.2.1)
  have hv : ContMDiffAt IX 𝓘(ℝ,V) ∞ Prod.snd ((q.charts.p i).symm y.val.2) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have h₃ := (hv.comp y.val.2 h₂).comp (f := forget p P.f) y (hs.right y)
  exact ((h₁.comp (f := «over» p P.f) y (hs.left y)).sub
    (contMDiffAt_const (c := (chartAt D t.val.1) t.val.1))).prodMk_space h₃


def chart (hp : ContMDiff IM IS ∞ p) (i : ι) : OpenPartialHomeomorph F C where
  toFun := write (D := D) P p t q i
  invFun := readBack (D := D) P p t q i
  source := region (D := D) P p t O
  target := imageRegion (D := D) P p t q i
  map_source' r hr := by
    change (write (D := D) P p t q i r).val.1 ∈ ((chartAt D t.val.1)).source ∧
      (write (D := D) P p t q i r).val.2 ∈ (q.charts.p i).target ∧
      (q.charts.p i).symm (write (D := D) P p t q i r).val.2 ∈ O
    rw [write_val (D := D) P p t q i hr]
    exact ⟨((chartAt D t.val.1)).map_target hr.1,(q.charts.p i).map_source (q.charts.mem i hr.2.2),
      ((q.charts.p i).left_inv (q.charts.mem i hr.2.2)).symm ▸ hr.2.2⟩
  map_target' _ hy := maps_read (D := D) P p t q i hy
  left_inv' r hr := by
    unfold readBack
    rw [write_val (D := D) P p t q i hr]
    apply Prod.ext
    · change (chartAt D t.val.1) (((chartAt D t.val.1)).symm ((chartAt D t.val.1) t.val.1 + r.1)) - (chartAt D t.val.1) t.val.1 = _
      rw [((chartAt D t.val.1)).right_inv hr.1,add_sub_cancel_left]
    · have h := congrArg Prod.snd ((q.charts.p i).left_inv (q.charts.mem i hr.2.2))
      exact h
  right_inv' y hy := by
    apply Subtype.ext
    rw [write_val (D := D) P p t q i (maps_read (D := D) P p t q i hy)]
    obtain ⟨he,hf⟩ := read_param (D := D) P p t q i hy
    rw [he,hf,(q.charts.p i).right_inv hy.2.1]
  open_source := region_open P p hp t O
  open_target := range_open (D := D) P p t q i
  continuousOn_toFun := by
    let _ := atlas P p hp
    exact fun _ hr => (write_smooth P p hp t q i hr).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    let _ := atlas P p hp
    exact fun _ hy => (read_smooth P p hp t q i hy).continuousAt.continuousWithinAt

def regionOpens (hp : ContMDiff IM IS ∞ p) (O : Opens E) : Opens F :=
  ⟨region (D := D) P p t O,region_open P p hp t O⟩

def saturatedFamily (hp : ContMDiff IM IS ∞ p) :
    letI := atlas P p hp
    ChartFamily F C (regionOpens P p t hp O) ι := by
  let _ := atlas P p hp
  exact
    { p := chart P p t q hp
      mem := fun _ => Set.Subset.rfl
      smooth := fun i _ hr => (write_smooth P p hp t q i hr).contMDiffWithinAt
      smooth_inv := fun i _ hy => (read_smooth P p hp t q i hy).contMDiffWithinAt }


omit [T2Space M] [SecondCountableTopology M] in
theorem family_covers (y : C) :
    letI := atlas P p hp
    (saturatedFamily P p t q hp).Covers y ↔ y.val.1 ∈ ((chartAt D t.val.1)).source ∧ q.charts.Covers y.val.2 := by
  let _ := atlas P p hp
  constructor
  · rintro ⟨i,r,hr,rfl⟩
    change (write (D := D) P p t q i r).val.1 ∈ ((chartAt D t.val.1)).source ∧
      q.charts.Covers (write (D := D) P p t q i r).val.2
    rw [write_val (D := D) P p t q i hr]
    exact ⟨((chartAt D t.val.1)).map_target hr.1,i,_,hr.2.2,rfl⟩
  · rintro ⟨h₁,i,r,hr,he⟩
    have h₂ : y ∈ imageRegion (D := D) P p t q i := by
      refine ⟨h₁,?_,?_⟩
      · rw [← he]
        exact (q.charts.p i).map_source (q.charts.mem i hr)
      · rw [← he,(q.charts.p i).left_inv (q.charts.mem i hr)]
        exact hr
    exact ⟨i,readBack (D := D) P p t q i y,maps_read (D := D) P p t q i h₂,(chart P p t q hp i).right_inv h₂⟩

theorem family_adapt (i : ι) (r : F) (hr : r ∈ region (D := D) P p t O) :
    letI := atlas P p hp
    letI := manifold P p hp
    (chartAt D t.val.1) ((Q).f ((saturatedFamily P p t q hp).p i r)) = (chartAt D t.val.1) t.val.1 + axisCoord t.val.1 r.1 := by
  change (chartAt D t.val.1) (write (D := D) P p t q i r).val.1 = _
  rw [write_val (D := D) P p t q i hr,axis_id]
  exact ((chartAt D t.val.1)).right_inv hr.1


omit [T2Space M] [SecondCountableTopology M] in
/-- Derivatives of the two projections on vertical coordinate vectors. -/
theorem vertical (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) (v : V) :
    letI := atlas P p hp
    let a := write (D := D) P p t q i
    let b := q.charts.p i
    realD F D («over» p P.f) (a r) (realD F F a r (0,v)) = 0 ∧
      realD F E (forget p P.f) (a r) (realD F F a r (0,v)) =
        realD E E b (param P p t r) (0,v) := by
  let _ := atlas P p hp
  let a := write (D := D) P p t q i
  let b := q.charts.p i
  let u : V → F := fun z => (r.1,z)
  let w : V → E := fun z => ((param P p t r).1,z)
  have hu : MDifferentiableAt 𝓘(ℝ,V) IC u r.2 :=
    mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_const _).prodMk differentiableAt_id)
  have hw : MDifferentiableAt 𝓘(ℝ,V) IX w r.2 :=
    mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_const _).prodMk differentiableAt_id)
  have he : realD V F u r.2 v = (0,v) := by
    rw [realD_model]
    exact DFunLike.congr_fun ((hasFDerivAt_const (𝕜 := ℝ) r.1 r.2).prodMk
      (hasFDerivAt_id r.2)).fderiv v
  have hf : realD V E w r.2 v = (0,v) := by
    rw [realD_model]
    exact DFunLike.congr_fun ((hasFDerivAt_const (𝕜 := ℝ) (param P p t r).1 r.2).prodMk
      (hasFDerivAt_id r.2)).fderiv v
  have ha : MDifferentiableAt IC IC a (u r.2) :=
    (write_smooth P p hp t q i hr).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt IX IX b (w r.2) :=
    (q.charts.forward hr.2.2 i).mdifferentiableAt (by simp)
  have hs := smooth P p hp
  have hn : ∀ᶠ z in 𝓝 r.2, (a (u z)).val = (pointOf (D := D) P p t r.1,b (w z)) := by
    filter_upwards [hu.continuousAt.eventually
      ((region_open P p hp t O).eventually_mem (show u r.2 ∈ _ from hr))] with z hz
    exact write_val (D := D) P p t q i hz
  have h₁ : «over» p P.f ∘ a ∘ u =ᶠ[𝓝 r.2] fun _ => pointOf (D := D) P p t r.1 :=
    hn.mono fun _ h => congrArg Prod.fst h
  have h₂ : forget p P.f ∘ a ∘ u =ᶠ[𝓝 r.2] b ∘ w :=
    hn.mono fun _ h => congrArg Prod.snd h
  have d₁ := realD_congr (D := V) (A := D) h₁
  have d₂ := realD_congr (D := V) (A := E) h₂
  rw [realD_comp _ ((hs.left _).mdifferentiableAt (by simp)) (ha.comp _ hu),
    realD_comp _ ha hu] at d₁
  rw [realD_comp _ ((hs.right _).mdifferentiableAt (by simp)) (ha.comp _ hu),
    realD_comp _ ha hu,realD_comp _ hb hw] at d₂
  constructor
  · have d := DFunLike.congr_fun d₁ v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he] at d
    exact d.trans (DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ,V)) (I' := IM) (x := r.2) (c := pointOf (D := D) P p t r.1)) v)
  · have d := DFunLike.congr_fun d₂ v
    simp only [ContinuousLinearMap.comp_apply,he,hf] at d
    exact d


theorem family_hol (i : ι) (r : F) (hr : r ∈ region (D := D) P p t O) (v : V) :
    letI := atlas P p hp
    letI := manifold P p hp
    let a := write (D := D) P p t q i
    realD F F a r (0,Complex.I • v) =
      (inducedJ Q (connection P p hp H)).J (a r) (realD F F a r (0,v)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let a := write (D := D) P p t q i
  let y := a r
  let L : V → verticalSpace D V (Q).f y :=
    fun w => ⟨realD F F a r (0,w),(vertical P p hp t q i hr w).1⟩
  let M := fiberEquiv P p hp y
  have hL (w : V) : (M (L w)).val =
      realD E E (q.charts.p i) (param P p t r) (0,w) :=
    (vertical P p hp t q i hr w).2
  have h : L (Complex.I • v) = (Q).J y (L v) := by
    apply M.injective
    have hM : M ((Q).J y (L v)) = P.J y.val.2 (M (L v)) :=
      fiberEquiv_complex P p hp y _
    rw [hM]
    apply Subtype.ext
    refine (hL _).trans ?_
    have he : y.val.2 = q.charts.p i (param P p t r) :=
      congrArg Prod.snd (write_val (D := D) P p t q i hr)
    refine (q.hol i _ hr.2.2 v).trans ?_
    change splitJ P H (q.charts.p i (param P p t r))
      (realD E E (q.charts.p i) (param P p t r) (0,v)) = _
    rw [← hL v,← he,splitJ_vertical]
  exact (congrArg Subtype.val h).trans
    (splitJ_vertical Q (connection P p hp H) y (L v)).symm


/-- Transport the whole saturated family, retaining its original index type. -/
def adapted :
    letI := atlas P p hp
    letI := manifold P p hp
    AdaptedCoordinates (P := Q) (connection P p hp H) t (regionOpens P p t hp O) ι := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  refine ⟨saturatedFamily P p t q hp,?_,?_,?_,family_adapt P p hp t q, family_hol P p hp t q⟩
  · exact (family_covers P p hp t q t).mpr ⟨mem_chart_source _ _,q.center⟩
  · exact fun y hy => ((family_covers P p hp t q y).mp hy).1
  · intro y hy z hz
    obtain ⟨hy₁,hy₂⟩ := (family_covers P p hp t q y).mp hy
    change z.val.1 = y.val.1 at hz
    refine (family_covers P p hp t q z).mpr ⟨hz.symm ▸ hy₁,?_⟩
    exact q.saturated _ hy₂ z.val.2 (by rw [← z.property,hz,y.property])


omit [FiniteDimensional ℝ V] in
private theorem snd_derivative {A G N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace N] [ChartedSpace G N]
    {g : N → A × V} {x : N} (hg : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,A × V) ∞ g x)
    (v : G) :
    realD G V (Prod.snd ∘ g) x v = (realD G (A × V) g x v).2 := by
  have h : ContMDiffAt 𝓘(ℝ,A × V) 𝓘(ℝ,V) ∞ Prod.snd (g x) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  rw [realD_comp x (h.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    realD_model]
  exact DFunLike.congr_fun (ContinuousLinearMap.snd ℝ A V).hasFDerivAt.fderiv _

include hp in
omit [T2Space M] [SecondCountableTopology M] in
theorem read_derivative (i : ι) {y : C} (hy : y ∈ imageRegion (D := D) P p t q i) (v : F) :
    letI := atlas P p hp
    (realD F F (readBack (D := D) P p t q i) y v).2 =
      (realD E E (q.charts.p i).symm y.val.2 (realD F E (forget p P.f) y v)).2 := by
  let _ := atlas P p hp
  have hs := (smooth P p hp).right y
  have h₂ := (q.charts.smooth_inv i).contMDiffAt
    ((q.charts.p i).open_target.mem_nhds hy.2.1)
  have hh : ContMDiffAt IC IX ∞ ((q.charts.p i).symm ∘ forget p P.f) y := h₂.comp y hs
  rw [← snd_derivative (read_smooth P p hp t q i hy)]
  change realD F V (Prod.snd ∘ ((q.charts.p i).symm ∘ forget p P.f)) y v = _
  rw [snd_derivative hh,realD_comp y (h₂.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
  rfl


def transported (b : D) (x : D) : B :=
  let s := pointOf (D := D) P p t x
  realD B B ((chartAt B (P.f t.val.2))) (p s) (realD D B p s (baseAxis t.val.1 (axisCoord t.val.1 b) s))

omit [FiniteDimensional ℂ D] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℂ,D) 1 M] in
theorem transported_val (b : D) {r : F} (hr : r ∈ region (D := D) P p t O) :
    let s := pointOf (D := D) P p t r.1
    baseAxis (P.f t.val.2) (axisCoord (P.f t.val.2) (transported P p t b r.1)) (p s) =
      realD D B p s (baseAxis t.val.1 (axisCoord t.val.1 b) s) := by
  let _ := realBaseSmooth B S
  rw [axis_id]
  have h := (contMDiffOn_chart (I := IS) (x := P.f t.val.2) (n := ∞)).contMDiffAt
    (((chartAt B (P.f t.val.2))).open_source.mem_nhds hr.2.1)
  have g := (contMDiffOn_chart_symm (I := IS) (x := P.f t.val.2) (n := ∞)).contMDiffAt
    (((chartAt B (P.f t.val.2))).open_target.mem_nhds (((chartAt B (P.f t.val.2))).map_source hr.2.1))
  exact realD_left_inv ((chartAt B (P.f t.val.2))) hr.2.1 (h.mdifferentiableAt (by simp))
    (g.mdifferentiableAt (by simp)) _

theorem push_lifts (K : RealConnection B V P.f) (i : ι) {r : F} (hr : r ∈ region (D := D) P p t O) (b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    ((saturatedFamily P p t q hp).push (lifts (P := Q) (connection P p hp K) t.val.1) b i r).2 =
      (q.charts.push (lifts (P := P) K (P.f t.val.2)) (transported P p t b r.1) i
        (param P p t r)).2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let y := write (D := D) P p t q i r
  have hy : y ∈ imageRegion (D := D) P p t q i := (chart P p t q hp i).map_source hr
  let Z := baseAxis t.val.1 (axisCoord t.val.1 b)
  change (realD F F (readBack (D := D) P p t q i) y
    ((connection P p hp K).lift y (Z y.val.1))).2 = _
  refine (read_derivative P p hp t q i hy ((connection P p hp K).lift y (Z y.val.1))).trans ?_
  rw [connection_forget]
  have h₁ : y.val.1 = pointOf (D := D) P p t r.1 := congrArg Prod.fst (write_val (D := D) P p t q i hr)
  have h₂ : y.val.2 = q.charts.p i (param P p t r) := congrArg Prod.snd (write_val (D := D) P p t q i hr)
  rw [h₁,h₂]
  let x := q.charts.p i (param P p t r)
  change _ = (realD E E (q.charts.p i).symm x
    (K.lift x (baseAxis (P.f t.val.2) (axisCoord (P.f t.val.2)
      (transported P p t b r.1)) (P.f x)))).2
  rw [show P.f x = p (pointOf (D := D) P p t r.1) from (over_param (D := D) P p t q i hr).symm,
    transported_val P p t b hr]


theorem relative (K : RealConnection B V P.f) (h : q.charts.RelativeHol (lifts (P := P) K (P.f t.val.2))) :
    letI := atlas P p hp
    letI := manifold P p hp
    (saturatedFamily P p t q hp).RelativeHol (lifts (P := Q) (connection P p hp K) t.val.1) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro b i r hr
  have hl := h (transported P p t b r.1) i (param P p t r)
    (show r ∈ region (D := D) P p t O from hr).2.2
  have hm : Tendsto (fun z => (r.1,z)) (𝓝 r.2) (𝓝 r) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  apply hl.congr_of_eventuallyEq
  filter_upwards [hm.eventually ((region_open P p hp t O).eventually_mem hr)] with z hz
  exact push_lifts P p hp t q K i hz b


end PullFamily

end NonlinearBKNMorphism.Subfibrations.Cartesian

