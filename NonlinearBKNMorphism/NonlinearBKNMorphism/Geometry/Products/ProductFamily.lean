import NonlinearBKNMorphism.Geometry.Products.ProductTotal
import NonlinearBKNMorphism.Geometry.Correspondence.RelativeBrackets

/-!
# Fiberwise holomorphic charts on a fiber product

The families on both factors have centered base coordinates, so their
charts can be paired on the locus of common base coordinates. The resulting
family is saturated. Its fiber coordinates give the componentwise formula
for the horizontal lifts of every product connection.
-/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

attribute [local instance] productComplexBaseSmooth
attribute [local instance low] chartsProdFiber smoothProdFiber

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance productFamilyRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000

open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q
local notation "L" => productConnection P Q H G

open Set TopologicalSpace Coupling.LocalField
open Graphs.Hamiltonian.GeometricData (lifts)
open Coupling.Global (baseAxis)

namespace ProductFamily
universe j k

variable {H G} (t : FiberProduct P Q) {O : Opens (B × V)} {N : Opens (B × W)}
  {ι : Type j} {κ : Type k}
  (c : AdaptedCoordinates (P := P) H t.val.1 O ι)
  (d : AdaptedCoordinates (P := Q) G t.val.2 N κ)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
local notation "IR" => 𝓘(ℝ,E)

def first : E →L[ℝ] B × V where
  toFun r := (r.1,r.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.fst

def second : E →L[ℝ] B × W where
  toFun r := (r.1,r.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk continuous_snd.snd

def region (O : Opens (B × V)) (N : Opens (B × W)) : Opens E :=
  ⟨{r | first r ∈ O ∧ second r ∈ N},
    (O.isOpen.preimage first.continuous).inter (N.isOpen.preimage second.continuous)⟩

private theorem axis_id {A M : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [TopologicalSpace M] [ChartedSpace A M] [IsManifold 𝓘(ℂ,A) 1 M]
    (s : M) (b : A) : axisCoord s b = b :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,A)) (x := s)) b

theorem agree (i : ι × κ) {r : E} (hr : r ∈ region O N) :
    P.f (c.charts.p i.1 (first r)) = Q.f (d.charts.p i.2 (second r)) := by
  have h := d.region _ (d.charts.covers i.2 hr.2)
  rw [← t.property] at h
  apply (chartAt B (P.f t.val.1)).injOn (c.region _ (c.charts.covers i.1 hr.1)) h
  rw [c.adapt i.1 _ hr.1,t.property,d.adapt i.2 _ hr.2]
  rfl

open Classical in
def write (i : ι × κ) (r : E) : R :=
  if hr : r ∈ region O N then
    ⟨(c.charts.p i.1 (first r),d.charts.p i.2 (second r)),agree P Q t c d i hr⟩
  else t

theorem write_val (i : ι × κ) {r : E} (hr : r ∈ region O N) :
    (write P Q t c d i r).val =
      (c.charts.p i.1 (first r),d.charts.p i.2 (second r)) := by
  simp [write,hr]

def readBack (i : ι × κ) (y : R) : E :=
  let a := (c.charts.p i.1).symm y.val.1
  let b := (d.charts.p i.2).symm y.val.2
  (a.1,a.2,b.2)

def imageRegion (i : ι × κ) : Set R :=
  {y | (y.val.1 ∈ (c.charts.p i.1).target ∧ (c.charts.p i.1).symm y.val.1 ∈ O) ∧
    (y.val.2 ∈ (d.charts.p i.2).target ∧ (d.charts.p i.2).symm y.val.2 ∈ N)}

theorem read_second (i : ι × κ) {y : R} (hy : y ∈ imageRegion P Q t c d i) :
    second (readBack P Q t c d i y) = (d.charts.p i.2).symm y.val.2 := by
  refine Prod.ext ?_ rfl
  have a := c.adapt i.1 _ hy.1.2
  have b := d.adapt i.2 _ hy.2.2
  rw [(c.charts.p i.1).right_inv hy.1.1,axis_id,y.property,t.property] at a
  rw [(d.charts.p i.2).right_inv hy.2.1,axis_id] at b
  exact add_left_cancel (a.symm.trans b)

theorem maps_read (i : ι × κ) {y : R} (hy : y ∈ imageRegion P Q t c d i) :
    readBack P Q t c d i y ∈ region O N := by
  refine ⟨hy.1.2,?_⟩
  rw [read_second P Q t c d i hy]
  exact hy.2.2

private theorem range_open (i : ι × κ) : IsOpen (imageRegion P Q t c d i) := by
  exact (((c.charts.p i.1).symm.isOpen_inter_preimage O.isOpen).preimage
    continuous_subtype_val.fst).inter
      (((d.charts.p i.2).symm.isOpen_inter_preimage N.isOpen).preimage continuous_subtype_val.snd)

private theorem write_smooth (i : ι × κ) {r : E} (hr : r ∈ region O N) :
    letI := fiberAtlas (smoothPair P Q)
    ContMDiffAt IR IR ∞ (write P Q t c d i) r := by
  let _ := fiberAtlas (smoothPair P Q)
  have h₁ : ContMDiffAt IR IX ∞ first r :=
    contMDiffAt_iff_contDiffAt.mpr (first (B := B) (V := V) (W := W)).contDiff.contDiffAt
  have h₂ : ContMDiffAt IR IZ ∞ second r :=
    contMDiffAt_iff_contDiffAt.mpr (second (B := B) (V := V) (W := W)).contDiff.contDiffAt
  have hs : ContMDiffAt IR ((IX).prod IZ) ∞ (Subtype.val ∘ write P Q t c d i) r := by
    apply (((c.charts.forward hr.1 i.1).comp r h₁).prodMk
      ((d.charts.forward hr.2 i.2).comp r h₂)).congr_of_eventuallyEq
    filter_upwards [(region O N).isOpen.eventually_mem hr] with y hy
    exact write_val P Q t c d i hy
  rw [contMDiffAt_iff_target]
  refine ⟨tendsto_subtype_rng.mpr hs.continuousAt,?_⟩
  obtain ⟨g,hg,he⟩ := (product_smooth P Q).read (write P Q t c d i r)
  change ContMDiffAt IR IR ∞ (chartAt E (write P Q t c d i r) ∘ write P Q t c d i) r
  rw [he]
  exact hg.comp (f := Subtype.val ∘ write P Q t c d i) r hs

private theorem read_smooth (i : ι × κ) {y : R} (hy : y ∈ imageRegion P Q t c d i) :
    letI := fiberAtlas (smoothPair P Q)
    ContMDiffAt IR IR ∞ (readBack P Q t c d i) y := by
  let _ := fiberAtlas (smoothPair P Q)
  have hs := product_smooth P Q
  have ha := (c.charts.smooth_inv i.1).contMDiffAt
    ((c.charts.p i.1).open_target.mem_nhds hy.1.1)
  have hb := (d.charts.smooth_inv i.2).contMDiffAt
    ((d.charts.p i.2).open_target.mem_nhds hy.2.1)
  let f (a : (B × V) × (B × W)) : E := (a.1.1,a.1.2,a.2.2)
  have hf : ContMDiff 𝓘(ℝ,(B × V) × (B × W)) IR ∞ f := by
    rw [contMDiff_iff_contDiff]
    unfold f
    fun_prop
  exact (hf _).comp y ((ha.comp (f := «over» P.f Q.f) y (hs.left y)).prodMk_space
    (hb.comp (f := forget P.f Q.f) y (hs.right y)))

def chart (i : ι × κ) : OpenPartialHomeomorph E R where
  toFun := write P Q t c d i
  invFun := readBack P Q t c d i
  source := region O N
  target := imageRegion P Q t c d i
  map_source' r hr := by
    change write P Q t c d i r ∈ imageRegion P Q t c d i
    simp only [imageRegion,mem_ofPred_eq,write_val P Q t c d i hr]
    have ha := c.charts.mem i.1 (show r ∈ region O N from hr).1
    have hb := d.charts.mem i.2 (show r ∈ region O N from hr).2
    rw [(c.charts.p i.1).left_inv ha,(d.charts.p i.2).left_inv hb]
    exact ⟨⟨(c.charts.p i.1).map_source ha,hr.1⟩,⟨(d.charts.p i.2).map_source hb,hr.2⟩⟩
  map_target' _ hy := maps_read P Q t c d i hy
  left_inv' r hr := by
    unfold readBack
    rw [write_val P Q t c d i hr]
    have ha := c.charts.mem i.1 (show r ∈ region O N from hr).1
    have hb := d.charts.mem i.2 (show r ∈ region O N from hr).2
    dsimp only
    rw [(c.charts.p i.1).left_inv ha,(d.charts.p i.2).left_inv hb]
    rfl
  right_inv' y hy := by
    apply Subtype.ext
    change (write P Q t c d i (readBack P Q t c d i y)).val = y.val
    rw [write_val P Q t c d i (maps_read P Q t c d i hy),read_second P Q t c d i hy]
    exact Prod.ext ((c.charts.p i.1).right_inv hy.1.1) ((d.charts.p i.2).right_inv hy.2.1)
  open_source := (region O N).isOpen
  open_target := range_open P Q t c d i
  continuousOn_toFun := by
    let _ := fiberAtlas (smoothPair P Q)
    exact fun _ hr => (write_smooth P Q t c d i hr).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    let _ := fiberAtlas (smoothPair P Q)
    exact fun _ hy => (read_smooth P Q t c d i hy).continuousAt.continuousWithinAt

def saturatedFamily :
    letI := fiberAtlas (smoothPair P Q)
    ChartFamily E R (region O N) (ι × κ) := by
  let _ := fiberAtlas (smoothPair P Q)
  exact
    { p := chart P Q t c d
      mem := fun _ => Set.Subset.rfl
      smooth := fun i _ hr => (write_smooth P Q t c d i hr).contMDiffWithinAt
      smooth_inv := fun i _ hy => (read_smooth P Q t c d i hy).contMDiffWithinAt }

theorem family_covers (y : R) :
    letI := fiberAtlas (smoothPair P Q)
    (saturatedFamily P Q t c d).Covers y ↔ c.charts.Covers y.val.1 ∧ d.charts.Covers y.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  constructor
  · rintro ⟨i,r,hr,rfl⟩
    change c.charts.Covers (write P Q t c d i r).val.1 ∧
      d.charts.Covers (write P Q t c d i r).val.2
    rw [write_val P Q t c d i hr]
    exact ⟨⟨i.1,_,hr.1,rfl⟩,⟨i.2,_,hr.2,rfl⟩⟩
  · rintro ⟨⟨i,r,hr,he⟩,⟨j,s,hs,hf⟩⟩
    have hy : y ∈ imageRegion P Q t c d (i,j) := by
      simp only [imageRegion,mem_ofPred_eq,← he,← hf]
      rw [(c.charts.p i).left_inv (c.charts.mem i hr),(d.charts.p j).left_inv (d.charts.mem j hs)]
      exact ⟨⟨(c.charts.p i).map_source (c.charts.mem i hr),hr⟩,
        ⟨(d.charts.p j).map_source (d.charts.mem j hs),hs⟩⟩
    exact ⟨(i,j),readBack P Q t c d (i,j) y,maps_read P Q t c d (i,j) hy,
      (chart P Q t c d (i,j)).right_inv hy⟩

theorem family_adapt (i : ι × κ) (r : E) (hr : r ∈ region O N) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (chartAt B (P.f t.val.1)) ((T).f ((saturatedFamily P Q t c d).p i r)) =
      (chartAt B (P.f t.val.1)) (P.f t.val.1) + axisCoord (P.f t.val.1) r.1 := by
  change (chartAt B (P.f t.val.1)) (P.f (write P Q t c d i r).val.1) = _
  rw [write_val P Q t c d i hr]
  exact c.adapt i.1 (first r) hr.1

/-- Derivatives of the paired coordinates under both projections. -/
theorem write_derivative (i : ι × κ) {r : E} (hr : r ∈ region O N) (v : E) :
    letI := fiberAtlas (smoothPair P Q)
    let a := write P Q t c d i
    realD E (B × V) («over» P.f Q.f) (a r) (realD E E a r v) =
      realD (B × V) (B × V) (c.charts.p i.1) (first r) (first v) ∧
    realD E (B × W) (forget P.f Q.f) (a r) (realD E E a r v) =
      realD (B × W) (B × W) (d.charts.p i.2) (second r) (second v) := by
  let _ := fiberAtlas (smoothPair P Q)
  let a := write P Q t c d i
  have ha : MDifferentiableAt IR IR a r :=
    (write_smooth P Q t c d i hr).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt IR IX first r :=
    mdifferentiableAt_iff_differentiableAt.mpr (first (B := B) (V := V) (W := W)).differentiableAt
  have hv : MDifferentiableAt IR IZ second r :=
    mdifferentiableAt_iff_differentiableAt.mpr (second (B := B) (V := V) (W := W)).differentiableAt
  have hs := product_smooth P Q
  have h₁ : «over» P.f Q.f ∘ a =ᶠ[𝓝 r] (c.charts.p i.1) ∘ first := by
    filter_upwards [(region O N).isOpen.eventually_mem hr] with y hy
    exact congrArg Prod.fst (write_val P Q t c d i hy)
  have h₂ : forget P.f Q.f ∘ a =ᶠ[𝓝 r] (d.charts.p i.2) ∘ second := by
    filter_upwards [(region O N).isOpen.eventually_mem hr] with y hy
    exact congrArg Prod.snd (write_val P Q t c d i hy)
  have d₁ := realD_congr (D := E) (A := B × V) h₁
  have d₂ := realD_congr (D := E) (A := B × W) h₂
  rw [realD_comp _ ((hs.left _).mdifferentiableAt (by simp)) ha,
    realD_comp _ ((c.charts.forward hr.1 i.1).mdifferentiableAt (by simp)) hu,
    realD_model,ContinuousLinearMap.fderiv] at d₁
  rw [realD_comp _ ((hs.right _).mdifferentiableAt (by simp)) ha,
    realD_comp _ ((d.charts.forward hr.2 i.2).mdifferentiableAt (by simp)) hv,
    realD_model,ContinuousLinearMap.fderiv] at d₂
  exact ⟨DFunLike.congr_fun d₁ v,DFunLike.congr_fun d₂ v⟩

theorem family_hol (i : ι × κ) (r : E) (hr : r ∈ region O N) (v : V × W) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    let a := write P Q t c d i
    realD E E a r (0,Complex.I • v) = (Graphs.inducedJ T L).J (a r) (realD E E a r (0,v)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let a := write P Q t c d i
  let y := a r
  let I := Graphs.inducedJ P H
  let J := Graphs.inducedJ Q G
  let l (w : V × W) := realD E E a r (0,w)
  have h : (Graphs.inducedJ T L).J y (l v) = (productJ P Q I J).J y (l v) :=
    (Graphs.inducedJ_unique T L (totalJ P Q I J) (totalJ_horizontal P Q H G) y _).symm
  change l (Complex.I • v) = _
  apply (tangentEquiv P Q y).injective
  erw [h, productJ_val]
  apply Subtype.ext
  apply Prod.ext
  · change realD E (B × V) («over» P.f Q.f) y (l (Complex.I • v)) =
      I.J y.val.1 (realD E (B × V) («over» P.f Q.f) y (l v))
    have e : y.val.1 = c.charts.p i.1 (first r) := congrArg Prod.fst (write_val P Q t c d i hr)
    erw [(write_derivative P Q t c d i hr _).1,(write_derivative P Q t c d i hr _).1,e]
    exact c.hol i.1 _ hr.1 v.1
  · change realD E (B × W) (forget P.f Q.f) y (l (Complex.I • v)) =
      J.J y.val.2 (realD E (B × W) (forget P.f Q.f) y (l v))
    have e : y.val.2 = d.charts.p i.2 (second r) := congrArg Prod.snd (write_val P Q t c d i hr)
    erw [(write_derivative P Q t c d i hr _).2,(write_derivative P Q t c d i hr _).2,e]
    exact d.hol i.2 _ hr.2 v.2

/-- The coordinates induced by two saturated families are still saturated. -/
def adapted :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    AdaptedCoordinates (P := T) L t (region O N) (ι × κ) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  refine ⟨saturatedFamily P Q t c d,?_,?_,?_,family_adapt P Q t c d, family_hol P Q t c d⟩
  · exact (family_covers P Q t c d t).mpr ⟨c.center,d.center⟩
  · exact fun y hy => c.region _ ((family_covers P Q t c d y).mp hy).1
  · intro y hy z hz
    obtain ⟨hy₁,hy₂⟩ := (family_covers P Q t c d y).mp hy
    change P.f z.val.1 = P.f y.val.1 at hz
    exact (family_covers P Q t c d z).mpr
      ⟨c.saturated _ hy₁ z.val.1 hz,d.saturated _ hy₂ z.val.2 (by rw [← z.property,hz,y.property])⟩

theorem read_derivative (i : ι × κ) {y : R} (hy : y ∈ imageRegion P Q t c d i) (v : E) :
    letI := fiberAtlas (smoothPair P Q)
    (realD E E (readBack P Q t c d i) y v).2 =
      ((realD (B × V) (B × V) (c.charts.p i.1).symm y.val.1 (realD E (B × V) («over» P.f Q.f) y v)).2,
       (realD (B × W) (B × W) (d.charts.p i.2).symm y.val.2 (realD E (B × W) (forget P.f Q.f) y v)).2) := by
  let _ := fiberAtlas (smoothPair P Q)
  have hs := product_smooth P Q
  let a := readBack P Q t c d i
  have ha : MDifferentiableAt IR IR a y :=
    (read_smooth P Q t c d i hy).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt IR IX first (a y) :=
    mdifferentiableAt_iff_differentiableAt.mpr (first (B := B) (V := V) (W := W)).differentiableAt
  have hv : MDifferentiableAt IR IZ second (a y) :=
    mdifferentiableAt_iff_differentiableAt.mpr (second (B := B) (V := V) (W := W)).differentiableAt
  have hb := (c.charts.smooth_inv i.1).contMDiffAt
    ((c.charts.p i.1).open_target.mem_nhds hy.1.1)
  have hc := (d.charts.smooth_inv i.2).contMDiffAt
    ((d.charts.p i.2).open_target.mem_nhds hy.2.1)
  have h₁ : first ∘ a =ᶠ[𝓝 y] (c.charts.p i.1).symm ∘ «over» P.f Q.f := EventuallyEq.rfl
  have h₂ : second ∘ a =ᶠ[𝓝 y] (d.charts.p i.2).symm ∘ forget P.f Q.f := by
    filter_upwards [(range_open P Q t c d i).eventually_mem hy] with x hx
    exact read_second P Q t c d i hx
  have d₁ := realD_congr (D := E) (A := B × V) h₁
  have d₂ := realD_congr (D := E) (A := B × W) h₂
  rw [realD_comp _ hu ha,realD_model,ContinuousLinearMap.fderiv,
    realD_comp y (hb.mdifferentiableAt (by simp)) ((hs.left y).mdifferentiableAt (by simp))] at d₁
  rw [realD_comp _ hv ha,realD_model,ContinuousLinearMap.fderiv,
    realD_comp y (hc.mdifferentiableAt (by simp)) ((hs.right y).mdifferentiableAt (by simp))] at d₂
  have e₁ := congrArg Prod.snd (DFunLike.congr_fun d₁ v)
  have e₂ := congrArg Prod.snd (DFunLike.congr_fun d₂ v)
  exact Prod.ext e₁ e₂

/-- Fiber components of lifted axes are precisely the pairs of the original
components, even for a different choice of connection on each factor. -/
theorem push_lifts (K : RealConnection B V P.f) (A : RealConnection B W Q.f)
    (i : ι × κ) {r : E} (hr : r ∈ region O N) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ((saturatedFamily P Q t c d).push
      (lifts (P := T) (productConnection P Q K A) (P.f t.val.1)) b i r).2 =
      ((c.charts.push (lifts (P := P) K (P.f t.val.1)) b i.1 (first r)).2,
       (d.charts.push (lifts (P := Q) A (Q.f t.val.2)) b i.2 (second r)).2) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let y := write P Q t c d i r
  have hy : y ∈ imageRegion P Q t c d i := (chart P Q t c d i).map_source hr
  let w := baseAxis (P.f t.val.1) (axisCoord (P.f t.val.1) b) (P.f y.val.1)
  let l := productLift P Q y (realHorizontal P K) (realHorizontal Q A)
  change (realD E E (readBack P Q t c d i) y (l w)).2 = _
  refine (read_derivative P Q t c d i hy (l w)).trans ?_
  unfold l
  erw [lift_first,lift_second]
  have h₁ : y.val.1 = c.charts.p i.1 (first r) := congrArg Prod.fst (write_val P Q t c d i hr)
  have h₂ : y.val.2 = d.charts.p i.2 (second r) := congrArg Prod.snd (write_val P Q t c d i hr)
  apply Prod.ext
  · dsimp only [w]
    rw [h₁]
    rfl
  · dsimp only [w]
    rw [y.property,t.property,h₂]
    rfl

theorem relative (K : RealConnection B V P.f) (A : RealConnection B W Q.f)
    (h : c.charts.RelativeHol (lifts (P := P) K (P.f t.val.1)))
    (k : d.charts.RelativeHol (lifts (P := Q) A (Q.f t.val.2))) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (saturatedFamily P Q t c d).RelativeHol
      (lifts (P := T) (productConnection P Q K A) (P.f t.val.1)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro b i r hr
  have hl := h b i.1 (first r) (show r ∈ region O N from hr).1
  have hn := k b i.2 (second r) (show r ∈ region O N from hr).2
  have hm : Tendsto (fun z => (r.1,z)) (𝓝 r.2) (𝓝 r) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  apply ((hl.comp r.2 differentiableAt_fst).prodMk
    (hn.comp r.2 differentiableAt_snd)).congr_of_eventuallyEq
  filter_upwards [hm.eventually ((region O N).isOpen.eventually_mem hr)] with z hz
  exact push_lifts P Q t c d K A i hz b

end ProductFamily
end
end NonlinearBKNMorphism.Products
