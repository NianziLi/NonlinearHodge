import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCurves
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensityChern
import NonlinearBKNMorphism.Geometry.Correspondence.RicciLogJac

/-!
# Vertical Jacobian of a principal frame

The holomorphic multiplier in the anticanonical line is the inverse of
the vertical determinant of the evaluation map. Its weight identity is
a consequence of the prescribed relative metric on the fibers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
open private smooth_det from NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian
open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


/-- The velocity of a fiber curve evaluated in a principal frame. -/
def vertical (p : P.carrier) (y : Y) (a : E) :
    verticalSpace B E F.f (Q.q (p,y)) := by
  let f := fun t => Q.q (p,t)
  refine ⟨D E A f y a,?_⟩
  change D A B F.f (f y) (D E A f y a) = 0
  rw [← base]
  have hh : Q.f ∘ f = fun _ => π.proj p := funext fun t => Q.over p t
  have hf := (secondAxis ((Q.smoothQ (p,y)).mdifferentiableAt (by simp))).1
  have hm := mfderiv_comp y (((smooth_of_complex (holomorphic_smooth Q.holF)) (f y))
    |>.mdifferentiableAt (by simp)) hf
  rw [hh,mfderiv_const] at hm
  exact (DFunLike.congr_fun hm a).symm

/-- In a reduced principal frame the relative form is the given model form. -/
def Isometric (Ω : TwoForm E Y) : Prop :=
  ∀ (r : R) (y : Y) (a b : E), g.omegaRel.form (Q.q (i.inc r,y))
    (vertical Q base (i.inc r) y a) (vertical Q base (i.inc r) y b) = val Ω y ![a,b]

variable (j : X) (p : P.carrier) (y : Y)

def matrix (u : P.model × E) : E →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ B E).comp
    ((fderiv ℂ ((C.atPoint j).e ∘ plot Q p y) u).comp (ContinuousLinearMap.inr ℂ T E))

def det (u : P.model × E) : ℂ := LinearMap.det (matrix Q C j p y u).toLinearMap

include hd in
theorem coordinates (h : Q.q (p,y) ∈ (C.atPoint j).e.source) :
    ContDiffAt ℂ ∞ ((C.atPoint j).e ∘ plot Q p y) (chartAt T p p,chartAt E y y) := by
  have hc := holomorphic_smoothOn (C.atPoint j).e.open_source (g := (C.atPoint j).e)
    (fun _ hz => (chart_holomorphic C hd j hz).mdifferentiableWithinAt)
  have hm : plot Q p y (chartAt T p p,chartAt E y y) ∈ (C.atPoint j).e.source := by
    rwa [plot_center]
  exact contMDiffAt_iff_contDiffAt.mp ((hc.contMDiffAt
    ((C.atPoint j).e.open_source.mem_nhds hm)).comp _ (plot_smooth Q p y))

include hd in
theorem det_smooth (h : Q.q (p,y) ∈ (C.atPoint j).e.source) :
    ContDiffAt ℂ ∞ (det Q C j p y) (chartAt T p p,chartAt E y y) := by
  apply smooth_det
  intro b
  exact (((coordinates Q C hd j p y h).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0:T),b)))).snd

variable {u : P.model × E} {s : P.carrier}
  (ht : (chartAt P.model p).symm u.1 = s)
  (hz : u.2 ∈ (chartAt E y).target)
  (hx : Q.q (s,(chartAt E y).symm u.2) ∈ (C.atPoint j).e.source)
  (hc : DifferentiableAt ℂ ((C.atPoint j).e ∘ plot Q p y) u)

omit [IsManifold 𝓘(ℂ,E) 1 Y] in
include ht hc hz in
theorem matrix_frame (a : E) :
    matrix Q C j p y u a = (C.product hC j).frame hx
      (graph10 F _ (vertical Q base s ((chartAt E y).symm u.2)
        (D E E (chartAt E y).symm u.2 a))) := by
  let f := (C.atPoint j).e ∘ plot Q p y
  let t := fun z : E => (u.1,z)
  let q := fun z => Q.q (s,z)
  let χ := (chartAt E y).symm
  have eq : f ∘ t = (C.atPoint j).e ∘ q ∘ χ := by
    funext z
    simp only [Function.comp_apply,t,q,χ,f,plot,ht]
  have ht' := (hasFDerivAt_const (𝕜 := ℝ) (x := u.2) u.1).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) u.2)
  have hf : HasFDerivAt f ((fderiv ℂ f u).restrictScalars ℝ) (t u.2) :=
    hc.hasFDerivAt.restrictScalars ℝ
  have h := (hf.comp u.2 ht').fderiv
  rw [eq] at h
  have hχ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) χ u.2 :=
    (mdifferentiable_chart (I := 𝓘(ℝ,E)) y).symm.mdifferentiableAt hz
  have hq : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,A) q (χ u.2) :=
    (secondAxis ((Q.smoothQ (s,χ u.2)).mdifferentiableAt (by simp))).1
  have he := ((hC j).contMDiffAt ((C.atPoint j).e.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hd' := mfderiv_comp u.2 he (hq.comp u.2 hχ)
  rw [mfderiv_comp u.2 hq hχ,mfderiv_eq_fderiv] at hd'
  have hj := total_vertical C hC j hx (graph10 F _ (vertical Q base s (χ u.2)
    (D E E χ u.2 a)))
  rw [realRepresentative_graph10] at hj
  exact congrArg Prod.snd ((DFunLike.congr_fun h a).symm.trans
    ((DFunLike.congr_fun hd' a).trans hj))

variable {Ω : TwoForm E Y} (hΩ : Isometric Q i base g Ω)
    {r : R} (ht' : (chartAt P.model p).symm u.1 = i.inc r)
    (hx' : plot Q p y u ∈ (C.atPoint j).e.source)

/-- The model form read in an ordinary fiber chart. -/
def modelOmega (Ω : TwoForm E Y) (z : E) (a b : E) : ℝ :=
  let χ := (chartAt E y).symm
  val Ω (χ z) ![D E E χ z a,D E E χ z b]

omit [IsManifold 𝓘(ℂ,E) 1 Y] in
include ht' hx' hz hc hΩ in
theorem matrix_omega (a b : E) :
    omega (C.product hC j) g ((C.atPoint j).e (plot Q p y u))
      (matrix Q C j p y u a) (matrix Q C j p y u b) = modelOmega y Ω u.2 a b := by
  have he : plot Q p y u = Q.q (i.inc r,(chartAt E y).symm u.2) := by
    rw [plot,ht']
  have hm := he ▸ hx'
  rw [he,matrix_frame Q base C hC j p y ht' hz hm hc a,
    matrix_frame Q base C hC j p y ht' hz hm hc b]
  change omega (C.product hC j) g ((C.product hC j).c _) _ _ = _
  rw [omega_frame g _ hm,realRepresentative_graph10,realRepresentative_graph10]
  exact hΩ r _ _ _

omit [FiniteDimensional ℝ E] [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] in
theorem modelOmega_center (Ω : TwoForm E Y) (a b : E) :
    modelOmega y Ω (chartAt E y y) a b = val Ω y ![a,b] := by
  have hr (v : E) : D E E (chartAt E y).symm (chartAt E y y) v = v := by
    simpa only [Line.Atlas.chart_center] using Line.Atlas.chart_inverse y y
      (mem_chart_source E y) v
  simp only [modelOmega,hr,(chartAt E y).left_inv (mem_chart_source E y)]

variable (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])

include hd hp hΩ hC in
theorem det_nonzero (r : R) (h : Q.q (i.inc r,y) ∈ (C.atPoint j).e.source) :
    det Q C j (i.inc r) y (chartAt T (i.inc r) (i.inc r),chartAt E y y) ≠ 0 := by
  let u := (chartAt T (i.inc r) (i.inc r),chartAt E y y)
  let m := matrix Q C j (i.inc r) y u
  apply RicciGenerator.det_ne_zero
  intro a b he
  change m a = m b at he
  by_contra hn
  have h₀ : m (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hx : plot Q (i.inc r) y u ∈ (C.atPoint j).e.source := by
    rwa [show plot Q (i.inc r) y u = _ from plot_center Q (i.inc r) y]
  have h₁ := matrix_omega Q i base C hC g j (i.inc r) y (u := u)
    ((chartAt E y).map_source (mem_chart_source E y))
    ((coordinates Q C hd j (i.inc r) y h).differentiableAt (by simp)) hΩ
    ((chartAt T (i.inc r)).left_inv (mem_chart_source T (i.inc r))) hx
    (a-b) (Complex.I • (a-b))
  rw [modelOmega_center] at h₁
  have hpos := hp y (a-b) (sub_ne_zero.mpr hn)
  rw [← h₁,h₀] at hpos
  simp at hpos

end NonlinearBKNMorphism.Polarized.Principal
