import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric
import NonlinearBKNMorphism.Cohomology.Transgression.ChartDescent
import NonlinearBKNMorphism.Examples.EllipticSections.LocalProduct
import NonlinearBKNMorphism.Examples.EllipticSections.AffineSuspension

/-!
# Translation charts over an elliptic curve

A local product above the entire base chart and local fiber translations
give complex bundle trivializations, a smooth flat horizontal distribution
and a globally closed form with positive restriction.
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

section Smooth

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace A M]
    [TopologicalSpace N] [ChartedSpace B N] {f : M → N}

/-- Local version of `Suspension.real_smooth`. -/
theorem smooth_at [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,A) 1 M] [IsManifold 𝓘(ℂ,B) 1 N]
    {x : M} (h : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) f z) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f x := by
  let _ := FiniteDimensional.completeSpace ℂ B
  let e := chartAt A x
  let d := chartAt B (f x)
  have hx : e x ∈ e.target := e.map_source (mem_chart_source _ _)
  have hg : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (d ∘ f ∘ e.symm) z := by
    have h' : ∀ᶠ y in 𝓝 (e.symm (e x)),
        MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) f y ∧ f y ∈ d.source := by
      rw [e.left_inv (mem_chart_source _ _)]
      exact h.and (h.self_of_nhds.continuousAt.eventually
        (d.open_source.eventually_mem (mem_chart_source _ _)))
    filter_upwards [e.open_target.eventually_mem hx, (e.symm.continuousAt hx).eventually h']
      with z hz hz'
    have he : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,A) e.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,A)) x).symm.mdifferentiableAt hz
    have hd : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) d (f (e.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,B)) (f x)).mdifferentiableAt hz'.2
    exact mdifferentiableAt_iff_differentiableAt.mp (hd.comp z (hz'.1.comp z he))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hg
  have hg' : DifferentiableOn ℂ (d ∘ f ∘ e.symm) U :=
    fun y hy => (show DifferentiableAt ℂ (d ∘ f ∘ e.symm) y from hU hy).differentiableWithinAt
  have sm : ContDiffAt ℂ ∞ (d ∘ f ∘ e.symm) (e x) :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho hg').contDiffOn
      ho.uniqueDiffOn).contDiffAt (ho.mem_nhds hu)
  exact contMDiffAt_iff.mpr ⟨h.self_of_nhds.continuousAt,
    (sm.restrict_scalars ℝ).contDiffWithinAt⟩

theorem real_derivative {x : M} (hc : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) f x)
    (hr : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) f x) (v : A) :
    realD A B f x v = (show B from mfderiv 𝓘(ℂ,A) 𝓘(ℂ,B) f x v) := by
  have h' := ((mdifferentiableAt_iff f x).mp hc).2
  rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h'
  let k := (chartAt B (f x)) ∘ f ∘ (chartAt A x).symm
  have hk : DifferentiableAt ℂ k (chartAt A x x) := h'
  unfold realD mfderiv
  rw [ite_eq_left hr, ite_eq_left hc, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ k (chartAt A x x) v = fderiv ℂ k (chartAt A x x) v
  rw [(hk.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end Smooth


variable {S X Y : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The chart in the first coordinate is fixed by the base center.
The translated fiber charts have a common source and cover the fiber. -/
structure Frame (S X Y : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  f : X → S
  df : ∀ x, HasMFDerivAt K J f x (ContinuousLinearMap.fst ℂ ℂ ℂ)
  e : S → OpenPartialHomeomorph X (ℂ × Y)
  src : ∀ r, (e r).source = f ⁻¹' (chartAt ℂ r).source
  tgt : ∀ r, (e r).target = Prod.fst ⁻¹' (chartAt ℂ r).target
  base : ∀ r x, (e r x).1 = chartAt ℂ r (f x)
  direct : ∀ r x, x ∈ (e r).source → MDifferentiableAt K (ModelWithCorners.prod J J) (e r) x
  inverse : ∀ r p, HasMFDerivAt (ModelWithCorners.prod J J) K (e r).symm p (ContinuousLinearMap.id ℂ E)
  fiber : Y → OpenPartialHomeomorph ℂ Y
  domain : Set ℂ
  common : ∀ y, (fiber y).source = domain
  cover : ∀ y, y ∈ (fiber y).target
  fiberD : ∀ y z, HasMFDerivAt J J (fiber y) z (ContinuousLinearMap.id ℂ ℂ)
  fiberInv : ∀ y z, z ∈ (fiber y).target → MDifferentiableAt J J (fiber y).symm z

namespace Frame

variable (d : Frame S X Y)

def chart (r : S) (y : Y) : OpenPartialHomeomorph E X :=
  ((OpenPartialHomeomorph.refl ℂ).prod (d.fiber y)).trans (d.e r).symm

theorem chartD (r : S) (y : Y) (p : E) :
    HasMFDerivAt K K (d.chart r y) p (ContinuousLinearMap.id ℂ E) := by
  have h₁ : HasMFDerivAt K J Prod.fst p (ContinuousLinearMap.fst ℂ ℂ ℂ) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.hasMFDerivAt
  have h₂ : HasMFDerivAt K J Prod.snd p (ContinuousLinearMap.snd ℂ ℂ ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.hasMFDerivAt
  exact (d.inverse r _).comp p (h₁.prodMk ((d.fiberD y _).comp p h₂))



theorem chart_target (r : S) (y : Y) (x : X) :
    x ∈ (d.chart r y).target ↔ x ∈ (d.e r).source ∧ (d.e r x).2 ∈ (d.fiber y).target := by
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩

theorem chart_source (r : S) (y : Y) (p : E) :
    p ∈ (d.chart r y).source ↔ p.1 ∈ (chartAt ℂ r).target ∧ p.2 ∈ d.domain := by
  have he : (p.1,d.fiber y p.2) ∈ (d.e r).target ↔ p.1 ∈ (chartAt ℂ r).target := by
    rw [d.tgt]; rfl
  rw [← he, ← d.common y]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨mem_univ _,h.2⟩,h.1⟩⟩

theorem chart_first (r : S) (y : Y) (x : X) :
    ((d.chart r y).symm x).1 = chartAt ℂ r (d.f x) := d.base r x

theorem chart_inverse (r : S) (y : Y) (x : X) (hx : x ∈ (d.chart r y).target) :
    MDifferentiableAt K K (d.chart r y).symm x := by
  obtain ⟨h,hy⟩ := (d.chart_target r y x).mp hx
  have he := d.direct r x h
  exact he.fst.prodMk_space ((d.fiberInv y _ hy).comp x he.snd)

def trivial (r : S) : OpenPartialHomeomorph X (S × Y) :=
  (d.e r).trans ((chartAt ℂ r).symm.prod (OpenPartialHomeomorph.refl Y))

theorem trivial_src (r : S) : (d.trivial r).source = d.f ⁻¹' (chartAt ℂ r).source := by
  rw [← d.src]
  apply Set.ext
  intro x
  refine ⟨fun h => h.1,fun h => ⟨h,?_,mem_univ _⟩⟩
  change (d.e r x).1 ∈ (chartAt ℂ r).target
  rw [d.base]
  apply (chartAt ℂ r).map_source
  rw [d.src] at h
  exact h

theorem trivial_tgt (r : S) : (d.trivial r).target = (chartAt ℂ r).source ×ˢ univ := by
  ext p
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  change (chartAt ℂ r p.1,p.2) ∈ (d.e r).target
  rw [d.tgt]
  exact (chartAt ℂ r).map_source h.1

theorem trivial_base (r : S) (x : X) (hx : x ∈ (d.trivial r).source) :
    (d.trivial r x).1 = d.f x := by
  rw [d.trivial_src] at hx
  change (chartAt ℂ r).symm (d.e r x).1 = _
  rw [d.base]
  exact (chartAt ℂ r).left_inv hx

variable [IsManifold K 1 X]

theorem chart_smooth (r : S) (y : Y) : ContMDiff T T ∞ (d.chart r y) :=
  real_smooth (fun p => (d.chartD r y p).mdifferentiableAt)

theorem inverse_smooth (r : S) (y : Y) :
    ContMDiffOn T T ∞ (d.chart r y).symm (d.chart r y).target :=
  fun _ hx => (smooth_at (((d.chart r y).open_target.eventually_mem hx).mono
    (fun t h => d.chart_inverse r y t h))).contMDiffWithinAt



theorem real_chart (r : S) (y : Y) (p v : E) : realD E E (d.chart r y) p v = v := by
  have he := real_derivative (d.chartD r y p).mdifferentiableAt
    ((d.chart_smooth r y p).mdifferentiableAt (by simp)) v
  rw [(d.chartD r y p).mfderiv] at he
  exact he

theorem real_inverse (r : S) (y : Y) (x : X) (hx : x ∈ (d.chart r y).target)
    (v : E) : realD E E (d.chart r y).symm x v = v := by
  let c := d.chart r y
  have he : c ∘ c.symm =ᶠ[𝓝 x] id :=
    (c.open_target.eventually_mem hx).mono fun z hz => c.right_inv hz
  have hd := realD_congr (D := E) (A := E) he
  have h₁ : MDifferentiableAt T T c (c.symm x) :=
    (d.chart_smooth r y _).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt T T c.symm x :=
    ((d.inverse_smooth r y).contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [realD_comp x h₁ h₂] at hd
  calc
    _ = realD E E c (c.symm x) (realD E E c.symm x v) := (d.real_chart r y _ _).symm
    _ = realD E E (id : X → X) x v := DFunLike.congr_fun hd v
    _ = v := by rw [realD,mfderiv_id]; rfl

variable [IsManifold J 1 S] [IsManifold J 1 Y]

theorem local_trivial (r : S) :
    SmoothTrivialization (B := ℂ) (V := ℂ) d.f (chartAt ℂ r).source (d.trivial r) where
  open_base := (chartAt ℂ r).open_source
  source_eq := d.trivial_src r
  target_eq := d.trivial_tgt r
  over_base := d.trivial_base r
  forward_smooth s y := by
    intro x hx
    have hx' : x ∈ (d.trivial r).source := hx.1
    have het : ∀ᶠ z in 𝓝 x, z ∈ (d.trivial r).source ∧
        (d.trivial r z).1 ∈ (chartAt ℂ s).source ∧
        (d.trivial r z).2 ∈ (chartAt ℂ y).source :=
      ((d.trivial r).open_source.eventually_mem hx').and
        (((d.trivial r).continuousAt hx').eventually
          (((chartAt ℂ s).open_source.prod (chartAt ℂ y).open_source).eventually_mem hx.2))
    apply ContMDiffAt.contMDiffWithinAt
    apply smooth_at
    filter_upwards [het] with z hz
    have hz' : z ∈ (d.e r).source := hz.1.1
    have h₁ : MDifferentiableAt K J (fun t => (d.trivial r t).1) z :=
      ((mdifferentiable_chart (I := J) r).symm.mdifferentiableAt
        (show (d.e r z).1 ∈ (chartAt ℂ r).target from hz.1.2.1)).comp z
        (f := fun t => (d.e r t).1)
        (d.direct r z hz').fst
    have h₂ : MDifferentiableAt K J (fun t => (d.trivial r t).2) z :=
      (d.direct r z hz').snd
    exact (((mdifferentiable_chart (I := J) s).mdifferentiableAt hz.2.1).comp z h₁).prodMk_space
      (((mdifferentiable_chart (I := J) y).mdifferentiableAt hz.2.2).comp z h₂)
  inverse_smooth s y := by
    intro w hw
    let a := chartAt ℂ s
    let b := chartAt ℂ y
    have het : ∀ᶠ z in 𝓝 w, z.1 ∈ a.target ∧ z.2 ∈ b.target ∧
        a.symm z.1 ∈ (chartAt ℂ r).source :=
      by
        have h₁ : ContinuousAt (fun p : E => a.symm p.1) w :=
          (a.symm.continuousAt hw.1).comp continuous_fst.continuousAt
        exact (continuous_fst.continuousAt.eventually (a.open_target.eventually_mem hw.1)).and
          ((continuous_snd.continuousAt.eventually (b.open_target.eventually_mem hw.2.1)).and
            (h₁.eventually ((chartAt ℂ r).open_source.eventually_mem hw.2.2.1.1)))
    apply ContMDiffAt.contMDiffWithinAt
    apply smooth_at
    filter_upwards [het] with z hz
    have h₁ : MDifferentiableAt K J Prod.fst z :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have h₂ : MDifferentiableAt K J Prod.snd z :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have h₃ := ((mdifferentiable_chart (I := J) s).symm.mdifferentiableAt hz.1).comp z h₁
    have h₄ := ((mdifferentiable_chart (I := J) y).symm.mdifferentiableAt hz.2.1).comp z h₂
    have h₅ := ((mdifferentiable_chart (I := J) r).mdifferentiableAt hz.2.2).comp z h₃
    exact (d.inverse r _).mdifferentiableAt.comp z (h₅.prodMk h₄)

variable [Nonempty Y]

omit [IsManifold K 1 X] [IsManifold J 1 S] [IsManifold J 1 Y] in
theorem onto : Function.Surjective d.f := by
  intro s
  let y : Y := Classical.arbitrary _
  have hs : (s,y) ∈ (d.trivial s).target := by
    rw [d.trivial_tgt]
    exact ⟨mem_chart_source _ _,mem_univ _⟩
  exact ⟨_,(d.trivial_base s _ ((d.trivial s).map_target hs)).symm.trans
    (congrArg Prod.fst ((d.trivial s).right_inv hs))⟩

variable [IsManifold T ∞ X] [IsManifold R ∞ Y] [IsManifold R ∞ S]
    [T2Space X] [SecondCountableTopology X] [T2Space S] [SecondCountableTopology S]
    [T2Space Y] [SecondCountableTopology Y]

def bundle : ComplexFiberBundleOver ℂ ℂ X S Y :=
  HolomorphicSubmersion.bundle d.f (fun x => (d.df x).mdifferentiableAt)
    d.onto (real_smooth (fun x => (d.df x).mdifferentiableAt))
    (fun s => ⟨_,_,mem_chart_source _ _,d.local_trivial s⟩)

theorem projectionD (x : X) (v : E) : realD E ℂ d.bundle.f x v = v.1 := by
  have he := real_derivative (d.df x).mdifferentiableAt
    ((d.bundle.smooth x).mdifferentiableAt (by simp)) v
  rw [(d.df x).mfderiv] at he
  exact he

def horizontal : Horizontal d.bundle where
  lift _ := LinearMap.inl ℝ ℂ ℂ
  base x b := d.projectionD x (b,0)


def adapted (r : S) (x : X) (h : d.bundle.f x ∈ (chartAt ℂ r).source) :
    AdaptedSmooth d.bundle x r where
  a := (d.chart r (d.e r x).2).symm
  mem := (d.chart_target _ _ _).mpr ⟨by rw [d.src]; exact h,d.cover _⟩
  «over» z hz := by
    refine ⟨?_,d.chart_first r _ z⟩
    have he := ((d.chart_target r (d.e r x).2 z).mp hz).1
    rw [d.src] at he
    exact he
  forward := d.inverse_smooth _ _
  backward := (d.chart_smooth _ _).contMDiffOn

theorem constant_lifts : HasConstantLifts d.horizontal := by
  intro r x hx
  let c := d.adapted r x hx
  refine ⟨c,?_⟩
  intro z hz v
  let k := chartAt ℂ r
  let p := ContinuousLinearMap.fst ℝ ℂ ℂ
  have he : p ∘ c.a =ᶠ[𝓝 z] k ∘ d.bundle.f :=
    (c.a.open_source.eventually_mem hz).mono fun w hw => (c.over w hw).2
  have hp : MDifferentiableAt T R p (c.a z) :=
    mdifferentiableAt_iff_differentiableAt.mpr p.differentiableAt
  have hk : MDifferentiableAt R R k (d.bundle.f z) :=
    (mdifferentiable_chart (I := R) r).mdifferentiableAt (c.over z hz).1
  have hd := realD_congr (D := E) (A := ℂ) he
  rw [realD_comp z hp ((c.forward.contMDiffAt (c.a.open_source.mem_nhds hz)).mdifferentiableAt
    (by simp)), realD_comp z hk (d.bundle.smooth.mdifferentiable (by simp) z),
    realD_model, p.hasFDerivAt.fderiv] at hd
  have h₁ : (realD E E c.a z (v,0)).1 =
      realD ℂ ℂ k (d.bundle.f z) (realD E ℂ d.bundle.f z (v,0)) :=
    DFunLike.congr_fun hd (v,0)
  rw [d.projectionD] at h₁
  have h₂ : realD E E c.a z (v,0) = (v,0) := d.real_inverse r _ z hz _
  have h₃ : (realD E E c.a z (v,0)).2 = 0 := congrArg Prod.snd h₂
  exact Prod.ext h₁ h₃

def connection : RealConnection ℂ ℂ d.bundle.f := d.constant_lifts.connection

theorem flat : FlatConnection (P := d.bundle) d.connection := d.constant_lifts.flat

end Frame

end NonlinearBKNMorphism.Examples.EllipticSections.TranslationFrame
