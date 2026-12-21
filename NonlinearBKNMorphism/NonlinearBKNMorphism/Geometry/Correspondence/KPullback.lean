import NonlinearBKNMorphism.Geometry.Correspondence.SectionAlpha

/-!
# The global moment one-form and its pullback

The total-space form is evaluated on the real field θbar − θ along the
whole fiber. We compute its pullback and exterior derivative on the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner MeasureTheory

local instance kFormRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance kFormReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
open SmoothMorphism Transgression Filter

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E J : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (J x))
    (u : SmoothSection B V P.f)
    {m : FiberComoment B V P.f}
    (ρ : FiberAction c m)
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

open GeometricData

def kField (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (r : B) (x : X) : TangentSpace IX x :=
  (realVertical P x (θbar x (baseBar r) - θ.field x r)).val

def totalAlpha (x : X) : B × V →L[ℝ] ℝ :=
  (-(obs c x + obs c x)).comp (Global.D (B × V) B P.f x)

private theorem kField_eq (x : X) (r : B) :
    kField θ θbar r x =
      -((realVertical P x ((c x).ev ((c x).U r).val)).val +
        (realVertical P x ((c x).ev ((c x).U r).val)).val) := by
  have he : θbar x (baseBar r) - θ.field x r =
      -((c x).ev ((c x).U r).val + (c x).ev ((c x).U r).val) := by
    rw [(c x).field,(c x).conjugate_field,(c x).adapted,(c x).conjugate]
    simp only [map_add,map_neg]
    abel
  simp only [kField,he,realVertical,Submodule.coe_neg,Submodule.coe_add,vr_neg,vr_add]

include ρ in
theorem kField_moment (x : X) (r : B) :
    FiberComoment.along P.f (kField θ θbar r) (P.f x) ∈ m.space (P.f x) ∧
    m.value (kField θ θbar r) x = -(obs c x r + obs c x r) := by
  let z := (c x).U r
  let a := FiberComoment.along P.f (ρ.field x z.val) (P.f x)
  have ha : a ∈ m.space (P.f x) := ρ.member x _ z.property
  have he : FiberComoment.along P.f (kField θ θbar r) (P.f x) = -(a + a) := by
    funext y
    have h := (ρ.higgs x r y.val y.property).eq_of_nhds
    unfold generator at h
    rw [y.property,center_axis] at h
    change kField θ θbar r y.val = -(ρ.field x z.val y.val + ρ.field x z.val y.val)
    rw [kField_eq c,show ρ.field x z.val y.val = _ from h]
  have hk : FiberComoment.along P.f (kField θ θbar r) (P.f x) ∈ m.space (P.f x) := by
    rw [he]
    exact (m.space _).neg_mem ((m.space _).add_mem ha ha)
  have hμ : obs c x r = m.μ x ⟨a,ha⟩ := by
    rw [obs_eq,(c x).mu_on _ ((c x).inclusion z.property)]
    exact ρ.comoment x _ z.property
  refine ⟨hk,?_⟩
  rw [FiberComoment.value_eq _ _ hk,hμ,← map_add,← map_neg]
  exact congrArg (m.μ x) (Subtype.ext he)

include ρ in
theorem totalAlpha_moment (x : X) (v : B × V) :
    totalAlpha c x v = m.value (kField θ θbar (Global.D (B × V) B P.f x v)) x :=
  (kField_moment c ρ x _).2.symm

theorem sectionAlpha_pull :
    (fun s => (totalAlpha c (u.map s)).comp (Global.D B (B × V) u.map s)) = sectionAlpha c u := by
  funext s
  apply ContinuousLinearMap.ext
  intro b
  change (-(obs c (u.map s) + obs c (u.map s))) (bundleD P.f (u.map s) (du u s b)) = _
  rw [du_right u P.smooth]
  rfl

include ρ hs law in
theorem totalAlpha_primitive :
    PrimitiveOf (totalAlpha c) (derivativeOne (totalAlpha c)) := by
  apply primitiveOf_center
  intro x
  let e := chartAt B (P.f x)
  let p := (chartAt (B × V) x).symm
  let y := chartAt (B × V) x x
  let t := e ∘ P.f ∘ p
  have hy : y ∈ (chartAt (B × V) x).target := (chartAt (B × V) x).map_source (mem_chart_source _ _)
  have h₁ : p y = x := (chartAt (B × V) x).left_inv (mem_chart_source _ _)
  have hp : ContMDiffAt IX IX ∞ p y := (contMDiffOn_chart_symm (x := x)).contMDiffAt
    ((chartAt (B × V) x).open_target.mem_nhds hy)
  have hq : ContMDiffAt IX IB ∞ (P.f ∘ p) y := (P.smooth _).comp y hp
  have he : P.f (p y) ∈ e.source := by rw [h₁]; exact mem_chart_source _ _
  have ht : ContDiffAt ℝ ∞ t y :=
    (((contMDiffOn_chart (x := P.f x) (I := IB) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds he)).comp y hq).contDiffAt
  have h := ((ρ.regular hs law (P.f x) _ he).comp y hp).contDiffAt
  apply ((h.add h).neg.clm_comp (ht.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he),
    (chartAt (B × V) x).open_target.mem_nhds hy] with z hz hzy
  have hz' : P.f (p z) ∈ e.source := hz
  have hp' : MDifferentiableAt IX IX p z :=
    ((contMDiffOn_chart_symm (x := x) (n := ∞)).contMDiffAt
      ((chartAt (B × V) x).open_target.mem_nhds hzy)).mdifferentiableAt (by simp)
  have hq' := (P.smooth (p z)).mdifferentiableAt (by simp)
  have hte := (((contMDiffOn_chart (x := P.f x) (I := IB) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds hz')).mdifferentiableAt (by simp))
  have hd : fderiv ℝ t z = (Global.D B B e (P.f (p z))).comp
      ((Global.D (B × V) B P.f (p z)).comp (Global.D (B × V) (B × V) p z)) := by
    have hh := mfderiv_comp z hte (hq'.comp z hp')
    rw [mfderiv_eq_fderiv,mfderiv_comp z hq' hp'] at hh
    exact hh
  apply ContinuousLinearMap.ext
  intro v
  simp only [Function.comp_apply,plotOne,totalAlpha,baseObs,
    hd,ContinuousLinearMap.comp_apply,neg_apply,add_apply,anchor,e,center_chart_derivative]
  have heq := anchor_at e _ hz' contMDiffOn_chart contMDiffOn_chart_symm
  exact congrArg (fun b => -(obs c (p z) b + obs c (p z) b))
    (DFunLike.congr_fun heq.symm _)

include ρ hs law in
theorem sectionAlpha_pull_primitive :
    PrimitiveOf (sectionAlpha c u) (Subfibrations.pullTwo B u.map (derivativeOne (totalAlpha c))) := by
  rw [← sectionAlpha_pull]
  exact PrimitiveOf.pull (totalAlpha_primitive c ρ hs law) u.smooth

include ρ hs law in
theorem sectionAlpha_derivative_pull :
    derivativeOne (sectionAlpha c u) = Subfibrations.pullTwo B u.map (derivativeOne (totalAlpha c)) := by
  let ζ := Subfibrations.pullTwo B u.map (derivativeOne (totalAlpha c))
  funext s
  let e := chartAt B s
  have h := PrimitiveOf.extDeriv_plot (sectionAlpha_pull_primitive c u ρ hs law)
    (p := e.symm) e.open_target contMDiffOn_chart_symm (e s) (e.map_source (mem_chart_source _ _))
  have he (v : B) : Global.D B B e.symm (e s) v = v := by
    have ht := center_axis s v
    unfold axisCoord at ht
    rw [center_chart_derivative] at ht
    exact ht
  refine h.2.trans ?_
  apply ContinuousAlternatingMap.ext
  intro w
  change Global.val ζ (e.symm (e s)) (fun i => Global.D B B e.symm (e s) (w i)) = Global.val ζ s w
  simp only [he,e.left_inv (mem_chart_source _ _)]

end NonlinearBKNMorphism.Graphs.Hamiltonian
