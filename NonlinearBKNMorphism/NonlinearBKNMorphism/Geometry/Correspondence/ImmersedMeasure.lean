import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedVolume
import NonlinearBKNMorphism.Geometry.Correspondence.GraphMeasure
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# The horizontal volume of an immersed sub-fibration

The vertical restriction of the pulled-back two-form is positive on
complex lines. Submersion coordinates and the balanced base density
then determine an adapted atlas for integration on the source.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
noncomputable section
namespace NonlinearBKNMorphism.Graphs.GraphVolume.Projecting

open Coupling.Global Bochner Filter
open scoped Topology

variable {B W : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Complete a surjection onto the first factor to a change of linear coordinates. -/
private theorem complete_derivative (L : (B × W) →L[ℝ] B) (hL : Function.Surjective L) :
    ∃ R : (B × W) →L[ℝ] W, (L.prod R).IsInvertible := by
  let A := L.toLinearMap
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr hL
  obtain ⟨s, hs⟩ := A.exists_rightInverse_of_surjective hA
  have hd : Module.finrank ℝ A.ker = Module.finrank ℝ W := by
    have h := A.finrank_range_add_finrank_ker
    rw [hA, finrank_top, Module.finrank_prod] at h
    exact Nat.add_left_cancel h
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let P : (B × W) →ₗ[ℝ] A.ker := (LinearMap.id - s.comp A).codRestrict _ fun v => by
    change A (v - s (A v)) = 0
    rw [map_sub, show A (s (A v)) = A v from DFunLike.congr_fun hs (A v), sub_self]
  let R := (e.toLinearMap.comp P).toContinuousLinearMap
  have hi : Function.Injective (L.prod R).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h₁ : A v = 0 := congrArg Prod.fst hv
    have h₂ : e (P v) = 0 := congrArg Prod.snd hv
    have h₃ : P v = 0 := e.injective (h₂.trans e.map_zero.symm)
    have h₄ : v - s (A v) = 0 := congrArg Subtype.val h₃
    simpa [h₁] using h₄
  let E := LinearEquiv.ofBijective (L.prod R).toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨R, E.toContinuousLinearEquiv, rfl⟩

/-- Near a regular point, adjoin linear coordinates in the kernel
directions to the given first component. The neighborhood can be
chosen inside any prescribed set of good points. -/
private theorem projection_coordinates {r : (B × W) → B} {z : B × W}
    {good : (B × W) → Prop}
    (h : ∀ᶠ y in 𝓝 z, good y ∧ ContDiffAt ℝ ∞ r y)
    (onto : Function.Surjective (fderiv ℝ r z)) :
    ∃ e : OpenPartialHomeomorph (B × W) (B × W), z ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.source, good y) ∧ ∀ y, (e y).1 = r y := by
  let _ := FiniteDimensional.completeSpace ℝ (B × W)
  obtain ⟨R, E, eq⟩ := complete_derivative _ onto
  let k (y : B × W) := (r y, R y)
  have hk : ContDiffAt ℝ ∞ k z := h.self_of_nhds.2.prodMk R.contDiff.contDiffAt
  have hd : HasFDerivAt k E.toContinuousLinearMap z := by
    rw [eq]
    exact (h.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt.prodMk R.hasFDerivAt
  have hi : (fderiv ℝ k z).IsInvertible := ⟨E, hd.fderiv.symm⟩
  obtain ⟨U,hU,oU,hz⟩ := eventually_nhds_iff.mp
    (h.and ((hk.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds))
  let c := hk.toOpenPartialHomeomorph k hd (by simp)
  let e := c.restrOpen U oU
  have regular (y : B × W) (hy : y ∈ e.source) : ContDiffAt ℝ ∞ e y :=
    (hU y hy.2).1.2.prodMk R.contDiff.contDiffAt
  refine ⟨e, ⟨hk.mem_toOpenPartialHomeomorph_source hd (by simp), hz⟩,
    fun y hy => (regular y hy).contDiffWithinAt, ?_, fun y hy => (hU y hy.2).1.1,
    fun _ => rfl⟩
  intro a ha
  have hy := e.map_target ha
  have he := regular _ hy
  obtain ⟨E', hE'⟩ := (hU (e.symm a) hy.2).2
  have hd' : HasFDerivAt e E'.toContinuousLinearMap (e.symm a) := by
    rw [hE']
    exact (he.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm ha hd' he).contDiffWithinAt


variable {T S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℝ,B × W) ∞ T]
    [MeasurableSpace S] [MeasurableSpace B] {σ : Measure S} {τ : Measure B}
    {A : VolumeAtlas σ τ} {f : T → S}

local notation "E" => B × W
local notation "Iₑ" => 𝓘(ℝ, B × W)

/-- Use a specified smooth base coordinate at `f x` as the first
component of a smooth chart through `x`. -/
theorem submersion_chart (i : Fin A.count) (x : T) (hx : f x ∈ (A.patch i).chart.source)
    (reg : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source)
    (hf : ContMDiff Iₑ 𝓘(ℝ,B) ∞ f)
    (onto : Function.Surjective (D E B f x)) :
    ∃ c : OpenPartialHomeomorph T E, x ∈ c.source ∧
      ContMDiffOn Iₑ Iₑ ∞ c c.source ∧ ContMDiffOn Iₑ Iₑ ∞ c.symm c.target ∧
      (∀ t ∈ c.source, f t ∈ (A.patch i).chart.source) ∧
      ∀ t ∈ c.source, (c t).1 = (A.patch i).chart (f t) := by
  let a := (A.patch i).chart
  let c := chartAt E x
  have h₁ : ContMDiffOn Iₑ Iₑ ∞ c c.source := contMDiffOn_chart
  have h₂ : ContMDiffOn Iₑ Iₑ ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcx : x ∈ c.source := mem_chart_source _ _
  have hcy := c.map_source hcx
  let r : E → B := a ∘ f ∘ c.symm
  have ht : ∀ᶠ y in 𝓝 (c x), f (c.symm y) ∈ a.source ∧ ContDiffAt ℝ ∞ r y := by
    have hm : f (c.symm (c x)) ∈ a.source := by rwa [c.left_inv hcx]
    have hfc := hf.continuous.continuousAt.comp (c.continuousAt_symm hcy)
    filter_upwards [c.open_target.eventually_mem hcy,
      hfc.eventually (a.open_source.eventually_mem hm)] with y hy ha
    exact ⟨ha, ((reg.contMDiffAt (a.open_source.mem_nhds ha)).comp y
      ((hf _).comp y (h₂.contMDiffAt (c.open_target.mem_nhds hy)))).contDiffAt⟩
  have surj : Function.Surjective (fderiv ℝ r (c x)) := by
    have hcomp : r ∘ c =ᶠ[𝓝 x] a ∘ f := by
      filter_upwards [c.open_source.eventually_mem hcx] with y hy
      exact congrArg (a ∘ f) (c.left_inv hy)
    have h := hcomp.mfderiv_eq (I := Iₑ) (I' := 𝓘(ℝ,B))
    have hr := ht.self_of_nhds.2.contMDiffAt.mdifferentiableAt (by simp)
    have hc := (h₁.contMDiffAt (c.open_source.mem_nhds hcx)).mdifferentiableAt (by simp)
    rw [mfderiv_comp _ hr hc, mfderiv_comp _ (A.chart_diff i _ hx)
      (hf.mdifferentiable (by simp) x), mfderiv_eq_fderiv (f := r)] at h
    intro b
    obtain ⟨v,hv⟩ := onto (D B B a.symm (a (f x)) b)
    have he : fderiv ℝ r (c x) (D E E c x v) = D B B a (f x) (D E B f x v) :=
      DFunLike.congr_fun h v
    exact ⟨_, he.trans ((congrArg (D B B a (f x)) hv).trans (forward_chart A i _ hx b))⟩
  obtain ⟨e,he,fr,inv,hm,pr⟩ := projection_coordinates ht surj
  refine ⟨c.trans e, ⟨hcx,he⟩, ?_, ?_, ?_, ?_⟩
  · exact fr.contMDiffOn.comp (h₁.mono (fun _ h => h.1)) fun _ h => h.2
  · exact h₂.comp (inv.contMDiffOn.mono (fun _ h => h.1)) fun _ h => h.2
  · intro t ht
    have h := hm (c t) ht.2
    rwa [c.left_inv ht.1] at h
  · intro t ht
    exact (pr (c t)).trans (congrArg (a ∘ f) (c.left_inv ht.1))

/-- A smooth submersion admits projecting charts over the given atlas. -/
def ofSubmersion (hf : ContMDiff Iₑ 𝓘(ℝ,B) ∞ f)
    (onto : ∀ x, Function.Surjective (D E B f x))
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source) :
    Projecting W A f := by
  choose idx hi using fun x => A.covers (f x)
  choose c mem fr inv maps projects using fun x =>
    submersion_chart (idx x) x (hi x) (reg _) hf (onto x)
  exact ⟨idx,c,mem,fr,inv,maps,projects⟩

end NonlinearBKNMorphism.Graphs.GraphVolume.Projecting

namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

variable {Ω : Subfibrations.TwoForm (B × V) X}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (F : ImmersedFamily I D T)
    (res : ∀ (x : X) (v w : verticalSpace B V P.f x),
      bilinear (Global.val Ω x) v.val w.val = ((m x).form v w).im)

omit [IsScalarTower ℝ ℂ D] in
include res in
/-- Test the pullback on the vertical complex line through `v`. -/
theorem pull_positive (x : T) (v : D) (hv : F.π x v = 0) (hne : v ≠ 0) :
    0 < Global.val (pullTwo D F.u Ω) x ![v,Complex.I • v] := by
  let z : verticalSpace B V P.f (F.u x) := ⟨F.du x v, (F.project x v).trans hv⟩
  have hz : z ≠ 0 := fun he => hne (F.immersion x v hv (congrArg Subtype.val he))
  have hi : F.du x (Complex.I • v) = (P.J (F.u x) z).val :=
    (F.hol x v hv).trans (I.vertical _ z)
  rw [val_pull]
  change 0 < bilinear (Global.val Ω (F.u x)) z.val (F.du x (Complex.I • v))
  rw [hi, res, (m _).linear_I, Complex.mul_im]
  simpa using (m _).pos z hz

omit [IsScalarTower ℝ ℂ D] in
include res in
theorem pull_nondegenerate (x : T) (v : D) (hv : Global.D D B (P.f ∘ F.u) x v = 0)
    (hz : ∀ w, Global.D D B (P.f ∘ F.u) x w = 0 →
      Global.val (pullTwo D F.u Ω) x ![v,w] = 0) : v = 0 := by
  have hv' : F.π x v = 0 := (F.projection x v).trans hv
  by_contra hn
  apply (F.pull_positive res x v hv' hn).ne'
  apply hz
  exact (F.projection x _).symm.trans (by rw [map_smul, hv', smul_zero])

omit [IsScalarTower ℝ ℂ D] in
theorem pull_nondegenerate_of_induces {H : RealConnection B V P.f}
    {g : FiberwiseKahlerMetric P} (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
    (x : T) (v : D) (hv : Global.D D B (P.f ∘ F.u) x v = 0)
    (hz : ∀ w, Global.D D B (P.f ∘ F.u) x w = 0 →
      Global.val (pullTwo D F.u Ω) x ![v,w] = 0) : v = 0 := by
  refine F.pull_nondegenerate (m := fiberHermitian P g) ?_ x v hv hz
  intro y a b
  exact (ind.restricts y a b).trans (fiberHermitian_im P g y a b).symm

section Product

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ B]
    {U : Type t} [TopologicalSpace U] [ChartedSpace (B × W) U]
    [IsManifold 𝓘(ℝ,B × W) ∞ U] [T2Space U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace (B × W)] [BorelSpace (B × W)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} [τ.IsAddHaarMeasure] {A : VolumeAtlas σ τ}
    {a : ℕ} {g : Balanced A a} (b : S → Module.Basis (Fin a) ℂ B)
    (F : ImmersedFamily I (B × W) U)
    (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (fc : FrameCharts g b)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source)
    (ν : Measure (B × W)) [ν.IsAddHaarMeasure]

include res hs hc fc reg in
theorem adapted_of_projecting (C : GraphVolume.Projecting W A (P.f ∘ F.u)) :
    ∃ (μ : Measure U) (R : VolumeAtlas μ ν) (k : ℕ),
      Nonempty (GraphVolume.Adapted R g (P.f ∘ F.u) k
        (fun i => plot (pullTwo (B × W) F.u Ω) (R.patch i).chart.symm)
        (fun s => b s) (fun s j => Complex.I • b s j)) := by
  let _ := realBaseSmooth B S
  refine C.adapted F.projection_diff _ (SmoothTwo.pull F.smooth hs) (ClosedTwo.pull F.smooth hc)
    (F.pull_nondegenerate res) fc.density (A.jac_change fc.density ?_) fc.first fc.second ν
  intro i j
  apply contMDiffOn_iff_contDiffOn.mp
  refine ((reg j).of_le (by simp)).comp ((fc.smooth i).of_le (by simp) |>.mono ?_) ?_
  · exact fun _ ht => ht.1
  · exact fun _ ht => ht.2


/-- The charts used to compute the relative density are obtained from
the surjectivity of the actual differential of `P.f ∘ F.u`. -/
def projecting (F : ImmersedFamily I (B × W) U)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source) :
    GraphVolume.Projecting W A (P.f ∘ F.u) := by
  refine GraphVolume.Projecting.ofSubmersion (P.smooth.comp F.smooth) ?_ reg
  intro x b
  obtain ⟨v,hv⟩ := F.onto x b
  exact ⟨v,(F.projection x v).symm.trans hv⟩

include res hs hc fc reg in
/-- Construct the measure, the finite atlas and the relative determinant
identity for the pulled-back form, using only the restriction to fibers
of the given closed extension. -/
theorem adapted :
    ∃ (μ : Measure U) (R : VolumeAtlas μ ν) (k : ℕ),
      Nonempty (GraphVolume.Adapted R g (P.f ∘ F.u) k
        (fun i => plot (pullTwo (B × W) F.u Ω) (R.patch i).chart.symm)
        (fun s => b s) (fun s j => Complex.I • b s j)) :=
  F.adapted_of_projecting res b hs hc fc reg ν (F.projecting reg)

include hs hc fc reg in
theorem adapted_of_induces {H : RealConnection B V P.f} {g₀ : FiberwiseKahlerMetric P}
    (ind : Induces g₀ H (fun x => bilinear (Global.val Ω x))) :
    ∃ (μ : Measure U) (R : VolumeAtlas μ ν) (k : ℕ),
      Nonempty (GraphVolume.Adapted R g (P.f ∘ F.u) k
        (fun i => plot (pullTwo (B × W) F.u Ω) (R.patch i).chart.symm)
        (fun s => b s) (fun s j => Complex.I • b s j)) := by
  refine F.adapted (m := fiberHermitian P g₀) ?_ b hs hc fc reg ν
  intro y a b
  exact (ind.restricts y a b).trans (fiberHermitian_im P g₀ y a b).symm

end Product
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
