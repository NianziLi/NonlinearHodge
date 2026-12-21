import NonlinearBKNMorphism.Examples.ProjectiveHermitian
import NonlinearBKNMorphism.Examples.ProjectiveLevi

/-!
# Ambient data from holomorphic lifts in unitary frames

The normalized Levi form of the squared-norm logarithm of a local
holomorphic representative defines the dual tautological form.
Its expression in unitary frames follows by differentiation at the
center of each chart.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion

local instance ambientBaseReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

def centered (P : ComplexFiberBundleOver B V X S Y) (x : X) (r : X → E) (z : X₀) : B × E :=
  let d := chartAt B (P.f x)
  let y := (chartAt X₀ x).symm z
  (d (P.f y) - d (P.f x), r y)

omit [FiniteDimensional ℂ E] [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem centered_value (P : ComplexFiberBundleOver B V X S Y) (x : X) (r : X → E) :
    centered P x r (chartAt X₀ x x) = (0,r x) := by
  simp only [centered,(chartAt X₀ x).left_inv (mem_chart_source _ _),sub_self]

omit [FiniteDimensional ℂ E] in
theorem centered_smooth (x : X) {r : X → E} (hr : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ r x) :
    ContDiffAt ℝ ∞ (centered P x r) (chartAt X₀ x x) := by
  let c := chartAt X₀ x
  let d := chartAt B (P.f x)
  have hx : c.symm (c x) = x := c.left_inv (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source
      (mem_chart_source _ _)))
  have hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d (P.f (c.symm (c x))) := by
    rw [hx]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds (mem_chart_source _ _))
  have hq : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ r (c.symm (c x)) := hx.symm ▸ hr
  exact ((hd.comp (c x) ((P.smooth _).comp _ hc)).contDiffAt.sub
    (contDiffAt_const (c := d (P.f x)))).prodMk (hq.comp _ hc).contDiffAt

omit [FiniteDimensional ℂ E] in
theorem centered_deriv (x : X) {r : X → E} (hr : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ r x)
    (u : X₀) :
    fderiv ℝ (centered P x r) (chartAt X₀ x x) u =
      (D X₀ B P.f x u, D X₀ E r x u) := by
  let c := chartAt X₀ x
  let d := chartAt B (P.f x)
  have hb : HasFDerivAt (d ∘ P.f ∘ c.symm) (D X₀ B P.f x) (c x) := by
    have h := (P.smooth x).mdifferentiableAt (by simp)
    have h' : DifferentiableWithinAt ℝ (d ∘ P.f ∘ c.symm) (Set.range (id : X₀ → X₀))
        (c x) := h.differentiableWithinAt_writtenInExtChartAt
    rw [Set.range_id,differentiableWithinAt_univ] at h'
    unfold D mfderiv
    rw [ite_eq_left h]
    change HasFDerivAt _ (fderivWithin ℝ (d ∘ P.f ∘ c.symm) (Set.range (id : X₀ → X₀))
      (c x)) _
    rw [Set.range_id,fderivWithin_univ]
    exact h'.hasFDerivAt
  have he : HasFDerivAt (r ∘ c.symm) (D X₀ E r x) (c x) := by
    have h := hr.mdifferentiableAt (by simp)
    have h' : DifferentiableWithinAt ℝ (r ∘ c.symm) (Set.range (id : X₀ → X₀))
        (c x) := h.differentiableWithinAt_writtenInExtChartAt
    rw [Set.range_id,differentiableWithinAt_univ] at h'
    unfold D mfderiv
    rw [ite_eq_left h]
    change HasFDerivAt _ (fderivWithin ℝ (r ∘ c.symm) (Set.range (id : X₀ → X₀)) (c x)) _
    rw [Set.range_id,fderivWithin_univ]
    exact h'.hasFDerivAt
  exact DFunLike.congr_fun (((hb.sub_const (d (P.f x))).prodMk he).fderiv) u

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Local unitary frames and covariantly holomorphic representatives
of the tautological line. -/
structure HolomorphicLines (P : ComplexFiberBundleOver B V X S Y) (K : S → Gauge B E) where
  diff : ∀ s, DifferentiableAt ℝ (K s) 0
  unitary : ∀ s, ∀ᶠ b in 𝓝 0, unitaryAt (K s) b
  point : S → X → ℙ ℂ E
  lift : S → X → X → E
  smooth : ∀ s x, P.f x = s → ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (lift s x) x
  reads : ∀ s x, P.f x = s → ∀ᶠ y in 𝓝 x, ∃ h : lift s x y ≠ 0,
    point s y = Projectivization.mk ℂ (lift s x y) h
  fiber : ∀ x (v : verticalSpace B V P.f x), (P.J x v).val = Complex.I • (show X₀ from v.val)
  hol : ∀ s x, P.f x = s → ∀ᶠ z in 𝓝 (chartAt X₀ x x), ∀ v,
    covariant (K s) (centered P x (lift s x)) z (Complex.I • v) =
      Complex.I • covariant (K s) (centered P x (lift s x)) z v

namespace HolomorphicLines

variable (H : HolomorphicLines P K)

def omega : Subfibrations.TwoForm X₀ X := fun x =>
  (4 * Real.pi)⁻¹ • levi (logWeight (centered P x (H.lift (P.f x) x))) (chartAt X₀ x x)

def ambient : AmbientLines P K H.omega where
  diff := H.diff
  unitary s := (H.unitary s).self_of_nhds
  point := H.point
  lift := H.lift
  smooth := H.smooth
  reads := H.reads
  vertical s x hx v := by
    let w : X₀ := v.val
    have he := (H.hol s x hx).self_of_nhds w
    have hp : D X₀ B P.f x (Complex.I • w) = 0 :=
      (congrArg (D X₀ B P.f x) (H.fiber x v).symm).trans (P.J x v).property
    have hv : D X₀ B P.f x w = 0 := v.property
    unfold covariant at he
    rw [centered_deriv _ (H.smooth s x hx),centered_deriv _ (H.smooth s x hx)] at he
    simp only [hp,hv,map_zero,zero_apply,add_zero] at he
    exact (congrArg (D X₀ E (H.lift s x) x) (H.fiber x v)).trans he
  curvature s x hx u v := by
    subst s
    let f := centered P x (H.lift (P.f x) x)
    let y := chartAt X₀ x x
    have hf : ContDiffAt ℝ ∞ f y := centered_smooth x (H.smooth _ x rfl)
    have ha : DifferentiableAt ℝ (K (P.f x)) (f y).1 := by
      rw [show f y = _ from centered_value P x _]
      exact H.diff _
    have hn : (f y).2 ≠ 0 := by
      rw [show f y = _ from centered_value P x _]
      exact (H.reads _ x rfl).self_of_nhds.choose
    have hu : ∀ᶠ z in 𝓝 y, unitaryAt (K (P.f x)) (f z).1 :=
      hf.fst.continuousAt.eventually (by
        dsimp only
        rw [show f y = _ from centered_value P x _]
        exact H.unitary _)
    have h := levi_curvature (K (P.f x)) f hf ha hn hu (H.hol _ x rfl) u v
    unfold f y at h
    rw [centered_value,centered_deriv _ (H.smooth _ _ rfl),centered_deriv _ (H.smooth _ _ rfl),
      div_eq_inv_mul] at h
    exact h.symm

end HolomorphicLines

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
