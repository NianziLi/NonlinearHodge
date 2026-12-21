import NonlinearBKNMorphism.Geometry.HarmonicMetric.FrameJacobian
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernIso
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPullback

/-!
# The comparison coefficient for the associated polarization

The model line and the relative determinant line may have unrelated
charts. The transition formulas for their comparison follow from
the two determinant identities. Local regularity is checked using
a fixed model frame in a neighborhood of each point.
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


namespace LineQuotient
open Graphs.Hamiltonian

variable {Ω : TwoForm E Y} {hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω}
  {n : ℕ} {M : Bochner.Line.Atlas E Y}
  (e : Bochner.Line.Atlas.FrameIso ((Model.atlas Ω hΩ).tensorPower n) M)

local notation "U" => P.carrier × Y
local notation "V" => T × E

def coeff (j : X) (k : Y) (u : U) : ℂ :=
  multiplier Q C j u.1 u.2 ^ n * (e.u k u.2 u.2)⁻¹

include base hC hd in
theorem change_target (j j' : X) (k : Y) (u : U)
    (h : Q.q u ∈ (C.atPoint j).e.source) (h' : Q.q u ∈ (C.atPoint j').e.source) :
    jacobian C j j' (Q.q u) ^ n * coeff Q C e j' k u = coeff Q C e j k u := by
  unfold coeff
  rw [← mul_assoc,← mul_pow, target_change Q base C hC hd j j' u.1 u.2 h h']

omit [IsManifold 𝓘(ℂ, S.model × E) 1 X] in
theorem change_source (j : X) (k k' : Y) (u : U)
    (h : u.2 ∈ M.U k) (h' : u.2 ∈ M.U k') :
    coeff Q C e j k u * M.g k k' u.2 = coeff Q C e j k' u := by
  have hu := e.left k k' u.2 u.2 h h' (((Model.atlas Ω hΩ).tensorPower n).center u.2)
  have hg := M.g_ne h h'
  unfold coeff
  rw [← hu,mul_inv_rev,mul_assoc,mul_assoc,inv_mul_cancel₀ hg,mul_one]

omit [FiniteDimensional ℝ E] [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ, E) ∞ Y] in
theorem factor_equation (k y z : Y) (hk : z ∈ M.U k) (hy : z ∈ (chartAt E y).source) :
    e.u k z z * Model.factor E y z ^ n = e.u k y z := by
  have h := e.right k z y z hk (((Model.atlas Ω hΩ).tensorPower n).center z) hy
  have ht := Model.factor_transition (mem_chart_source E z) hy
  rw [Model.centered,one_mul] at ht
  rw [← ht]
  exact h

local instance productCharts : ChartedSpace (P.model × E) (P.carrier × Y) :=
  prodChartedSpace P.model P.carrier E Y

local instance productComplex : IsManifold 𝓘(ℂ,P.model × E) 1 (P.carrier × Y) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod P.carrier Y

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℝ, S.model × E) ∞ X]
    [IsManifold 𝓘(ℂ, S.model × E) 1 X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [IsManifold 𝓘(ℂ, E) 1 Y] in
theorem snd_hol : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,E) (Prod.snd : U → Y) := by
  rw [modelWithCornersSelf_prod]
  exact mdifferentiable_snd

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℝ, S.model × E) ∞ X]
    [IsManifold 𝓘(ℂ, S.model × E) 1 X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [IsManifold 𝓘(ℂ, E) 1 Y] in
include Q in
theorem quotient_hol : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,A) Q.q := by
  rw [modelWithCornersSelf_prod]
  exact Q.holQ

include base hC hd in
theorem coeff_germ (j : X) (k : Y) (p : P.carrier) (y : Y)
    (hj : Q.q (p,y) ∈ (C.atPoint j).e.source) (hk : y ∈ M.U k) :
    coeff Q C e j k =ᶠ[𝓝 (p,y)]
      ((det Q C j p y ∘ (chartAt V (p,y))) ^ n * (e.u k y ∘ Prod.snd)⁻¹) := by
  let b := chartAt E y
  let c := chartAt V (p,y)
  let z := (p,y)
  have hz : z ∈ c.source := mem_chart_source _ _
  have hcoord := coordinates Q C hd j p y hj
  have hm : plot Q p y (c z) ∈ (C.atPoint j).e.source := by
    change plot Q p y (chartAt T p p,chartAt E y y) ∈ _
    rwa [plot_center]
  have hc : ContinuousAt c z := c.continuousAt hz
  have hs : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ ((C.atPoint j).e ∘ plot Q p y) (c u) :=
    hc.eventually (((hcoord.of_le (m := 1) (by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt one_ne_zero))
  have hp : ∀ᶠ u in 𝓝 z, plot Q p y (c u) ∈ (C.atPoint j).e.source :=
    hc.eventually ((plot_smooth Q p y).continuousAt.eventually
      ((C.atPoint j).e.open_source.eventually_mem hm))
  filter_upwards [hs,hp,c.open_source.eventually_mem hz,
    (continuous_snd.continuousAt (x := z)).eventually ((M.opened k).eventually_mem hk)]
    with u hu hv hu' hu''
  have ha : u.2 ∈ b.source := hu'.2
  have h := source_change Q base C hC hd j p y (c u) (b.map_source ha) hv hu
  change multiplier Q C j (c.symm (c u)).1 (c.symm (c u)).2 *
    Model.factor E y (c.symm (c u)).2 = _ at h
  rw [c.left_inv hu'] at h
  change multiplier Q C j u.1 u.2 ^ n * (e.u k u.2 u.2)⁻¹ =
    det Q C j p y (c u) ^ n * (e.u k y u.2)⁻¹
  rw [← h,← factor_equation e k y u.2 hu'' ha,mul_pow,mul_inv_rev,
    ← mul_assoc,mul_assoc _ _ ((Model.factor E y u.2 ^ n)⁻¹),
    mul_inv_cancel₀ (pow_ne_zero _ (Model.nonzero ha)),mul_one]

include base hC hd in
theorem coeff_regular (j : X) (k : Y) (p : P.carrier) (y : Y)
    (hj : Q.q (p,y) ∈ (C.atPoint j).e.source) (hk : y ∈ M.U k) :
    Bochner.Line.Regular («B» := V) (coeff Q C e j k) (p,y) := by
  let _ := complexAtlasSmooth V U
  let c := chartAt V (p,y)
  let d := det Q C j p y
  let f := (d ∘ c) ^ n * (e.u k y ∘ (Prod.snd : U → Y))⁻¹
  have hm : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ∞ (d ∘ c) (p,y) :=
    (contMDiffAt_iff_contDiffAt.mpr (det_smooth Q C hd j p y hj)).comp (p,y)
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _)))
  have hr := smoothAt_of_complex hm
  have h₁ : Bochner.Line.Regular («B» := V) (d ∘ c) (p,y) :=
    ⟨hr,fun v => complexJ_mfderiv (hm.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) v⟩
  have h₂ : Bochner.Line.Regular («B» := V) (e.u k y ∘ Prod.snd) (p,y) :=
    Bochner.Line.Regular.pullback _ snd_hol (e.regular _ _ _ hk (((Model.atlas Ω hΩ).tensorPower n).center y))
  have hf : Bochner.Line.Regular («B» := V) f (p,y) :=
    (h₁.pow n).mul (h₂.inv (e.ne k y y hk (((Model.atlas Ω hΩ).tensorPower n).center y)))
  have he := coeff_germ Q base C hC hd e j k p y hj hk
  refine ⟨hf.1.congr_of_eventuallyEq he,?_⟩
  intro v
  unfold D
  rw [he.mfderiv_eq,he.eq_of_nhds]
  exact hf.2 v

end LineQuotient
end NonlinearBKNMorphism.Polarized.Principal

