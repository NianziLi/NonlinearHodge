import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalSimpsonOperators
import NonlinearBKNMorphism.Geometry.AssociatedBundles.InfinitesimalActionKernel
import NonlinearBKNMorphism.Algebra.LieTheory.HolomorphicActionCharts

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.Arithmetic.AssociatedTau NzLean.DifferentialGeometry.AssociatedCharts231
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable (G Y : ComplexManifold.{u}) [Group G.carrier] [MulAction G.carrier Y.carrier]

/-- The vertical vector field of the signed infinitesimal action, using
the same sign and centered charts as the pseudo-curvature calculation. -/
def actionField : G.model →ₗ[ℂ] (Y.carrier → Y.model) :=
  LinearMap.pi fun y => tau (actionAt G Y y) 0

theorem complexGroup_of_lie [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] :
    ComplexGroup G := by
  have back_md (x : G.carrier) : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
      (back G x) (center G x) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt G.model x).open_target.mem_nhds
        ((chartAt G.model x).map_source (mem_chart_source _ _)))
  have coord_md {x c : G.carrier} (h : x ∈ (chartAt G.model c).source) :
      ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (chartAt G.model c) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt G.model c).open_source.mem_nhds h)
  constructor
  · intro x y c hc
    let z := (center G x,center G y)
    let f := fun p : G.model × G.model => back G x p.1 * back G y p.2
    have h₁ : ContMDiffAt 𝓘(ℂ,G.model × G.model) 𝓘(ℂ,G.model) ∞
        (fun p : G.model × G.model => back G x p.1) z :=
      (back_md x).comp z (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
    have h₂ : ContMDiffAt 𝓘(ℂ,G.model × G.model) 𝓘(ℂ,G.model) ∞
        (fun p : G.model × G.model => back G y p.2) z :=
      (back_md y).comp z (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
    have hf : ContMDiffAt 𝓘(ℂ,G.model × G.model) 𝓘(ℂ,G.model) ∞ f z := h₁.mul h₂
    have he : f z ∈ (chartAt G.model c).source := by
      change back G x (center G x) * back G y (center G y) ∈ _
      rwa [back_center,back_center]
    exact ⟨hf.continuousAt.eventually ((chartAt G.model c).open_source.eventually_mem he),
      contMDiffAt_iff_contDiffAt.mp ((coord_md he).comp z hf)⟩
  · intro x c hc
    have hf : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
        (fun z => (back G x z)⁻¹) (center G x) := (back_md x).inv
    have he : (back G x (center G x))⁻¹ ∈ (chartAt G.model c).source := by
      rwa [back_center]
    exact ⟨hf.continuousAt.eventually ((chartAt G.model c).open_source.eventually_mem he),
      contMDiffAt_iff_contDiffAt.mp ((coord_md he).comp (center G x) hf)⟩

theorem actionField_eq (hy : HolAction G Y) (ξ : G.model) (y : Y.carrier) :
    actionField G Y ξ y = -(fderiv ℂ (actionAtOne G Y y) (unitCoord G) ξ) := by
  let c : G.model × Y.model := (unitCoord G,center Y y)
  let F : G.model × Y.model → Y.model := fun z =>
    chartAt Y.model y ((unitChart G).symm z.1 • (chartAt Y.model y).symm z.2)
  have hs : (1:G.carrier) • y ∈ (chartAt Y.model y).source := by
    rw [one_smul]
    exact mem_chart_source _ _
  have h : DifferentiableAt ℂ F c := ((hy 1 y y hs).2).differentiableAt (by simp)
  have h' : HasFDerivAt (fun z => F (z+c) - c.2) (fderiv ℂ F c) 0 := by
    have hd : HasFDerivAt F (fderiv ℂ F c) (0+c) := by rw [zero_add];exact h.hasFDerivAt
    exact (hd.comp 0 ((hasFDerivAt_id (𝕜:=ℂ) 0).add_const c)).sub_const c.2
  have h'' : HasFDerivAt (actionAt G Y y) (fderiv ℂ F c) (0,0) := h'
  let j := ContinuousLinearMap.inl ℂ G.model Y.model
  have h₁ : HasFDerivAt (fun z => (z,c.2)) j c.1 :=
    (hasFDerivAt_id (𝕜:=ℂ) c.1).prodMk (hasFDerivAt_const c.2 c.1)
  have h₂ : HasFDerivAt (actionAtOne G Y y) ((fderiv ℂ F c).comp j) c.1 := by
    apply (h.hasFDerivAt.comp c.1 h₁).congr_of_eventuallyEq
    filter_upwards with z
    change actionAtOne G Y y z = chartAt Y.model y ((unitChart G).symm z •
      (chartAt Y.model y).symm (chartAt Y.model y y))
    rw [(chartAt Y.model y).left_inv (mem_chart_source _ _)]
    rfl
  change -(fderiv ℂ (actionAt G Y y) (0,0) (ξ,0)) = _
  rw [h''.fderiv,h₂.fderiv]
  rfl

theorem actionField_equivariant (hg : ComplexGroup G) (hy : HolAction G Y)
    (g : G.carrier) (ξ : G.model) (y : Y.carrier) :
    actionField G Y (localAd G g ξ) (g • y) =
      leftDerivative G Y g y (actionField G Y ξ y) := by
  rw [actionField_eq G Y hy,actionField_eq G Y hy]
  exact equivariant hg hy g ξ y

theorem actionField_injective (hg : ComplexGroup G) (hy : HolAction G Y)
    (hf : ∀ g : G.carrier,(∀ y : Y.carrier, g • y = y) → g = 1) :
    Function.Injective (actionField G Y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro ξ hξ
  have hk := (tangentKernel hy ξ).mpr (fun y => by
    have h : actionField G Y ξ y = 0 := congrFun hξ y
    rwa [actionField_eq G Y hy,neg_eq_zero] at h)
  obtain ⟨a,ha,da,he⟩ := kernelCurve hg hy ξ hk
  have hc : ∀ᶠ t in 𝓝 (0:ℝ),a t ∈ (unitChart G).target := by
    apply da.continuousAt.eventually
    apply (unitChart G).open_target.eventually_mem
    rw [ha]
    exact (unitChart G).map_source (mem_chart_source _ _)
  have ha' : a =ᶠ[𝓝 (0:ℝ)] fun _ => unitCoord G := by
    filter_upwards [hc,he] with t ht he'
    exact ((unitChart G).right_inv ht).symm.trans
      (congrArg (unitChart G) (hf _ (((groupQuotient G Y).2 _).mp he')))
  exact da.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq ha')


open NzLean.Algebra.RealFormDifferentialExtension

variable [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℂ G.model]

local notation "𝒯" => actionField G Y
local notation "k₀" => differential X G.model K.subtype
local notation "i₀" => Complex.I
local notation "ℱ" => (Y.carrier → Y.model)

/-- Conjugation in the vertical fields relative to the infinitesimal
compact action. This condition uses the actual fields on the fibre,
independently of any lift to the complex Lie algebra. -/
def realConjugates (F H : ℱ) : Prop :=
  ∃ r s : X, F = 𝒯 (k₀ r) + i₀ • 𝒯 (k₀ s) ∧ H = 𝒯 (k₀ r) - i₀ • 𝒯 (k₀ s)

theorem realConjugates_iff (ht : Function.Injective 𝒯) (z : G.model) (H : ℱ) :
    realConjugates G Y K X (𝒯 z) H ↔ H = -𝒯 (compactStar G K X hsplit z) := by
  have comp (r s : X) :
      -𝒯 (compactStar G K X hsplit (realSplit G K X hsplit (r,s))) =
        𝒯 (k₀ r) - i₀ • 𝒯 (k₀ s) := by
    rw [compactStar_split,realSplit_apply,map_neg,map_add,map_neg,map_smul]
    abel
  constructor
  · rintro ⟨r,s,hf,hh⟩
    have he : z = realSplit G K X hsplit (r,s) := by
      apply ht
      rw [realSplit_apply,map_add,map_smul]
      exact hf
    rw [he,comp,hh]
  · intro hh
    obtain ⟨⟨r,s⟩,rfl⟩ := (realSplit G K X hsplit).surjective z
    refine ⟨r,s,?_,hh.trans (comp r s)⟩
    rw [realSplit_apply,map_add,map_smul]

/-- Local Simpson mechanism on the fibre in a unitary chart. The
Chern coefficient is compact conjugation of the original (0,1) field.
The conjugate Higgs field uses the opposite sign. -/
def fiberSimpson (A10 A01 B Θ : ℱ) : Prop :=
  ∃ Ch bar : ℱ, realConjugates G Y K X A01 Ch ∧
    Θ = (2:ℂ)⁻¹ • (A10 - Ch) ∧ realConjugates G Y K X Θ (-bar) ∧ B = A01 - bar

variable [NormedSpace ℂ E] (a : E → G.carrier) (x u : E)

theorem fiberSimpson_iff (ht : Function.Injective 𝒯) (B Θ : ℱ) :
    fiberSimpson G Y K X
      (𝒯 (coeff10 (localA G a x u) (localA G a x (i₀ • u))))
      (𝒯 (coeff01 (localA G a x u) (localA G a x (i₀ • u)))) B Θ ↔
    B = 𝒯 (coeff01 (localAK G K X hsplit a x u) (localAK G K X hsplit a x (i₀ • u))) ∧
    Θ = 𝒯 (coeff10 (localPsi G K X hsplit a x u) (localPsi G K X hsplit a x (i₀ • u))) := by
  let C := unitaryChern10 G K X hsplit a x u
  let T := unitaryTheta10 G K X hsplit a x u
  let D := compactStar G K X hsplit T
  have hc (Ch : ℱ) : realConjugates G Y K X
        (𝒯 (coeff01 (localA G a x u) (localA G a x (i₀ • u)))) Ch ↔ Ch = 𝒯 C := by
    rw [realConjugates_iff G Y K X hsplit ht]
    simp only [C,unitaryChern10,map_neg]
  have hd (bar : ℱ) : realConjugates G Y K X (𝒯 T) (-bar) ↔ bar = 𝒯 D := by
    rw [realConjugates_iff G Y K X hsplit ht,neg_inj]
  rw [← unitaryTheta10_eq,← unitaryDbar_eq,map_sub]
  have ht' : 𝒯 T = (2:ℂ)⁻¹ •
      (𝒯 (coeff10 (localA G a x u) (localA G a x (i₀ • u))) - 𝒯 C) := by
    rw [← map_sub,← map_smul]
    rfl
  constructor
  · rintro ⟨Ch,bar,hCh,hT,hbar,hB⟩
    rw [(hc Ch).mp hCh,← ht'] at hT
    rw [hT] at hbar
    rw [(hd bar).mp hbar] at hB
    exact ⟨hB,hT⟩
  · rintro ⟨hB,hT⟩
    rw [hT]
    exact ⟨𝒯 C,𝒯 D,(hc _).mpr rfl,ht',(hd _).mpr rfl,hB⟩

/-- The transported Higgs field and transported correction of the
Dolbeault operator in a flat chart. The flat connection itself has zero
potential in this chart. -/
theorem unitary_to_flat (hg : ComplexGroup G) (hy : HolAction G Y) (y : Y.carrier) :
    𝒯 (flatT G K X hsplit a x u 0) (a x • y) =
      leftDerivative G Y (a x) y
        (𝒯 (unitaryTheta10 G K X hsplit a x u) y) ∧
    𝒯 (flatB G K X hsplit a x u 0) (a x • y) =
      -leftDerivative G Y (a x) y
        (𝒯 (compactStar G K X hsplit (unitaryTheta10 G K X hsplit a x u)) y) := by
  obtain ⟨hb,ht⟩ := localSimpsonIdentification G K X hsplit a x
  rw [← ht,← hb,simpsonT,simpsonB,add_zero,zero_sub,map_neg,Pi.neg_apply,
    actionField_equivariant G Y hg hy,actionField_equivariant G Y hg hy]
  exact ⟨rfl,rfl⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
