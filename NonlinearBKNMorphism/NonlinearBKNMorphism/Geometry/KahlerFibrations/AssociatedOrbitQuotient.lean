import NonlinearBKNMorphism.Geometry.KahlerFibrations.AssociatedOrbitManifold

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {B E V T S H G P : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup T] [NormedSpace ℂ T]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace H] [ChartedSpace E H]
  [Group G] [TopologicalSpace G] [ChartedSpace V G] [MulAction G H]
  [TopologicalSpace P] [ChartedSpace T P]

local notation "IB" => 𝓘(ℂ,B)
local notation "J" => 𝓘(ℂ,E)
local notation "M" => 𝓘(ℂ,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(ℂ,B) (𝓘(ℂ,E))
local notation "VG" => 𝓘(ℂ,V)
local notation "TP" => 𝓘(ℂ,T)


open TopologicalSpace


namespace AssociatedCharts
variable {π : PrincipalAtlas ℂ B V T S G P} (D : AssociatedCharts π E H)

/-- In a principal chart the quotient map reads (p,y) ↦ (π p,τ p • y). -/
theorem q_regular : ContMDiff ((TP).prod J) M ∞ D.q := by
  intro z
  let i := π.proj z.1
  have h : ContMDiffAt ((TP).prod J) U ∞
      (fun w : P × H => (π.proj w.1,D.τ i w.1 • w.2)) z :=
    ((π.regularProj _).comp z contMDiffAt_fst).prodMk ((D.action _).comp z
      (((D.ht i z.1 (D.cover _)).2.comp z contMDiffAt_fst).prodMk contMDiffAt_snd))
  apply ((D.smooth_inverse i _ (D.cover i)).comp z h).congr_of_eventuallyEq
  filter_upwards [((π.regularProj.continuous.comp continuous_fst).tendsto z).eventually
    ((D.hdom i).mem_nhds (D.cover i))] with w hw
  have hb : D.base (D.q w) ∈ D.dom i := by rw [D.base_q]; exact hw
  have he : D.product i (D.q w) = (π.proj w.1,D.τ i w.1 • w.2) :=
    Prod.ext (D.base_q w) (D.coord_q i w hw)
  exact ((D.product i).left_inv hb).symm.trans (congrArg (D.product i).symm he)

theorem representatives (x : D.Total) :
    ∃ (p : D.Total → P) (y : D.Total → H),
      ContMDiffAt M TP ∞ p x ∧ ContMDiffAt M J ∞ y x ∧
      ∀ᶠ z in 𝓝 x, D.q (p z,y z) = z := by
  let i := D.base x
  refine ⟨D.σ i ∘ D.base,D.coord i,((D.hs i _ (D.cover i)).2.1).comp x
    (D.smooth_base x),(D.smooth_product_center x).snd,?_⟩
  filter_upwards [(D.smooth_base.continuous.tendsto x).eventually
    ((D.hdom i).mem_nhds (D.cover i))] with w hw
  exact (D.product i).left_inv hw

theorem quotient_map : IsQuotientMap D.q := by
  refine ⟨isCoinducing_iff.mpr (fun W => ⟨fun hW => ?_,
    fun hW => hW.preimage D.q_regular.continuous⟩),fun x => ⟨_,D.q_rep x⟩⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨p,y,hp,hy,he⟩ := D.representatives x
  have ht := hp.continuousAt.tendsto.prodMk_nhds hy.continuousAt.tendsto
  have hw : (p x,y x) ∈ D.q ⁻¹' W := by
    change D.q (p x,y x) ∈ W
    rwa [he.self_of_nhds]
  filter_upwards [ht (hW.mem_nhds hw),he] with z hz hz'
  rw [← hz']
  exact hz

private theorem complex_to_real {X W R D' : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [TopologicalSpace R] [ChartedSpace X R] [TopologicalSpace D'] [ChartedSpace W D']
    {g : R → D'} {x : R}
    (h : ContMDiffAt 𝓘(ℂ,X) 𝓘(ℂ,W) ∞ g x) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,W) ∞ g x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

def associated : AssociatedQuotient π E (B × E) H D.Total := by
  refine ⟨D.action.mdifferentiable (by simp),D.base,D.q,
    D.smooth_base.mdifferentiable (by simp),D.q_regular.mdifferentiable (by simp),?_,
    fun p y => D.base_q (p,y),fun p y p' y' => D.orbit_iff (p,y) (p',y'),?_⟩
  · let : ChartedSpace (T × E) (P × H) := prodChartedSpace T P E H
    have h := D.q_regular
    rw [← modelWithCornersSelf_prod] at h ⊢
    exact fun z => complex_to_real (h z)
  · intro x
    obtain ⟨p,y,hp,hy,he⟩ := D.representatives x
    exact ⟨p,y,complex_to_real hp,complex_to_real hy,he⟩

end AssociatedCharts

section Exist
variable {S G P : ComplexManifold.{0}} [Group G.carrier] [MulAction G.carrier H]
  [T2Space H] [SecondCountableTopology H]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ⊤ H]

/-- Construct the associated quotient from the principal charts. Its
projection to the base and the quotient map are holomorphic. The latter
has holomorphic local representatives and gives the quotient topology. -/
theorem associatedQuotientExists
    (π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier)
    (ha : ContMDiff ((𝓘(ℂ,G.model)).prod J) J ∞ (fun p : G.carrier × H => p.1 • p.2)) :
    ∃ (X : ComplexManifold.{0}) (Q : AssociatedQuotient π E X.model H X.carrier),
      IsQuotientMap Q.q ∧
      ∀ x : X.carrier, ∃ (p : X.carrier → P.carrier) (y : X.carrier → H),
        ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,P.model) ∞ p x ∧
        ContMDiffAt 𝓘(ℂ,X.model) J ∞ y x ∧ ∀ᶠ z in 𝓝 x, Q.q (p z,y z) = z := by
  choose O σ τ h using π.frames
  let D : AssociatedCharts π E H := ⟨ha,O,σ,τ,fun i => (h i).1,fun i => (h i).2.1,
    fun i => (h i).2.2.1,fun i => (h i).2.2.2⟩
  let : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace S.model S.carrier
  let X : ComplexManifold.{0} :=
    { carrier := D.Total
      model := S.model × E
      smoothAtlas := D.manifold_complex }
  exact ⟨X,D.associated,D.quotient_map,D.representatives⟩

end Exist
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
